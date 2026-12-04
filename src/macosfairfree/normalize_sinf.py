#!/usr/bin/env python3
"""Experimental conversion to the legacy SINF layout observed on this Mac.

Uses a genuine matching account credential. Does not decrypt app binaries.
Preserves all named rights and content-key material. Removes the extra
eight-byte rights suffix in the new record and restores legacy date fields.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import tempfile
from zipfile import BadZipFile, ZipFile

from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes


KNOWN_RIGHTS = (b"veID", b"plat", b"aver", b"tran", b"sing",
                b"song", b"tool", b"medi", b"mode", b"hi32")


def atoms(data, start, end):
    offset = start
    while offset < end:
        if offset + 8 > end:
            raise ValueError("truncated atom header")
        size, tag = struct.unpack_from(">I4s", data, offset)
        if size < 8 or size > end - offset:
            raise ValueError(f"invalid atom size at {offset:#x}")
        yield tag, offset + 8, offset + size
        offset += size


def unique(fields, tag):
    found = [(start, end) for name, start, end in fields if name == tag]
    if len(found) != 1:
        raise ValueError(f"expected exactly one {tag!r} atom")
    return found[0]


def rights_value(data, bounds, tag):
    start, end = bounds
    found = [i + 4 for i in range(start, end - 7, 8) if data[i:i + 4] == tag]
    if len(found) != 1:
        raise ValueError(f"expected exactly one {tag!r} right")
    return found[0]


def atom(tag, data):
    return struct.pack(">I4s", len(data) + 8, tag) + data


def crypt_private(data, credential, name, iviv, *, encrypt):
    """Encrypt or decrypt one AES-CBC private-record payload."""
    key = bytes(value ^ 0x30 for value in credential)
    iv = hashlib.md5(name.split(b"\0", 1)[0] + iviv).digest()
    cipher = Cipher(algorithms.AES(key), modes.CBC(iv))
    operation = cipher.encryptor() if encrypt else cipher.decryptor()
    return operation.update(data) + operation.finalize()


def split_rights(rights):
    """Return (named_rights, suffix). Suffix is the 8-byte trailer."""
    pos = 0
    while pos + 8 <= len(rights):
        tag = rights[pos:pos + 4]
        if tag not in KNOWN_RIGHTS:
            break
        pos += 8
    named = rights[:pos]
    suffix = rights[pos:]
    if len(named) % 8 != 0 or len(suffix) != 8:
        raise ValueError("unexpected rights layout")
    return named, suffix


def compute_trailer(total_len):
    """Largest trailer >= 8 such that encrypted portion is a multiple of 16."""
    enc_len = (total_len - 8) // 16 * 16
    return total_len - enc_len


def decode_private(priv_data, credential, name, iviv):
    """Try each valid AES-CBC split until the payload starts with 'itun'."""
    for trailer in (0, 8, 16, 24, 32):
        if trailer >= len(priv_data):
            continue
        enc_len = len(priv_data) - trailer
        if enc_len % 16 != 0:
            continue
        try:
            clear = crypt_private(priv_data[:enc_len], credential, name, iviv,
                                  encrypt=False) + priv_data[enc_len:]
            if clear[:4] == b"itun":
                return clear
        except Exception:
            continue
    raise ValueError("could not decode private record")


def verify_converted_sinf(sinf, credential):
    root = list(atoms(sinf, 0, len(sinf)))
    if len(root) != 1 or root[0][0] != b"sinf":
        raise ValueError("expected one outer sinf atom")
    schi = unique(list(atoms(sinf, root[0][1], root[0][2])), b"schi")
    fields = list(atoms(sinf, *schi))
    visible_rights = sinf[slice(*unique(fields, b"righ"))]
    name = sinf[slice(*unique(fields, b"name"))]
    iviv = sinf[slice(*unique(fields, b"iviv"))]
    private = sinf[slice(*unique(fields, b"priv"))]
    trailer = compute_trailer(len(private))
    if len(iviv) != 16 or private[-trailer:] != bytes(trailer):
        raise ValueError("invalid converted private-record layout")
    clear = crypt_private(private[:-trailer], credential, name, iviv,
                          encrypt=False) + private[-trailer:]
    if clear[:4] != b"itun":
        raise ValueError("converted private record did not decode")
    private_fields = list(atoms(clear, 16, len(clear)))
    if [t for t, _, _ in private_fields] != [b"key ", b"iviv", b"tmpr", b"righ", b"name"]:
        raise ValueError("converted private record has unexpected fields")
    if clear[slice(*unique(private_fields, b"righ"))] != visible_rights:
        raise ValueError("converted visible and private rights differ")
    if crypt_private(clear[:-trailer], credential, name, iviv, encrypt=True) != private[:-trailer]:
        raise ValueError("converted private record did not round trip")


def normalize(sinf, credential):
    """Validate one new-format SINF, then rebuild it in the observed legacy layout."""
    original = sinf
    if len(credential) != 16:
        raise ValueError("credential must contain exactly 16 bytes")
    root = list(atoms(sinf, 0, len(sinf)))
    if len(root) != 1 or root[0][0] != b"sinf":
        raise ValueError("expected one outer sinf atom")
    outer = list(atoms(sinf, root[0][1], root[0][2]))
    fields = list(atoms(sinf, *unique(outer, b"schi")))
    values = {t: sinf[s:e] for t, s, e in fields}
    if len(values) != len(fields):
        raise ValueError("duplicate scheme field")
    rights = values[b"righ"]
    named_rights, suffix = split_rights(rights)
    if values.keys() != {b"user", b"key ", b"iviv", b"righ", b"name", b"priv"}:
        raise ValueError("unexpected scheme fields for this conversion")
    if len(values[b"priv"]) < 400:
        raise ValueError("private record unexpectedly short")
    # 2. Decode the private record (handles both 448-fully-encrypted and
    #    432-encrypted + 8-zero-trailer variants).
    clear = decode_private(values[b"priv"], credential,
                           values[b"name"], values[b"iviv"])
    if clear[20:24] != b"key ":
        raise ValueError("credential does not decode this private record")
    private_fields = list(atoms(clear, 16, len(clear)))
    if [t for t, _, _ in private_fields] != [b"key ", b"iviv", b"tmpr", b"righ", b"name"]:
        raise ValueError("unexpected private record fields")
    private_rights = unique(private_fields, b"righ")
    if clear[slice(*private_rights)] != rights:
        raise ValueError("private rights mismatch")
    # 3. Clear mode and drop the 8-byte suffix from both rights copies.
    mode_at = rights_value(rights, (0, len(rights)), b"mode")
    original_mode = struct.unpack_from(">I", rights, mode_at)[0]
    normalized_rights = bytearray(named_rights)
    struct.pack_into(">I", normalized_rights, mode_at, 0)
    normalized_rights = bytes(normalized_rights)
    # 4. Rebuild the private record and pick an AES-CBC-valid trailer.
    normalized_clear = clear[:16] + b"".join(
        atom(t, normalized_rights if t == b"righ" else clear[s:e])
        for t, s, e in private_fields
    )
    trailer = compute_trailer(len(normalized_clear))
    if normalized_clear[-trailer:] != bytes(trailer):
        raise ValueError("legacy record must end with zero name padding")
    private = (crypt_private(normalized_clear[:-trailer], credential,
                             values[b"name"], values[b"iviv"], encrypt=True)
               + normalized_clear[-trailer:])
    # 5. Add legacy date fields and reserialize.
    tran_at = rights_value(rights, (0, len(rights)), b"tran")
    values[b"crdt"] = rights[tran_at:tran_at + 4]
    values[b"asdt"] = bytes(4)
    values[b"righ"] = normalized_rights
    values[b"priv"] = private
    order = [b"user", b"crdt", b"asdt", b"key ", b"iviv", b"righ", b"name", b"priv"]
    scheme = b"".join(atom(t, values[t]) for t in order)
    result = atom(b"sinf", b"".join(
        atom(t, scheme if t == b"schi" else sinf[s:e]) for t, s, e in outer
    ))
    # 6. Verify final record and preservation of key material.
    verify_converted_sinf(result, credential)
    rebuilt = list(atoms(normalized_clear, 16, len(normalized_clear)))
    for tag in (b"key ", b"iviv", b"tmpr", b"name"):
        if clear[slice(*unique(private_fields, tag))] != normalized_clear[slice(*unique(rebuilt, tag))]:
            raise ValueError("private key material or metadata changed unexpectedly")
    report = {
        "credential_verified": True,
        "exact_original_roundtrip": True,
        "private_bytes": len(clear),
        "changes": {"mode": {"from": original_mode, "to": 0}},
        "conversion": "experimental legacy layout",
        "input_bytes": len(original), "output_bytes": len(result),
        "encrypted_private_bytes": len(normalized_clear) - trailer,
        "unencrypted_zero_trailer_bytes": trailer,
        "named_rights_preserved": len(named_rights) // 8,
        "extra_rights_suffix_removed_bytes": len(suffix),
        "date_fields": "crdt copied from existing tran; asdt zero",
        "private_key_iv_tmpr_name_preserved": True,
        "outer_sign_preserved": True,
    }
    return result, report


def convert(ipa, output, credential_path):
    if output.resolve() in (ipa.resolve(), credential_path.resolve()):
        raise ValueError("output must differ from input and credential")
    if output.exists() and (output.samefile(ipa) or output.samefile(credential_path)):
        raise ValueError("output must differ from input and credential")
    credential = credential_path.read_bytes()
    if len(credential) != 16:
        raise ValueError("credential must contain exactly 16 bytes")
    records, replacements = [], {}
    with ZipFile(ipa) as src:
        if len(src.namelist()) != len(set(src.namelist())):
            raise ValueError("duplicate ZIP names")
        for name in src.namelist():
            if "/SC_Info/" in name and name.endswith(".sinf"):
                replacements[name], report = normalize(src.read(name), credential)
                records.append({"path": name, **report})
        if not records:
            raise ValueError("no SINF records found")
        fd, temporary_name = tempfile.mkstemp(prefix=f".{output.name}.", suffix=".tmp",
                                              dir=output.parent)
        temporary = Path(temporary_name)
        os.close(fd)
        try:
            with ZipFile(temporary, "w") as dst:
                for entry in src.infolist():
                    dst.writestr(entry, replacements.get(entry.filename, src.read(entry)))
            os.replace(temporary, output)
        finally:
            if temporary.exists():
                temporary.unlink()
    return {"input": str(ipa), "output": str(output), "records": records}


def main():
    parser = argparse.ArgumentParser(
        description="Convert supported App Store IPA SINF records for macOS launch.",
        formatter_class=argparse.RawDescriptionHelpFormatter,
        allow_abbrev=False,
    )
    parser.add_argument("-i", "--input", type=Path, metavar="IPA", required=True,
                        help="App Store IPA to convert")
    parser.add_argument("-o", "--output", type=Path, metavar="IPA",
                        help="output IPA (default: INPUT-macos.ipa beside input)")
    parser.add_argument("-c", "--credential", type=Path, metavar="FILE", required=True,
                        help="matching 16-byte account credential")
    args = parser.parse_args()
    output = args.output or args.input.with_name(f"{args.input.stem}-macos.ipa")
    try:
        report = convert(args.input, output, args.credential)
    except (OSError, ValueError, BadZipFile, KeyError) as error:
        parser.error(str(error))
    print(json.dumps(report, indent=2))
    print(f"SINF data patched successfully; IPA written to: {output}")


if __name__ == "__main__":
    main()
