#!/usr/bin/env python3
"""Bald standing in for `wild` under Wild's integration tests.

scripts/difftest-wild-testsuite.py installs a shim in place of the `wild`
binary its tests were built against; the shim runs this with
BALD_WILD_BALD (the Bald binary) and BALD_WILD_REAL (the real wild, for
the save-dir mechanics of the Rust tests) set. This:

  - leaves `WILD_SAVE_DIR` input capture to the real wild, which saves and
    with WILD_SAVE_SKIP_LINKING stops there;
  - drops the arguments only wild takes from the harness (`-flavor gnu`,
    `--validate-output`, `--write-layout`, `--write-trace`), also from the
    response files wild's save-dir `run-with` scripts pass, and
    `--update-in-place`, which TestUpdateInPlace adds to check that a relink
    over an existing file of other contents gives the same bytes (a check
    that stands without the option; see WILD_ONLY_FLAGS);
  - runs Bald as `ld.bfd`, its GNU ld mode (as plain `ld` Bald follows
    LLD), with the full-link layout other linkers' outputs are compared
    with: BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL=0 and
    BALD_INTERNAL_REPLACE_SPACING=0 unless the caller set them, as
    scripts/nightly.sh does (Bald's default incremental layout adds spare
    PT_NULL headers, an .eh_frame_hdr and room between sections);
  - when the harness asked for a layout, writes OUTPUT.layout from Bald's
    link map: linker-diff needs that file (wild's linker-layout format,
    where each input section's output range is keyed by section index) to
    match the functions in the two outputs.
"""

import os
import re
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

# Dropped because none changes the output bytes or what a test then checks:
# --validate-output makes wild check its own output in-process,
# --write-layout/--write-trace write wild's debug side files (the layout is
# rebuilt from Bald's map below), --update-in-place makes wild write into
# the existing inode. Wild-only options a test is about (--only-keep-debug,
# --got-plt-syms, --write-gc-stats, --[no-]fallocate-output-file,
# --[no-]madvise-huge-pages) are not dropped: those tests are recorded in
# scripts/expectations/wild-testsuite/bald-known-failures.tsv instead.
WILD_ONLY_FLAGS = {"--validate-output", "--write-layout", "--write-trace", "--update-in-place"}


def response_tokens(text):
    """Arguments in a response file, split as libiberty's buildargv does."""
    tokens, current, started, quote, index = [], [], False, None, 0
    while index < len(text):
        char = text[index]
        if quote:
            if char == quote:
                quote = None
            elif char == "\\" and quote == '"' and index + 1 < len(text):
                index += 1
                current.append(text[index])
            else:
                current.append(char)
        elif char.isspace():
            if started:
                tokens.append("".join(current))
            current, started = [], False
        elif char in "'\"":
            quote, started = char, True
        elif char == "\\" and index + 1 < len(text):
            index += 1
            current.append(text[index])
            started = True
        else:
            current.append(char)
            started = True
        index += 1
    if started:
        tokens.append("".join(current))
    return tokens


def response_quote(token):
    return "".join("\\" + char if char.isspace() or char in "'\"\\" else char
                   for char in token) or "''"


def filter_response_files(args, scratch):
    """A copy of each @FILE argument without wild-only flags, and the
    arguments with response files spelled out (to find -o, -Map and the
    flags wild takes)."""
    out, expanded = [], []
    for arg in args:
        path = Path(arg[1:]) if arg.startswith("@") else None
        if path is None or not path.is_file():
            out.append(arg)
            expanded.append(arg)
            continue
        tokens = response_tokens(path.read_text(errors="surrogateescape"))
        expanded += tokens
        kept = [token for token in tokens if token not in WILD_ONLY_FLAGS]
        if len(kept) == len(tokens):
            out.append(arg)
            continue
        copy = Path(scratch) / f"rsp{len(out)}"
        copy.write_text("\n".join(map(response_quote, kept)) + "\n", errors="surrogateescape")
        out.append(f"@{copy}")
    return out, expanded


def varint(value):
    out = bytearray()
    while True:
        byte = value & 0x7F
        value >>= 7
        if value:
            out.append(byte | 0x80)
        else:
            out.append(byte)
            return bytes(out)


def postcard_bytes(data):
    return varint(len(data)) + data


def elf_sections(data):
    """(name, allocated, merged) by section index, or None for anything
    that is not ELF64 LE."""
    if data[:4] != b"\x7fELF" or data[4] != 2 or data[5] != 1:
        return None
    shoff, = struct.unpack_from("<Q", data, 0x28)
    shentsize, shnum, shstrndx = struct.unpack_from("<HHH", data, 0x3A)
    if shoff == 0:
        return []
    if shnum == 0:
        shnum, = struct.unpack_from("<Q", data, shoff + 0x20)
    if shstrndx == 0xFFFF:
        shstrndx, = struct.unpack_from("<I", data, shoff + 0x28)
    headers = [struct.unpack_from("<IIQQQQIIQQ", data, shoff + i * shentsize) for i in range(shnum)]
    strtab = headers[shstrndx][4]
    names = []
    for header in headers:
        start = strtab + header[0]
        names.append((data[start:data.index(b"\0", start)].decode("utf-8", "replace"),
                      bool(header[2] & 2), bool(header[2] & 0x10)))
    return names


def archive_members(data):
    """identifier -> (start, end) of each member's contents, GNU and BSD names."""
    members, longnames, offset = {}, b"", 8
    while offset + 60 <= len(data):
        header = data[offset:offset + 60]
        name = header[:16].rstrip(b" ")
        size = int(header[48:58].strip() or 0)
        start, end = offset + 60, offset + 60 + size
        if name == b"//":
            longnames = data[start:end]
        elif name not in (b"/", b"/SYM64/", b"__.SYMDEF", b"__.SYMDEF SORTED"):
            if name.startswith(b"#1/"):
                length = int(name[3:])
                name, start = data[start:start + length].rstrip(b"\0"), start + length
            elif name.startswith(b"/") and name[1:].isdigit():
                at = int(name[1:])
                name = longnames[at:longnames.index(b"\n", at)]
            name = name.rstrip(b"/")
            members.setdefault(name, []).append((start, end))
        offset = end + (end & 1)
    return members


def map_entries(text):
    """(file, section name, address, size) for each input section in a map."""
    entries, pending = [], None
    for line in text.splitlines():
        match = re.match(r"^\s+(\S+)\s+0x([0-9a-f]+)\s+0x([0-9a-f]+)\s+(\S.*)$", line)
        if match:
            entries.append((match.group(4), match.group(1), int(match.group(2), 16),
                            int(match.group(3), 16)))
            pending = None
            continue
        match = re.match(r"^\s+(\.\S+)$", line)
        if match:
            pending = match.group(1)
            continue
        match = re.match(r"^\s+0x([0-9a-f]+)\s+0x([0-9a-f]+)\s+(\S.*)$", line)
        if match and pending:
            entries.append((match.group(3), pending, int(match.group(1), 16),
                            int(match.group(2), 16)))
        pending = None
    return entries


def write_layout(map_text, output, cwd):
    entries = [entry for entry in map_entries(map_text)
               if entry[3] and not entry[0].startswith("<") and entry[0] != "linker stubs"]
    # Map contributions already describe the final relaxed input ranges.
    files = {}
    for file_name, section, address, size in entries:
        files.setdefault(file_name, []).append((section, address, size))
    encoded = bytearray()
    count = 0
    for file_name, placed in files.items():
        member = re.match(r"^(.*)\(([^()]*)\)$", file_name)
        path = member.group(1) if member else file_name
        try:
            data = (cwd / path).read_bytes()
        except OSError:
            continue
        entry = None
        if member:
            ranges = archive_members(data).get(member.group(2).encode())
            if not ranges:
                continue
            # A name several members share: the first. Bald's map does not say which.
            entry = ranges[0]
            data = data[entry[0]:entry[1]]
        names = elf_sections(data)
        if names is None:
            continue
        # Same-named sections of one file are taken in index order, as Bald
        # lists them. Like wild's, the layout covers allocated sections only,
        # and no SHF_MERGE ones: their pieces are merged across inputs, so a
        # map entry's range can overlap another's (wild's layout leaves them
        # out too, and linker-diff compares no merge section).
        by_name = {}
        for index, (name, allocated, merged) in enumerate(names):
            by_name.setdefault(name, []).append(index if allocated and not merged else None)
        sections = [None] * len(names)
        for section, address, size in placed:
            candidates = by_name.get(section)
            if candidates:
                index = candidates.pop(0)
                if index is not None:
                    sections[index] = (address, address + size)
        encoded += postcard_bytes(str(cwd / path).encode())
        if entry is None:
            encoded += b"\0"
        else:
            encoded += b"\1" + varint(entry[0]) + varint(entry[1]) + \
                postcard_bytes(member.group(2).encode())
        encoded += varint(len(sections))
        for mem_range in sections:
            encoded += b"\0" if mem_range is None else \
                b"\1" + varint(mem_range[0]) + varint(mem_range[1])
        encoded += b"\0"
        count += 1
    # Layout { files, metrics: Metrics { thunk_count } }.
    Path(str(output) + ".layout").write_bytes(varint(count) + bytes(encoded) + varint(0))


def main():
    bald, real = os.environ["BALD_WILD_BALD"], os.environ["BALD_WILD_REAL"]
    args = sys.argv[1:]
    if os.environ.get("WILD_SAVE_DIR"):
        if os.environ.get("WILD_SAVE_SKIP_LINKING"):
            os.execv(real, [real, *args])
        subprocess.run([real, *args], env=dict(os.environ, WILD_SAVE_SKIP_LINKING="1"),
                       check=False)
    scratch = tempfile.TemporaryDirectory(prefix="bald-wild-rsp-")
    args, expanded = filter_response_files(args, scratch.name)
    layout = "--write-layout" in expanded or os.environ.get("WILD_WRITE_LAYOUT")
    kept, skip = [], False
    for index, arg in enumerate(args):
        if skip:
            skip = False
        elif arg == "-flavor":
            # Wild's own flavor switch; its ELF tests only ever pass gnu.
            if args[index + 1:index + 2] != ["gnu"]:
                sys.exit(f"wild-testsuite-linker.py: unexpected -flavor {args[index + 1:index + 2]}")
            skip = True
        elif arg not in WILD_ONLY_FLAGS:
            kept.append(arg)
    scan = [arg for arg in expanded if arg not in WILD_ONLY_FLAGS]
    env = {k: v for k, v in os.environ.items() if not k.startswith("WILD_")}
    env.setdefault("BALD_CACHE", "0")
    env.setdefault("BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL", "0")
    env.setdefault("BALD_INTERNAL_REPLACE_SPACING", "0")
    output, map_file = "a.out", None
    for index, arg in enumerate(scan):
        if arg == "-o" and index + 1 < len(scan):
            output = scan[index + 1]
        elif arg.startswith("-o") and len(arg) > 2 and not arg.startswith("-o="):
            output = arg[2:]
        elif arg in ("-Map", "--Map") and index + 1 < len(scan):
            map_file = scan[index + 1]
        elif re.match(r"^--?Map=", arg):
            map_file = arg.split("=", 1)[1]
    relocatable = any(arg in ("-r", "--relocatable", "-i") for arg in scan)
    extra = []
    if layout and not relocatable and map_file is None:
        map_file = f"{output}.bald-map"
        extra = [f"-Map={map_file}"]
    result = subprocess.run(["ld.bfd", *kept, *extra], executable=bald, env=env, check=False)
    scratch.cleanup()
    if result.returncode == 0 and layout and relocatable:
        # ET_REL addresses are not final; there is no address placement map.
        # Supply an explicitly empty layout so structural comparison can run.
        write_layout("", Path(output), Path.cwd())
    if result.returncode == 0 and layout and not relocatable:
        cwd = Path.cwd()
        write_layout((cwd / map_file).read_text(errors="replace"), cwd / output, cwd)
        if extra:
            (cwd / map_file).unlink(missing_ok=True)
    sys.exit(result.returncode)


if __name__ == "__main__":
    main()
