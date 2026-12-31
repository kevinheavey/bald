"""Validate the Linux program-name load in the library and final image."""
from hashlib import sha256
import json
import re
import struct
import subprocess
import tempfile
from pathlib import Path

from diagnostic_edits import forwarding
from verified import TARGET
import application

SLOT = "program_invocation_name"
LOAD = bytes.fromhex("48 8b 05 00 00 00 00 48 8b 00 c3")


def checked_source(before, after, entry):
    name = entry["accessor"]
    if not re.fullmatch(r"__bald_pointer_[a-f0-9]{32}", name):
        raise ValueError("unexpected C accessor name")
    declaration = b"static program_invocation_name: *const std::ffi::c_char;"
    read = b"unsafe { program_invocation_name }"
    if (before.count(declaration) != 1 or before.count(read) != 1
            or entry["file"] != "lib.rs" or entry["kind"] != "i8" or entry["symbol"] != SLOT
            or entry["classification"] != "foreign"
            or entry["declaration"] != before.index(declaration) + len(b"static ")
            or entry["byte"] != before.index(read) + len(b"unsafe { ")):
        raise ValueError("unmatched C pointer read")
    expected = before.replace(declaration, f"fn {name}() -> *const std::ffi::c_char;".encode())
    expected = expected.replace(read, f"unsafe {{ {name}() }}".encode())
    if forwarding(after, b"bald_env") != expected:
        raise ValueError("unexpected argument reader changes")
    evidence = entry["verification"]
    if (evidence["mir_opt_level"], evidence["owner"], evidence["destination"]) != (3, "::proc_cmdline_is_argv", 2):
        raise ValueError("different pointer owner or destination")
    application.check_bodies(evidence)
    return name


def checked_archive(path, edit, compiler):
    name = edit["accessor"]
    native = edit["native"]
    archive, record = path / "native.a", path / "native.json"
    build = (path / "BUILD.bazel").read_text()
    body = (path / "accessor.rs").read_bytes()
    expected = f'''#![no_std]
unsafe extern "C" {{
    static {SLOT}: *const i8;
}}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn {name}() -> *const i8 {{
    unsafe {{ {SLOT} }}
}}
'''.encode()
    digest = sha256(archive.read_bytes()).hexdigest()
    code = dict(code_sha256=sha256(LOAD).hexdigest(), code_bytes=len(LOAD),
                relocation=dict(type="R_X86_64_GOTPCREL", offset=3, addend=-4, symbol=SLOT))
    if (native != json.loads(record.read_bytes()) or native["sha256"] != digest
            or native["host_sha256"] != sha256(body).hexdigest() or body != expected
            or native["target"] != TARGET or native["rustc"].strip() != compiler.strip()
            or native["definitions"] != {name: "native.o"} or native["undefined"] != [SLOT]
            or native["accessor"] != dict(name=name, result="*const i8", object=code)
            or native["requires_review"] is not True
            or build.count(f'cc_deps = [":native_{digest}"]') != 1
            or f"'{digest}  $@'" not in build or f"'{sha256(record.read_bytes()).hexdigest()}  $(location native.json)'" not in build):
        raise ValueError("unreviewed argument accessor")
    if subprocess.check_output(["llvm-ar", "t", archive]) != b"native.o\n":
        raise ValueError("extra client archive members")
    obj = subprocess.check_output(["llvm-ar", "p", archive, "native.o"])
    with tempfile.TemporaryDirectory() as temp:
        original = Path(temp) / "native.o"
        raw = Path(temp) / "text"
        original.write_bytes(obj)
        subprocess.run(["objcopy", "--only-section=.text." + name, "-O", "binary", original, raw], check=True)
        relocs = subprocess.check_output(["readelf", "-rW", original], text=True)
        entries = [line.split() for line in relocs.splitlines() if "R_X86_64_" in line]
        if (raw.read_bytes() != LOAD or len(entries) != 1 or int(entries[0][0], 16) != 3
                or entries[0][2] != "R_X86_64_GOTPCREL" or entries[0][4:] != [SLOT, "-", "4"]):
            raise ValueError("unexpected pointer object or GOT slot")
    return digest


def linked_load(data, start, offset, address, relocs):
    index = offset + address - start
    code = data[index:index + len(LOAD)]
    if (address < start or len(code) != len(LOAD) or code[:3] != LOAD[:3] or code[7:] != LOAD[7:]):
        raise ValueError("unexpected linked accessor")
    slot = address + 7 + struct.unpack_from("<i", code, 3)[0]
    targets = [r for r in map(str.split, relocs.splitlines()) if len(r) >= 5
               and r[2] == "R_X86_64_GLOB_DAT" and int(r[0], 16) == slot]
    if len(targets) != 1 or targets[0][4].split("@", 1)[0] != SLOT or targets[0][5:] != ["+", "0"]:
        raise ValueError("linked getter reads a different C variable")


def check_image(target, name, sections, symbols):
    entry, = [r for r in map(str.split, symbols.splitlines())
              if len(r) == 6 and r[1:4] == ["g", "F", ".text"] and r[5] == name]
    text, = [r for r in map(str.split, sections.splitlines()) if r[1:2] == [".text"]]
    size, start, offset = (int(text[n], 16) for n in (2, 3, 5))
    address = int(entry[0], 16)
    if int(entry[4], 16) != len(LOAD) or address + len(LOAD) > start + size:
        raise ValueError("C accessor not inside native text")
    linked_load(target.read_bytes(), start, offset, address, subprocess.check_output(["readelf", "-rW", target], text=True))
