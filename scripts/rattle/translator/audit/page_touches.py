"""Exercise both page-touch loops against the release graph on Linux x86-64."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import execution_graph as execution
import memmap
import native_release
import page_touch_calls
import release_client
from verified import ROOT, TARGET, completed, package
from volatile_object import check_archive, check_bindings

ARENA = "bald-arena-stock"
POLICY = "bald-memory-advice"
OUTPUT = "bald-output-populate"
WRITER = "bald-output-populate-write"
MAP = "memmap2"
GRAPH = {
    **execution.GRAPH,
    ARENA: ["bald-execution", POLICY, "bald-par"],
    POLICY: ["bald-par", "libc", "nix"],
    OUTPUT: ["bald-execution", WRITER, "bald-par", "libc", MAP, "nix"],
    WRITER: [POLICY, "libc", MAP],
    MAP: ["libc"],
}
HELPERS = {**execution.HELPERS, ARENA: ["byte-store"], OUTPUT: ["byte-store"], MAP: ["errno"]}
PROGRAM = "page_touches"
CLIENT = ROOT / "fixtures/reach/page_touches.rs"
SYMBOL = "bald_volatile_write_u8"
STORE = bytes.fromhex("40 88 37 c3")
FACADE = (b"pub use ::core::ptr::write_volatile;\n"
          b"#[allow(non_camel_case_types)] pub type via_ptr = *mut u8;\n")
EXPORTS = b"""
#[doc(hidden)]
pub mod __bald_dispatch {
pub use ::bald_par::__bald_dispatch::{AsMutText, TextView};
pub use ::bald_par::__bald_dispatch::{ForwardClone};
pub use ::bald_execution::__bald_dispatch::{ForwardIoWrite};
pub use ::bald_par::__bald_dispatch::{ForwardIterator, ForwardDoubleEndedIterator};
pub use ::bald_par::__bald_dispatch::{ForwardWrite};
}
"""


def check_native(native, label, folder, version):
    check_archive(native, folder, version, "byte_store", [SYMBOL])
    symbol = dict(code_sha256=sha256(STORE).hexdigest(), llvm_memory="store volatile i8 %value, ptr %dst, align 1")
    if native["symbols"][SYMBOL] != symbol:
        raise ValueError("changed byte store width or volatility")
    return dict(archive=native, library=label, target=TARGET, rust_facade_sha256=sha256(FACADE).hexdigest())


def check_edit(key, edit, support, source, result):
    if key == ARENA:
        operation = "function"
        before, after = b"std::ptr::write_volatile", b"::rt_byte_store::write_volatile"
    elif key == OUTPUT:
        operation = "method"
        receiver = b"((address + page) as *mut u8)"
        before = receiver + b".write_volatile("
        after = b"::rt_byte_store::via_ptr::write_volatile(" + receiver + b", "
    else:
        raise ValueError("unexpected caller")
    if source.count(before) != 1:
        raise ValueError("expected exactly one page touch")
    site = dict(file="lib.rs", byte=source.index(before), operation=operation,
                before=before.decode(), after=after.decode())
    hashes = edit["rust_mir_sha256"]
    if (edit["classification"] != "foreign" or edit["support"] != support or edit["removed_imports"]
            or edit["sites"] != [site] or len(hashes) != 2
            or any(not re.fullmatch("[0-9a-f]{64}", digest) for digest in hashes)
            or source.replace(before, after) + EXPORTS != result):
        raise ValueError(f"changed page-touch code in {key}")


def check_caller(key, unit, entry, support):
    folder = package(entry["label"], key.replace("-", "_"))
    if json.loads((folder / "byte-store-dependency.json").read_bytes()) != support:
        raise ValueError("changed volatile store support")
    edit, = [e for e in entry["transformations"] if e["rule"] == "volatile byte store"]
    original = Path(unit["source"]).parent
    published = folder / "src"

    def files(path):
        return {f.relative_to(path): f.read_bytes() for f in path.rglob("*") if f.is_file()}

    before, after = files(original), files(published)
    check_edit(key, edit, support, before.pop(Path("lib.rs")), after.pop(Path("lib.rs")))
    if before != after:
        raise ValueError(f"additional edits in {key}")


def check_mappings(entry, unit, label, errno_label, libc_label, abi):
    caller = package(label, "memmap2")
    memmap.check_edits(Path(unit["source"]).parent, caller / "src")
    helper = package(errno_label, "rt_errno")
    runtime = Path(subprocess.check_output(["cc", "-print-file-name=libc.so.6"], text=True).strip()).resolve(strict=True)
    memmap.check_compiler(entry["transformations"], package(libc_label, "libc"), caller, runtime, abi,
                          helper, errno_label)


def checked(run):
    status, read, entries, units, abi, relays, labels, tools, _ = execution.checked(run, GRAPH, HELPERS)
    check_mappings(entries[MAP], units[MAP], labels[MAP], tools["errno"], labels["libc"], abi)
    label = tools["byte-store"]
    folder = package(label, "rt_byte_store")
    native = json.loads((folder / "native.json").read_bytes())
    manifest, _ = completed(run, ["reach", "bald", "--release"])
    for name in ("byte-store", "errno"):
        if read(f"{name}-probe.json") != {"label": tools[name], "status": {"stage": "passed MIR"}}:
            raise ValueError(f"missing {name} MIR check")
    support = check_native(native, label, folder, manifest["tools"]["rustc"])
    for key in [ARENA, OUTPUT]:
        check_caller(key, units[key.replace("-", "_")], entries[key], support)
    return read, (status, units, labels, relays, native["sha256"], CLIENT.read_bytes())


def linked(binary):
    sections, symbols = (subprocess.check_output(["objdump", flag, binary], text=True) for flag in ("-h", "-t"))
    check_bindings(binary.read_bytes(), sections, symbols, "rt_byte_store", {SYMBOL: STORE}, adapters=True)
    return page_touch_calls.exercise(binary)


def main(run):
    read, inputs = checked(run)
    status, units, labels, relays, archive, source = inputs
    with tempfile.TemporaryDirectory() as temp:
        rust, artifacts = native_release.exact_reference(Path(temp), PROGRAM, source, units)
        release_client.cargo_configuration(read, units, rust.parent, artifacts)
        reference = page_touch_calls.exercise(rust)
    libraries = [labels[key] for key in (ARENA, POLICY, OUTPUT, MAP)]
    results = release_client.translated_dependencies(libraries, source, PROGRAM, linked)
    if reference != results or checked(run)[1] != inputs:
        raise ValueError("page touches or audit inputs changed")
    print(json.dumps(dict(capture=run.name, capture_status=status, packages=len(units), libraries=libraries,
                          checked_replays=relays, driver_sha256=sha256(source).hexdigest(), native_sha256=archive,
                          execution="UNPROVED", cases=results), sort_keys=True))


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(strict=True))
