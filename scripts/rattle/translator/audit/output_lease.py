"""Exercise the actual release file-lease caller with its projected GNU C imports."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import application
import lease_trace
from measure import digest
import native_release
import release_client
from verified import ROOT, TARGET, package, tree_hash

LEASE = "bald-output-lease"
GRAPH = {
    LEASE: ["libc", "linux_raw_sys", "nix"],
    "nix": ["bitflags", "cfg_if", "libc"],
    "libc": [], "linux_raw_sys": [], "bitflags": [], "cfg_if": [],
}
PROGRAM = "lease_driver"
SOURCE = ROOT / "fixtures/reach/output_lease.rs"
POINTER = "*const ::core::ffi::c_void"
OWNER = "linux_raw_sys::general::f_owner_ex"


def declarations(folder, abi):
    """Check the exact declarations used by the caller in both compiler inputs."""
    fixed, rust = folder / "src/lib.rt", folder / "rust/lib.rs"
    if (abi["source_sha256"] != digest(fixed) or abi["rust_sha256"] != digest(rust)
            or abi["proof_sha256"] != digest(folder / "proofs/Lib.antt")
            or (folder / "src/lib.rs").exists()):
        raise ValueError("changed binding sources")
    code, control = fixed.read_text(), rust.read_text()
    uses = abi["consumers"][LEASE]["uses"]
    constants = {"F_GETLEASE": 1025, "F_RDLCK": 0, "F_SETLEASE": 1024}
    functions = {}
    for name in uses:
        record = abi["declarations"][name]
        if name in constants:
            item = f"pub const {name}: i32 = {constants[name]};"
            if record["symbol"] is not None or control.count(item) != 1:
                raise ValueError(f"unexpected constant {name}")
        else:
            shape = record["variadic"]
            tail = tuple(shape["promoted"])
            args = "v0: i32, v1: i32"
            link = ""
            if tail:
                word, = tail
                if (not re.fullmatch(r"fcntl_rattle_va_[1-9][0-9]*", name) or shape.get("link_name") != "fcntl"):
                    raise ValueError("missing fcntl link name")
                link = '#[link_name = "fcntl"] '
                original = f"pub use self::fcntl as {name};"
                args += f", v2: {word}"
            else:
                if name != "fcntl" or "link_name" in shape:
                    raise ValueError("changed two-argument fcntl")
                original = 'unsafe extern "C" { pub fn fcntl(v0: i32, v1: i32, ...) -> i32; }'
            item = f'unsafe extern "C" {{ {link}pub fn {name}({args}) -> i32; }}'
            if (shape["fixed"] != 2 or tail in functions or shape["rust_item"] != original
                    or record["symbol"] != {"ifunc": False, "version": "GLIBC_2.2.5", "weak": True}
                    or control.count(original) != 1):
                raise ValueError("unexpected GNU variadic declaration")
            functions[tail] = name
        if record["item"] != item or code.count(item) != 1:
            raise ValueError(f"changed lease declaration {name}")
    if (set(functions) != {(), (POINTER,), ("i32",)}
            or set(uses) != constants.keys() | set(functions.values())):
        raise ValueError("incomplete lease declarations")
    return functions


def owner_conversion(original, address):
    """F_SETOWN_EX takes a const pointer to two consecutive 32-bit integers."""
    fields = [dict(name="type_", ty="i32", offset=0), dict(name="pid", ty="i32", offset=4)]
    layout = dict(path=OWNER, mutable=False, size=8, align=4, fields=fields)
    checks = [f"size_of::<::{OWNER}>() == 8", f"align_of::<::{OWNER}>() == 4",
              f"offset_of!(::{OWNER}, type_) == 0", f"offset_of!(::{OWNER}, pid) == 4"]
    assertions = "".join(f"const _: () = ::core::assert!(::core::mem::{expression}); " for expression in checks)
    replacement = f"{{{assertions} (&owner) as *const ::{OWNER} as {POINTER}}}"
    if (original.count(b"&owner") != 1 or address != dict(
            file="lib.rs", byte=original.index(b"&owner"), original_type=OWNER, abi_type=POINTER,
            before="&owner", after=replacement, operation="record address", layout=layout)):
        raise ValueError("unexpected owner layout or conversion")
    return original.replace(b"&owner", replacement.encode())


def call_sites(original, calls, functions):
    address, = calls["argument_conversions"]
    converted = owner_conversion(original, address)
    result = converted
    sites = []
    for word, operand in [(POINTER, b"F_SETOWN_EX as i32"), ("i32", b"libc::F_SETLEASE")]:
        symbol = functions[(word,)]
        needle = b"libc::fcntl(fd, " + operand + b","
        if converted.count(needle) != 1:
            raise ValueError("unexpected fcntl command")
        sites.append(dict(file="lib.rs", byte=converted.index(needle) + len(b"libc::"), symbol="fcntl",
                          promoted=[word], before="fcntl", after=symbol, **{"import": symbol}))
        result = result.replace(needle, needle.replace(b"fcntl", symbol.encode()))
    if (calls["sites"] != sites or result.count(b"libc::fcntl(") != 1
            or b"libc::fcntl(guard.as_raw_fd(), libc::F_GETLEASE)" not in result):
        raise ValueError("changed fcntl call sites")
    return result


def verify_caller(path, entries, selected, abi, functions, probe):
    """Reconstruct exactly the changed expressions from the original release library."""
    error, layout, foreign, reexport = entries[LEASE]["transformations"]
    if (layout["rule"] != "packed integer records" or layout["classification"] != "experimental"
            or any(layout[k] != [] for k in ("nominal_types", "records", "rust_layout", "sites", "unions"))
            or reexport != application.checked_reexport(entries, abi, LEASE, "libc")):
        raise ValueError("unreviewed changes to the file-lease consumer")
    application.checked_reexport(entries, abi, "nix", "libc")
    approved = abi["consumers"][LEASE]["checks"]
    dependency = json.loads((path / "errno-dependency.json").read_bytes())
    label = dependency["library"]
    helper = package(label, "rt_errno")
    unit = selected["bald_output_lease"]
    source = Path(unit["source"]).read_bytes()
    before, after = b"io::Error::last_os_error", b"::rt_errno::Error::last_os_error"
    if (probe != {"label": label, "status": {"stage": "passed MIR"}} or dependency != error["support"]
            or dependency["symbol"] != "__errno_location" or dependency["target"] != TARGET
            or dependency["export"] != dict(weak=False, version="GLIBC_2.2.5", ifunc=False)
            or dependency["source_sha256"] != digest(helper / "src/lib.rs")
            or dependency["source_sha256"] != digest(ROOT / "src/errno/lib.rs")
            or dependency["rust_facade_sha256"] != sha256(b"pub use ::std::io::Error;\n").hexdigest()
            or dependency["runtime_sha256"] != abi["runtime_sha256"] or error["removed_imports"]
            or error["classification"] != "foreign" or error["rule"] != "thread-local OS error"
            or error["rust_mir_sha256"] != approved["mir_sha256"] or source.count(before) != 1
            or error["sites"] != [dict(file="lib.rs", before=before.decode(), after=after.decode(), byte=source.index(before))]):
        raise ValueError("unverified OS error handling")
    calls = json.loads((path / "foreign-calls.json").read_bytes())
    stage = source.replace(before, after)
    output = call_sites(stage, calls, functions)
    if (calls["provider"] != "libc" or calls["provider_label"] != entries["libc"]["label"]
            or calls["consumer"] != LEASE or calls["package_id"] != unit["package_id"]
            or calls["checked"] != ["library", "test"] or calls["removed_imports"]
            or calls["classification"] != "foreign" or calls["rule"] != "variadic C imports"
            or "consumer_label" in calls or foreign != dict(calls, consumer_label=entries[LEASE]["label"])
            or calls["output_sha256"] != tree_hash(path / "src")
            or set(f.name for f in (path / "src").iterdir()) != {"lib.rs"}
            or (path / "src/lib.rs").read_bytes() != output):
        raise ValueError("unreviewed change to lease caller")
    with tempfile.TemporaryDirectory() as td:
        original = Path(td) / "lib.rs"
        original.write_bytes(source)
        if tree_hash(original.parent) != unit["original_sha256"]:
            raise ValueError("unexpected lease source files")
        original.write_bytes(stage)
        if tree_hash(original.parent) != calls["input_sha256"]:
            raise ValueError("unexpected input to variadic translation")
    return label


def checked(run):
    read, entries, selected, abi = application.binding_survey(run, GRAPH, "libc")
    paths = {k: package(unit["label"], k.replace("-", "_")) for k, unit in entries.items()}
    runtime = Path(subprocess.check_output(["cc", "-print-file-name=libc.so.6"], text=True).strip()).resolve(strict=True)
    if abi["runtime_sha256"] != digest(runtime):
        raise ValueError("different GNU C library")
    functions = declarations(paths["libc"], abi)
    errno = verify_caller(paths[LEASE], entries, selected, abi, functions, read("errno-probe.json"))
    labels = {k: entry["label"] for k, entry in entries.items()}
    for key, deps in GRAPH.items():
        extra = [errno] if key == LEASE else []
        application.check_deps(paths[key], [labels[dep] for dep in deps] + extra)
    return read, selected, labels, abi["runtime_sha256"]


def main(run):
    read, selected, labels, runtime = checked(run)
    source = SOURCE.read_bytes()
    with tempfile.TemporaryDirectory() as name:
        control, artifacts = native_release.exact_reference(Path(name), PROGRAM, source, selected)
        release_client.cargo_configuration(read, selected, control.parent, artifacts)
        rust = lease_trace.check(control)
    rattle = release_client.translated(labels[LEASE], source, PROGRAM, lease_trace.check)
    if (checked(run)[1:] != (selected, labels, runtime) or source != SOURCE.read_bytes()):
        raise ValueError("inputs changed during the test")
    print(json.dumps(dict(proved=False, runtime_sha256=runtime, labels=labels, source=sha256(source).hexdigest(),
                          rust=rust, rattle=rattle), sort_keys=True, indent=2))


if __name__ == "__main__":
    main(Path(sys.argv[1]))
