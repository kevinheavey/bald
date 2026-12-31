"""Test the actual Linux output guard and handler from a completed release capture."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import cleanup_bindings
import cleanup_calls
import cleanup_guards
import execution_graph as execution
import linux_rename
import native_release
import publication
import release_client
import sweep
from slot import disassemble
from verified import ROOT, TARGET, package, tree_hash

from cleanup_bindings import STAGE, EXIT
GRAPH = {
    **execution.GRAPH,
    STAGE: ["bald-execution", "bald-output-rename", "bald-output-reservation", "bald-par", "bald-path-exchange",
            EXIT, "libc", "nix"],
    "bald-output-rename": [],
    "bald-output-reservation": ["bald-par", "nix"],
    "bald-path-exchange": ["nix"],
    EXIT: ["nix"],
}
HELPERS = {**execution.HELPERS, STAGE: ["errno", "rename"], "bald-output-rename": ["rename"]}
CLIENT = ROOT / "fixtures/reach/cleanup_client.rs"
PROGRAM = "stage_cleanup_check"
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


def check_renames(read, entries, units, labels, tools):
    key = linux_rename.LIBRARY
    label, edits = linux_rename.support(read, entries, [key, STAGE])
    if tools["rename"] != label or entries[key]["label"] != labels[key]:
        raise ValueError("wrong rename dependency")
    linux_rename.ordinary_source(entries[key], units["bald_output_rename"], edits[key])
    return edits[STAGE]


def source_changes(folder, original, calls, aliases, errno, rename):
    files = {"lib.rs", "cleanup.rs", "staging.rs"}
    if any({f.name for f in src.iterdir()} != files for src in (folder, original)):
        raise ValueError("changed staging module set")
    codes = {name: (original / name).read_bytes() for name in files}
    codes["cleanup.rs"] = linux_rename.apply_rename(codes["cleanup.rs"], b"std::fs::rename(&leftover, path)",
                                        "cleanup.rs", ["&PathBuf", "&PathBuf"], rename)
    before, after = b"std::io::Error::last_os_error", b"::rt_errno::Error::last_os_error"
    errors = []
    for key in ("cleanup.rs", "staging.rs"):
        # The second spelling in cleanup.rs belongs to the Windows configuration.
        pos = codes[key].index(before)
        errors.append(dict(file=key, byte=pos, before=before.decode(), after=after.decode()))
        codes[key] = codes[key].replace(before, after, 1)
    if errno["sites"] != errors:
        raise ValueError("changed OS error handling")
    root = (folder / "lib.rs").read_bytes()
    if root != codes["lib.rs"] + EXPORTS:
        raise ValueError("unexpected dispatch exports in the staging library")
    codes["lib.rs"] = root
    with tempfile.TemporaryDirectory() as tmp:
        for key, value in codes.items():
            (Path(tmp) / key).write_bytes(value)
        if tree_hash(Path(tmp)) != calls["input_sha256"]:
            raise ValueError("staged source mismatch before variadic calls")
    sites = []
    for name, word, key, tail in [
            ("syscall", aliases[0], "SIG_BLOCK", ["i32", "&u64", "&mut u64", "usize"]),
            ("syscall", aliases[1], "SIG_SETMASK", ["i32", "&u64", "*mut u64", "usize"]),
            ("fcntl", aliases[2], "F_WRLCK", ["i32"]), ("fcntl", aliases[2], "F_UNLCK", ["i32"])]:
        file = "cleanup.rs" if name == "syscall" else "staging.rs"
        first = "libc::SYS_rt_sigprocmask" if name == "syscall" else "fd, libc::F_SETLEASE"
        needle = f"libc::{name}({first}, libc::{key}".encode()
        if codes[file].count(needle) != 1:
            raise ValueError(f"expected one direct {key} call")
        i = codes[file].index(needle) + len("libc::")
        sites.append(dict(file=file, byte=i, before=name, after=word, symbol=name, promoted=tail, **{"import": word}))
    if calls["sites"] != sites or calls.get("argument_conversions"):
        raise ValueError("changed mask or lease call")
    for site in reversed(sites):
        code, i = codes[site["file"]], site["byte"]
        codes[site["file"]] = code[:i] + site["after"].encode() + code[i+len(site["before"]):]
    if (calls["output_sha256"] != tree_hash(folder)
            or any((folder / name).read_bytes() != data for name, data in codes.items())):
        raise ValueError("unexpected edits to output cleanup")


def checked(run):
    status, read, entries, units, abi, relays, labels, tools, archive = execution.checked(run, GRAPH, HELPERS)
    folder = package(labels[STAGE], "bald_output_stage")
    unit = units["bald_output_stage"]
    aliases = cleanup_bindings.signatures(abi)
    edits = entries[STAGE]["transformations"]
    rules = {e["rule"]: e for e in edits}
    if len(rules) != len(edits) or rules.keys() != {
            linux_rename.RULE, "packed integer records", "thread-local OS error", "resolved method forwarding", "variadic C imports",
            "application binding re-export"}:
        raise ValueError("review the edits to the staging library")
    errno = rules["thread-local OS error"]
    support = json.loads((folder / "errno-dependency.json").read_bytes())
    helper = package(tools["errno"], "rt_errno")
    if (errno["support"] != support or support["symbol"] != "__errno_location" or support["target"] != TARGET
            or support["runtime_sha256"] != abi["runtime_sha256"] or errno["removed_imports"]
            or support["source_sha256"] != sha256((helper / "src/lib.rs").read_bytes()).hexdigest()
            or support["source_sha256"] != sha256((ROOT / "src/errno/lib.rs").read_bytes()).hexdigest()
            or support["export"] != dict(weak=False, ifunc=False, version=cleanup_bindings.VERSION)
            or errno["rust_mir_sha256"] != abi["consumers"][STAGE]["checks"]["mir_sha256"]
            or read("errno-probe.json") != {"label": tools["errno"], "status": {"stage": "passed MIR"}}):
        raise ValueError("unverified OS error lookup")
    calls = json.loads((folder / "foreign-calls.json").read_bytes())
    if (calls["provider"] != "libc" or calls["provider_label"] != labels["libc"]
            or calls["consumer"] != STAGE or calls["package_id"] != unit["package_id"]
            or calls["checked"] != ["library", "test"] or calls["removed_imports"]
            or calls["classification"] != "foreign" or "consumer_label" in calls
            or rules["variadic C imports"] != dict(calls, consumer_label=labels[STAGE])):
        raise ValueError("unverified signal mask or file lease calls")
    cleanup_bindings.shared_graph(abi, calls, entries, units, GRAPH)
    rename = check_renames(read, entries, units, labels, tools)
    source_changes(folder / "src", Path(unit["source"]).parent, calls, aliases, errno, rename)
    return read, (status, labels, units, relays, archive, aliases, CLIENT.read_bytes())


def adapters(binary, calls):
    symbols = subprocess.check_output(["nm", "-D", "--undefined-only", binary], text=True).splitlines()
    for name in ("__errno_location", "raise", "signal", "sigaction", "syscall", "unlink", "mmap", "explicit_bzero"):
        version = "GLIBC_2.25" if name == "explicit_bzero" else cleanup_bindings.VERSION
        if sum(row.split() == ["U", f"{name}@{version}"] for row in symbols) != 1:
            raise ValueError(f"unexpected import {name}")
    # These are the two five-word SysV calls to the same variadic routine.
    # The 32-bit signal operation is signed. The two pointers have full width.
    for alias in calls[:2]:
        body = disassemble(binary, f"libc::unix::linux_like::linux::{alias}::adapter")
        sequence = re.sub(r"[0-9a-f]+: ", "", " ".join(body.split()))
        expected = ("mov rdi,QWORD PTR [r10-0x20] mov rsi,QWORD PTR [r10-0x28] movsxd rsi,esi "
                    "mov rdx,QWORD PTR [r10-0x30] mov rcx,QWORD PTR [r10-0x38] mov r8,QWORD PTR [r10-0x40] ")
        if not re.search(re.escape(expected) + r"call [0-9a-f]+ <syscall> ", sequence):
            raise ValueError("changed mask adapter")
    stub = " ".join(disassemble(binary, "syscall").split())
    if not re.search(r"mov eax,0x8 [0-9a-f]+: jmp r11$", stub):
        raise ValueError("changed variadic vector register bound")


def compare(run):
    read, inputs = checked(run)
    status, labels, units, relays, archive, aliases, source = inputs
    with tempfile.TemporaryDirectory() as tmp:
        rust, artifacts = native_release.exact_reference(Path(tmp), PROGRAM, source, units)
        release_client.cargo_configuration(read, units, rust.parent, artifacts)
        cleanup_guards.rust(artifacts)
        reference = dict(cleanup=cleanup_calls.exercise(rust, False), publication=publication.exercise(rust),
                         sweep=sweep.exercise(rust, False))
    cleanup_guards.rattle(labels[STAGE])

    def linked(binary):
        adapters(binary, aliases)
        return dict(cleanup=cleanup_calls.exercise(binary, True), publication=publication.exercise(binary),
                    sweep=sweep.exercise(binary, True))

    observed = release_client.translated_dependencies([labels[STAGE], labels["libc"]], source, PROGRAM, linked)
    if observed != reference or checked(run)[1] != inputs:
        raise ValueError("signal outcomes or release inputs changed")
    print(json.dumps(dict(capture=run.name, capture_status=status, library=labels[STAGE], dependencies=len(units)-1,
                          checked_replays=relays, queue_archive=archive, client_sha256=sha256(source).hexdigest(),
                          guard_rejected=["Send", "Sync"], rattle_additional_open_flags=["O_NOCTTY"],
                          execution="UNPROVED", cases=observed), sort_keys=True))


if __name__ == "__main__":
    compare(Path(sys.argv[1]).resolve(strict=True))
