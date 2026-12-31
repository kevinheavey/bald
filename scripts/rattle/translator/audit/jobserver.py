"""Exercise the actual Linux jobserver and private cyclic owner in a release survey."""
from hashlib import sha256
import json
from pathlib import Path
import sys
import tempfile

import application
import cyclic
import diagnostic_clients
import jobserver_calls
import execution_graph as execution
import native_release
import release_client
from verified import ROOT, package

JOB = "bald-jobserver-unix"
PROGRAM = "jobserver_probe"
CLIENT = ROOT / "fixtures/reach/jobserver.rs"
GRAPH = {
    **execution.GRAPH,
    JOB: ["bald-env", "bald-execution", "bald-jobserver-tokens", "bald-par", "libc", "nix", "rayon", "rustix"],
    "bald-env": ["bald-par"], "bald-jobserver-tokens": [],
}
HELPERS = {**execution.HELPERS, "bald-env": ["command"]}
USES = ["F_GETFL", "O_ACCMODE", "O_CLOEXEC", "O_NONBLOCK", "O_PATH", "O_RDONLY", "O_WRONLY", "Padding",
        "S_IFIFO", "S_IFMT", "dev_t", "fcntl", "fstat", "ino_t", "type::stat"]
CALLS = {"fcntl": execution.GET,
         "fstat": 'unsafe extern "C" { pub fn fstat(v0: i32, v1: *mut crate::stat) -> i32; }'}
EXPORTS = b"""
#[doc(hidden)]
pub mod __bald_dispatch {
pub use ::rayon::__bald_dispatch::{AsMutText, TextView};
pub use ::rayon::__bald_dispatch::{ForwardClone};
pub use ::bald_execution::__bald_dispatch::{ForwardIoWrite};
pub use ::rayon::__bald_dispatch::{ForwardIterator, ForwardDoubleEndedIterator};
pub use ::rayon::__bald_dispatch::{ForwardWrite};
}
"""


def check_edit(changes, original, published):
    edit, = [e for e in changes if e["rule"] == "private cyclic ownership"]
    template = cyclic.TEMPLATE.read_bytes()
    if (sorted(e["rule"] for e in changes) != sorted([edit["rule"], "resolved method forwarding",
            "packed integer records", "application binding re-export"])
            or edit["payload"] != "Shared" or edit["classification"] != "compatibility"
            or edit["requires_review"] is not True or edit["file"] != "lib.rs"
            or sha256(template).hexdigest() != edit["helper_sha256"]):
        raise ValueError("unexpected jobserver edit or helper")
    application.check_bodies(edit)
    expected = []
    for old, suffix, new in [(b"Arc", b"<Shared>", "Owner"), (b"Weak", b"<Shared>", "Observer"),
                             (b"Arc", b"::new_cyclic(", "Owner"), (b"Arc", b"::downgrade(&slots.shared)", "Owner")]:
        if original.count(old + suffix) != 1:
            raise ValueError("expected one jobserver handle")
        expected.append(dict(byte=original.index(old + suffix), before=old.decode(), after="__BaldCyclic" + new))
    expected.sort(key=lambda site: site["byte"], reverse=True)
    if edit["sites"] != expected:
        raise ValueError("changed cyclic handle sites")
    for site in expected:
        i = site["byte"]
        original = original[:i] + site["after"].encode() + original[i+len(site["before"]):]
    if original + b"\n" + template + EXPORTS != published:
        raise ValueError("unexpected jobserver source change")
    return edit["helper_sha256"]


def signatures(declarations):
    execution.get_flags(declarations)
    if declarations["fstat"] != dict(item=CALLS["fstat"], modules=["unix"],
                                     symbol=dict(ifunc=False, weak=True, version="GLIBC_2.33")):
        raise ValueError("changed fstat calling convention")
    layout = declarations["type::stat"]["layout"]
    fields = [(f["field"], f["offset"], f["type"]) for f in layout["fields"]
              if f["field"] in ("st_dev", "st_ino", "st_mode")]
    if (layout["size"] != 144 or layout["alignment"] != 8
            or fields != [("st_dev", 0, "u64"), ("st_ino", 8, "u64"), ("st_mode", 24, "u32")]):
        raise ValueError("changed stat layout")


def checked(run):
    status, read, entries, units, abi, relays, labels, tools, archive = execution.checked(run, GRAPH, HELPERS)
    signatures(abi["declarations"])
    if (abi["consumers"][JOB]["uses"] != USES
            or relays != ["bald-execution", JOB, "bald-thread-reservoir", "nix"]
            or tools["command"] != diagnostic_clients.command(read, entries)):
        raise ValueError("unreviewed jobserver dependencies")
    original = Path(units["bald_jobserver_unix"]["source"])
    folder = package(labels[JOB], "bald_jobserver_unix") / "src"
    for path in (original.parent, folder):
        if sorted(p.name for p in path.iterdir()) != ["lib.rs"]:
            raise ValueError("changed jobserver module set")
    owner = check_edit(entries[JOB]["transformations"], original.read_bytes(), (folder / "lib.rs").read_bytes())
    return read, (status, labels, units, relays, owner, archive, CLIENT.read_bytes())


def linked(binary):
    execution.idle_client(binary, {"fcntl": "GLIBC_2.2.5", "fstat": "GLIBC_2.33"})
    return jobserver_calls.exercise(binary, True)


def compare(run):
    read, inputs = checked(run)
    status, labels, units, relays, owner, archive, source = inputs
    with tempfile.TemporaryDirectory() as temp:
        rust, artifacts = native_release.exact_reference(Path(temp), PROGRAM, source, units)
        release_client.cargo_configuration(read, units, rust.parent, artifacts)
        reference = jobserver_calls.exercise(rust, False)
    result = release_client.translated_dependencies([labels[JOB], labels["bald-execution"]], source, PROGRAM, linked)
    if result != reference or checked(run)[1] != inputs:
        raise ValueError("changed jobserver cases or inputs")
    print(json.dumps(dict(capture=run.name, capture_status=status, library=labels[JOB], dependencies=len(units) - 1,
                          checked_replays=relays, client_sha256=sha256(source).hexdigest(), queue_archive=archive,
                          cyclic_helper_sha256=owner, execution="UNPROVED", cases=result, race_freedom="unestablished",
                          rattle_additional_open_flags=["O_NOCTTY"]), sort_keys=True))


if __name__ == "__main__":
    compare(Path(sys.argv[1]).resolve(strict=True))
