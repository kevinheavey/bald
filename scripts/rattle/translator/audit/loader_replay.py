"""Exercise argument handoff in the actual Linux loader library from a release build."""
from hashlib import sha256
import json
from pathlib import Path
import sys
import tempfile

import application
import diagnostic_clients
import execution_graph as execution
import loader_calls
import native_release
import release_client
from verified import ROOT, package

LOADER = "bald-loader-host"
PROGRAM = "replay_test"
CLIENT = ROOT / "fixtures/reach/loader_replay.rs"
GRAPH = {
    **execution.GRAPH,
    LOADER: ["anyhow", "bald-dynamic-library", "bald-env", "bald-error", "bald-error-core", "bald-par",
             "bald-response", "libc", "nix", "rustix", "tempfile"],
    "bald-env": ["bald-par"], "anyhow": [], "bald-input-file-name": [],
    "bald-dynamic-library": ["anyhow", "bald-execution", "bald-par", "libc"],
    "bald-args-spelling": ["bald-par"], "bald-byte-search": ["libc"],
    "bald-driver-option-bounds": ["bald-args-spelling"],
    "bald-driver-options": ["bald-args-spelling", "bald-driver-option-bounds", "bald-driver-options-trie", "bald-env"],
    "bald-driver-options-trie": [],
    "bald-error": ["anyhow", "bald-env", "bald-error-core", "bald-input-file-name"],
    "bald-error-core": ["anyhow"],
    "bald-native-argv": ["bald-env", "bald-input-file-name"],
    "bald-response": ["anyhow", "bald-args-spelling", "bald-driver-options", "bald-env", "bald-error",
                      "bald-error-core", "bald-native-argv", "bald-response-bytes"],
    "bald-response-bytes": ["anyhow", "bald-byte-search", "bald-native-argv"],
}
HELPERS = {**execution.HELPERS, "bald-env": ["command"], LOADER: ["command"]}
ITEM = "ToOwned::to_owned"
QUALIFIED = "<::std::ffi::OsStr as ToOwned>::to_owned"
EXPORTS = b"""
#[doc(hidden)]
pub mod __bald_dispatch {
pub use ::bald_response::__bald_dispatch::{AsMutText, TextView};
pub use ::tempfile::__bald_dispatch::{ForwardClone};
pub use ::tempfile::__bald_dispatch::{ForwardIoWrite};
pub use ::bald_response::__bald_dispatch::{ForwardIterator, ForwardDoubleEndedIterator};
pub use ::bald_response::__bald_dispatch::{ForwardWrite};
}
"""


def check_edit(edits, original, published):
    edit, = [e for e in edits if e["rule"] == "explicit ToOwned receiver"]
    if (sorted(e["rule"] for e in edits) != sorted([edit["rule"], "resolved method forwarding",
            "process command builder", "application binding re-export", "packed integer records"])
            or edit["classification"] != "compatibility" or edit["sites"] != [
                dict(file="lib.rs", byte=original.index(ITEM.encode()), before=ITEM, after=QUALIFIED,
                     receiver="std::ffi::OsStr", library=True, test=True)]):
        raise ValueError("unexpected loader edits")
    application.check_bodies(edit)
    for before, after in [(ITEM, QUALIFIED), ("std::process::Command::new", "::rt_command::Command::new"),
                          ("std::os::unix::process::CommandExt", "::rt_command          ::CommandExt")]:
        if original.count(before.encode()) != 1:
            raise ValueError("missing loader site")
        original = original.replace(before.encode(), after.encode())
    if original + EXPORTS != published:
        raise ValueError("changed loader implementation")


def checked(run):
    status, read, entries, units, abi, relays, labels, tools, archive = execution.checked(run, GRAPH, HELPERS)
    execution.get_flags(abi["declarations"])
    directory = package(labels[LOADER], "bald_loader_host")
    command = json.loads((directory / "command-dependency.json").read_bytes())
    if (abi["consumers"][LOADER]["uses"] != ["F_GETFD", "fcntl"]
            or relays != ["bald-dynamic-library", "bald-execution", LOADER, "bald-thread-reservoir", "nix"]
            or tools["command"] != diagnostic_clients.command(read, entries)
            or command not in entries[LOADER]["transformations"] or command["library"] != tools["command"]):
        raise ValueError("changed loader dependency")
    original = Path(units["bald_loader_host"]["source"])
    folder = directory / "src"
    for path in (original.parent, folder):
        if sorted(p.name for p in path.iterdir()) != ["lib.rs"]:
            raise ValueError("changed loader module set")
    check_edit(entries[LOADER]["transformations"], original.read_bytes(), (folder / "lib.rs").read_bytes())
    return read, (status, labels, units, relays, archive, CLIENT.read_bytes())


def linked(binary):
    execution.idle_client(binary, {"fcntl": "GLIBC_2.2.5"})
    return loader_calls.exercise(binary)


def compare(run):
    read, inputs = checked(run)
    status, labels, units, relays, archive, source = inputs
    with tempfile.TemporaryDirectory() as temp:
        rust, artifacts = native_release.exact_reference(Path(temp), PROGRAM, source, units)
        release_client.cargo_configuration(read, units, rust.parent, artifacts)
        reference = loader_calls.exercise(rust)
    deps = [labels[name] for name in (LOADER, "bald-response", "bald-error-core")]
    result = release_client.translated_dependencies(deps, source, PROGRAM, linked)
    if result != reference or checked(run)[1] != inputs:
        raise ValueError("changed loader replay cases or inputs")
    print(json.dumps(dict(capture=run.name, capture_status=status, library=labels[LOADER], dependencies=len(units) - 1,
                          checked_replays=relays, client_sha256=sha256(source).hexdigest(), queue_archive=archive,
                          execution="UNPROVED", results=result), sort_keys=True))


if __name__ == "__main__":
    compare(Path(sys.argv[1]).resolve(strict=True))
