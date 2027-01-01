"""Compare Bald's prestarted and exec LTO sessions on Linux."""
from hashlib import sha256
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile

from application import TARGET
import execution_graph as execution
import native_release
from processes import subreaper
import release_client
from verified import ROOT, command_sources, package

NAME = "bald-lto-process"
GRAPH = {
    **execution.GRAPH,
    "anyhow": [],
    "bald-alloc-pages": ["bald-memory-advice", "libc"],
    "bald-cache-domain": ["bald-par"],
    "bald-exiting": ["bald-par", "libc", "memmap2", "nix"],
    "bald-memory-advice": ["bald-par", "libc", "nix"],
    "bald-pool-topology": ["bald-cache-domain", "bald-execution", "bald-exiting", "bald-par", "nix"],
    "bald-process-lifetime": ["nix"],
    "memmap2": ["libc"],
    NAME: ["anyhow", "bald-alloc-pages", "bald-par", "bald-pool-topology", "bald-process-lifetime",
           "libc", "nix", "rustix"],
}
HELPERS = {**execution.HELPERS, "bald-alloc-pages": ["system"], "memmap2": ["errno"], NAME: ["command"]}
DIRECT = [NAME, "bald-pool-topology", "anyhow", "nix", "rustix"]
CLIENT = ROOT / "fixtures/reach/lto_worker.rs"
PROGRAM = "session_check"
MODES = ("exec", "fork", "exec-exit", "fork-exit", "exec-kill", "fork-kill", "exec-drop", "fork-drop",
         "fork-cancel", "fork-reuse")


def checked(run):
    result = execution.checked(run, GRAPH, HELPERS, root=NAME)
    status, read, entries, units, _, relays, labels, tools, archive = result
    folder = package(labels[NAME], "bald_lto_process")
    edit, = [e for e in entries[NAME]["transformations"] if e["rule"] == "process command builder"]
    label = tools["command"]
    command_sources(package(label, "rt_command"), edit)
    if (edit != json.loads((folder / "command-dependency.json").read_bytes()) or edit["library"] != label
            or read("command-probe.json") != dict(label=label, status=dict(stage="passed MIR"))):
        raise ValueError("inconsistent worker and command library")
    hook, = edit["native_hook_comparisons"]
    site, = [s for s in edit["sites"] if s.get("method") == "pre_exec"]
    expected = dict(function="::sched::sched_setaffinity", initializer="::unistd::Pid::from_raw",
                    record="::sched::CpuSet", unit="nix")
    if (site["path"] != "lib.rs" or site["capture"] != "mask" or site["operation"] != expected
            or hook["operation"] != expected or hook["target"] != TARGET or hook["text_bytes"] != 31
            or sorted(hook["relocations"].values()) != ["__errno_location", "sched_setaffinity"]):
        raise ValueError("changed worker affinity hook")
    calls = {(s["method"], s["arguments"]) for s in edit["sites"] if "arguments" in s and s["path"] == "lib.rs"}
    mapper, = [s for s in edit["sites"] if s.get("mapper") == "context"]
    if (not {("stdin", "Stdio"), ("from", "File"), ("spawn", "try_adapter"), ("from_raw", "i32")} <= calls
            or mapper["unit"] != "anyhow" or mapper["function"] != "::context::{impl#0}::context"):
        raise ValueError("changed descriptor, status or error handling")
    return read, (status, labels, units, relays, archive, CLIENT.read_bytes(), hook)


def exercise(binary, cpus, mode):
    cmd = ["taskset", "-c", ",".join(map(str, cpus)), binary, mode]
    env = dict(os.environ, BALD_INTERNAL_VERIFY_OUTPUT="marker")
    with subreaper(), subprocess.Popen(cmd, env=env, start_new_session=True, stdin=subprocess.DEVNULL,
                                      stdout=subprocess.PIPE, stderr=subprocess.PIPE) as child:
        try:
            out, err = child.communicate(timeout=8)
        except subprocess.TimeoutExpired:
            try:
                os.killpg(child.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            child.communicate(timeout=5)
            raise
    expected = b"cancelled\n" if mode == "fork-cancel" else f"session {len(cpus)}\n".encode()
    if child.returncode or err or out != expected:
        raise ValueError(f"{binary} {mode}, {cpus}: {child.returncode}, {out!r} {err!r}")
    return out.decode().strip()


def compare(run):
    read, inputs = checked(run)
    status, labels, units, relays, archive, source, hook = inputs
    allowed = tuple(sorted(os.sched_getaffinity(0)))
    masks = list(dict.fromkeys((allowed, allowed[:1], tuple(sorted({allowed[0], allowed[-1]})))))

    def observe(binary):
        def sweep():
            return [[exercise(binary, cpus, mode) for mode in MODES] for cpus in masks]
        first = sweep()
        if sweep() != first:
            raise ValueError("session results changed on repetition")
        return first

    with tempfile.TemporaryDirectory() as tmp:
        rust, artifacts = native_release.exact_reference(Path(tmp), PROGRAM, source, units)
        release_client.cargo_configuration(read, units, rust.parent, artifacts)
        expected = observe(rust)
    deps = [labels[key] for key in DIRECT]
    actual = release_client.translated_dependencies(deps, source, PROGRAM, observe)
    if actual != expected or checked(run)[1] != inputs:
        raise ValueError("different session behavior or changed release inputs")
    print(json.dumps(dict(capture=run.name, capture_status=status, library=labels[NAME], dependencies=len(units)-1,
                          checked_replays=relays, queue_archive=archive, client_sha256=sha256(source).hexdigest(),
                          execution="UNPROVED", modes=MODES, cpu_masks=masks, repetitions=2,
                          hook=hook, cases_per_program=2 * len(masks) * len(MODES)), sort_keys=True))


if __name__ == "__main__":
    compare(Path(sys.argv[1]).resolve(strict=True))
