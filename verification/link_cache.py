"""Check the production fast-relink admission chain with standalone Kani.

Take complete, unmodified Rust items on every invocation. The temporary crate
replaces external services (I/O, hashing, etc.) with explicit proof models.
"""

import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
CRATES = HERE.parent / "crates"


def item(source, head):
    path = CRATES / f"bald-{source}.rs"
    text = path.read_text()
    indent = " " * (len(head) - len(head.lstrip()))
    pattern = rf"^{re.escape(head)}\b[^\n]*\n.*?^{indent}\}}$"
    matches = re.findall(pattern, text, flags=re.DOTALL | re.MULTILINE)
    if len(matches) != 1:
        raise ValueError(f"expected one {head} in {path}")
    return matches[0]


def generate(out):
    def emit(filename, source, *heads):
        bodies = [item(source, head) for head in heads]
        (out / f"{filename}.rs").write_text("\n".join(bodies) + "\n")

    emit("admission", "fast-relink-cache/src/lib", "fn foreign_relink_within", "fn prove",
         "fn prove_inputs", "fn output_is_current", "fn output_times_moved")
    emit("record", "input-cache-format/src/recorded", "pub enum RecordedCommand", "impl RecordedCommand")
    emit("loaded", "input-cache-format/src/lib", "    pub fn recorded_command")
    emit("identity", "input-cache-format/src/lib", "    pub fn digest", "    pub fn identity")
    emit("args", "input-cache-state/src/lib", "pub fn args_identity")
    emit("arg_fields", "cache-metadata-types/src/lib", "pub struct ArgumentIdentity", "impl ArgumentIdentity")
    emit("digest", "input-cache-io/src/output_digest", "pub fn matches", "pub fn matches_cached")
    emit("current", "input-cache-io/src/lib", "pub fn is_loaded_output")
    emit("miss", "fast-relink-plan/src/lib", "pub enum FastRelinkMiss")
    emit("sweep", "fast-relink-cache/src/stat_sweep", "pub(crate) fn sweep", "fn file_verdict", "fn directory_verdict")
    emit("candidate", "fast-relink-inspect/src/lib", "fn inspect_candidate")
    emit("command", "fast-relink-cache/src/manifest", "pub(super) enum CommandMatch", "impl CommandMatch")
    emit("rename", "fast-relink-cache/src/manifest", "fn decode_rename")
    emit("stable", "input-name/src/lib", "pub fn stable_input_name")
    emit("unit", "rustc-unit-name/src/lib", "pub fn unit_name", "fn session_head")
    emit("open", "input-cache-io/src/lib", "pub fn open_loaded_cache")
    emit("env", "input-cache-notes/src/environment", "pub fn valid_notes")
    emit("retry", "fast-relink-cache/src/retry", "pub struct ReplaceRetry", "impl<'a> ReplaceRetry")
    emit("fold", "input-fingerprint/src/lib", "fn fold_hash")
    for path in HERE.glob("link_cache*.rs"):
        (out / path.name).write_text(path.read_text())
    # An impl block cannot include! associated items.
    root = out / "link_cache.rs"
    text = root.read_text()
    for name in ("loaded", "identity"):
        text = text.replace(f"// {name} methods", (out / f"{name}.rs").read_text())
    for name in ("miss", "record", "arg_fields"):
        p = out / f"{name}.rs"
        p.write_text("#[derive(Clone, Copy, Debug, Eq, PartialEq)]\n" + p.read_text())
    root.write_text(text)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--harness", help="Check just the matching harness")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        out = Path(directory)
        generate(out)
        if not args.harness:
            subprocess.run(["rustc", "--edition=2024", "-O", "link_cache_graph.rs"], cwd=out, check=True)
            subprocess.run([out / "link_cache_graph"], check=True)
        command = ["kani", "link_cache.rs", "--output-format", "terse"]
        if args.harness:
            command.extend(["--harness", args.harness])
        else:
            command.extend(["--jobs", "4"])
        # Kani can report success for a partial CBMC run after resource
        # exhaustion. Require every selected proof to have completed.
        result = subprocess.run(command, cwd=out, env=dict(os.environ, RUSTFLAGS="--edition=2024"),
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        count = result.stdout.count("VERIFICATION:- SUCCESSFUL")
        summary = f"Complete - {count} successfully verified harnesses, 0 failures, {count} total."
        if (not count or (not args.harness and count != 6) or summary not in result.stdout
                or "out of memory" in result.stdout.lower()):
            raise RuntimeError("incomplete cache verification")


if __name__ == "__main__":
    main()
