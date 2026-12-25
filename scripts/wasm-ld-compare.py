#!/usr/bin/env python3
"""Stand in for wasm-ld in a real toolchain: link with Bald and the toolchain's own linker, and compare.

Put a link to this file named `wasm-ld` where the toolchain looks for its
linker (see clanker-docs/wasm-toolchains.md), and set:

  BALD_COMPARE_BALD       the bald-wasm to test (its output is the one kept)
  BALD_COMPARE_REFERENCE  the toolchain's own wasm-ld
  BALD_COMPARE_LOG        a JSON-lines file; each link adds one record
  BALD_COMPARE_VALIDATE   optional: a wasm-tools to validate both modules with
  BALD_COMPARE_KEEP       optional: keep the reference's output as OUTPUT plus this suffix
  BALD_COMPARE_HOOK       optional: a command to run with both modules (Bald's
                          first); its exit code and output are recorded

The record holds the arguments, the exit codes, the differences and the
sizes. `wasm-ld-compare.py --compare A B` prints the differences of two modules.
"""

import fcntl
import json
import os
import shutil
import subprocess
import sys
import tempfile

KINDS = ("func", "table", "memory", "global", "tag")


class Reader:
    def __init__(self, data):
        self.data, self.at = data, 0

    def byte(self):
        self.at += 1
        return self.data[self.at - 1]

    def leb(self):
        value = shift = 0
        while True:
            byte = self.byte()
            value |= (byte & 0x7F) << shift
            shift += 7
            if byte < 0x80:
                return value

    def take(self, size):
        self.at += size
        return self.data[self.at - size : self.at]

    def name(self):
        return self.take(self.leb()).decode(errors="replace")

    def limits(self):
        flags = self.byte()
        low = self.leb()
        high = self.leb() if flags & 1 else None
        page = self.leb() if flags & 8 else None
        return [flags, low, high, page]

    def value_type(self):
        kind = self.byte()
        # (ref null? heaptype): the heap type follows as a signed LEB.
        return [kind, self.leb()] if kind in (0x63, 0x64) else kind

    def table(self):
        kind = self.value_type()
        if kind == 0x40:  # A table with an initializer.
            self.byte()
            kind = self.value_type()
        return [kind, self.limits()]


def describe(path):
    """Return what a host or a tool can observe of a core module, or None for another file."""
    with open(path, "rb") as file:
        data = file.read()
    if data[:8] != b"\0asm\1\0\0\0":
        return None
    out = {"imports": [], "exports": [], "memory": [], "table": [], "custom": {}, "start": False, "size": len(data)}
    reader = Reader(data)
    reader.at = 8
    while reader.at < len(data):
        kind, size = reader.byte(), reader.leb()
        section = Reader(reader.take(size))
        if kind == 0:
            name = section.name()
            out["custom"][name] = out["custom"].get(name, 0) + size
            if name in ("producers", "target_features", "dylink.0"):
                out[name] = section.data.hex()
        elif kind == 2:
            for _ in range(section.leb()):
                module, field, what = section.name(), section.name(), section.byte()
                if what == 0:
                    section.leb()
                    detail = None
                elif what == 1:
                    detail = section.table()
                elif what == 2:
                    detail = section.limits()
                elif what == 3:
                    detail = [section.value_type(), section.byte()]
                else:
                    detail = [section.byte(), section.leb()][:1]
                out["imports"].append([module, field, KINDS[what], detail])
        elif kind == 4:
            out["table"] = [section.table() for _ in range(section.leb())]
        elif kind == 5:
            out["memory"] = [section.limits() for _ in range(section.leb())]
        elif kind == 6:
            # The first global is __stack_pointer in ordinary executables.
            if section.leb():
                section.value_type()
                section.byte()
                if section.byte() in (0x41, 0x42):
                    out["first global"] = section.leb()
        elif kind == 7:
            for _ in range(section.leb()):
                name, what = section.name(), section.byte()
                section.leb()
                out["exports"].append([name, KINDS[what]])
        elif kind == 8:
            out["start"] = True
    return out


def compare(bald, reference):
    """List the differences of two described modules, Bald's first."""
    found = []
    for key in ("imports", "exports"):
        ours, theirs = ([json.dumps(item) for item in module[key]] for module in (bald, reference))
        only, missing = sorted(set(ours) - set(theirs)), sorted(set(theirs) - set(ours))
        if only or missing:
            found.append({key: {"bald only": only[:40], "reference only": missing[:40]}})
        elif ours != theirs:
            found.append({key: "order"})
    for key in ("memory", "table", "start", "first global", "producers", "target_features", "dylink.0"):
        if bald.get(key) != reference.get(key):
            found.append({key: [bald.get(key), reference.get(key)]})
    ours, theirs = (set(module["custom"]) for module in (bald, reference))
    if ours != theirs:
        found.append({"custom": {"bald only": sorted(ours - theirs), "reference only": sorted(theirs - ours)}})
    return found


def output_of(arguments):
    """Return the index of the output path, and the text before it in that argument."""
    for index in range(len(arguments) - 1, -1, -1):
        argument = arguments[index]
        if argument in ("-o", "--output") and index + 1 < len(arguments):
            return index + 1, ""
        if argument.startswith("--output="):
            return index, "--output="
        if argument.startswith("-o") and len(argument) > 2:
            return index, "-o"
    return None, ""


def expand(arguments):
    """Replace a response file by its arguments, to find the output in it."""
    import shlex

    expanded = []
    for argument in arguments:
        if argument.startswith("@") and os.path.isfile(argument[1:]):
            with open(argument[1:]) as file:
                expanded += expand(shlex.split(file.read()))
        else:
            expanded.append(argument)
    return expanded


def valid(module):
    tool = os.environ.get("BALD_COMPARE_VALIDATE")
    if not tool:
        return None
    result = subprocess.run([tool, "validate", "--features=all", module], capture_output=True, text=True)
    return True if result.returncode == 0 else result.stderr[-600:]


def main():
    if sys.argv[1:2] == ["--compare"]:
        differences = compare(describe(sys.argv[2]), describe(sys.argv[3]))
        print(json.dumps(differences, indent=1))
        return 1 if differences else 0
    bald, reference = os.environ["BALD_COMPARE_BALD"], os.environ["BALD_COMPARE_REFERENCE"]
    arguments = sys.argv[1:]
    linked = expand(arguments)
    index, prefix = output_of(linked)
    ours = subprocess.run([bald, *arguments], capture_output=True)
    sys.stdout.buffer.write(ours.stdout)
    sys.stderr.buffer.write(ours.stderr)
    if index is None or "--version" in linked:
        return ours.returncode
    record = {"cwd": os.getcwd(), "arguments": arguments, "bald": ours.returncode}
    output = linked[index][len(prefix) :]
    with tempfile.TemporaryDirectory() as scratch:
        other = os.path.join(scratch, "reference.wasm")
        linked[index] = prefix + other
        # rustc writes `-flavor wasm` first, which only LLD's generic driver takes.
        theirs = linked[2 * (linked[:1] == ["-flavor"]) :]
        theirs = [argument for argument in theirs if argument not in ("--stats", "--incremental", "--no-incremental")]
        theirs = subprocess.run([reference, *theirs], capture_output=True)
        record["reference"] = theirs.returncode
        for key, stderr in (("bald stderr", ours.stderr), ("reference stderr", theirs.stderr)):
            if stderr:
                record[key] = stderr.decode(errors="replace")[-2000:]
        if ours.returncode == 0 == theirs.returncode:
            modules = describe(output), describe(other)
            if None not in modules:
                record["sizes"] = [module["size"] for module in modules]
                record["differences"] = compare(*modules)
                record["valid"] = [valid(output), valid(other)]
                hook = os.environ.get("BALD_COMPARE_HOOK")
                if hook:
                    result = subprocess.run([hook, output, other], capture_output=True, text=True, errors="replace")
                    record["hook"] = [result.returncode, (result.stdout + result.stderr)[-3000:]]
        keep = os.environ.get("BALD_COMPARE_KEEP")
        if keep and theirs.returncode == 0:
            shutil.copy(other, output + keep)
    log = os.environ.get("BALD_COMPARE_LOG")
    if log:
        with open(log, "a") as file:
            fcntl.flock(file, fcntl.LOCK_EX)
            file.write(json.dumps(record) + "\n")
    return ours.returncode


if __name__ == "__main__":
    sys.exit(main())
