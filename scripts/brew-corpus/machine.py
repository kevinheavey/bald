"""What captures and replays of the Homebrew link dataset have in common: Mach-O files, Apple's files and one link done again."""

import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE/"guest"))
import check as guest_check

CLT = "/Library/Developer/CommandLineTools"
SYSTEM = ("/Library/Developer/", "/Applications/Xcode", "/System/", "/usr/lib/")
# Options that name a file which the linker writes. A replay needs none of them, but for one that LTO needs.
WRITES = ("-map", "-dependency_info", "-object_path_lto", "-cache_path_lto", "-order_file_statistics", "-trace_file")
# Options whose value looks like a path but is only text for the output.
TEXT = ("-install_name", "-dylib_install_name", "-final_output", "-rpath", "-client_name", "-umbrella")
ARM64 = bytes.fromhex("cffaedfe0c000001")
FILETYPES = {1: "object", 2: "program", 6: "dylib", 8: "bundle", 9: "dylib"}


def output_of(command):
    done = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=True)
    return done.stdout.decode(errors="replace").strip()


def slices(data):
    """The files in a universal file, or the file itself."""
    if data[:4] != b"\xca\xfe\xba\xbe" or int.from_bytes(data[4:8], "big") > 20:
        return [data]
    rows = [data[8+20*i:28+20*i] for i in range(int.from_bytes(data[4:8], "big"))]
    return [data[at:at+int.from_bytes(row[12:16], "big")] for row in rows for at in [int.from_bytes(row[8:12], "big")]]


def members(data):
    """The contents of each member of a static library but its tables of symbols."""
    at = 8
    while at+60 <= len(data):
        name, size = data[at:at+16].rstrip(), int(data[at+48:at+58])
        skip = int(name[3:]) if name.startswith(b"#1/") else 0
        long = data[at+60:at+60+skip].rstrip(b"\0") if skip else name.rstrip(b"/")
        if not long.startswith(b"__.SYMDEF") and long:
            yield data[at+60+skip:at+60+size]
        at += 60+size+size % 2


def kind_of(data):
    """What an input of a link is, or None for what does not belong in the dataset. A program does only as a plugin's host: see `fit`."""
    if data[:8] == ARM64:
        return FILETYPES.get(int.from_bytes(data[12:16], "little"))
    if data[:4] in (b"BC\xc0\xde", b"\xde\xc0\x17\x0b"):
        return "bitcode"
    if data[:8] == b"!<arch>\n":
        # A member has padding after it, and the first bytes tell what it is.
        return "library" if all(kind_of(member) in ("object", "bitcode") for member in members(data)) else None
    return "text" if b"\0" not in data else None


def hosts(link):
    """The hashes of the programs that a link names as the ones to load its plugin."""
    arguments = link["arguments"]
    return {link["files"][path] for word, path in zip(arguments, arguments[1:]) if word == "-bundle_loader" and path in link["files"]}


def fit(link, kind):
    """Whether all inputs of a link belong in the dataset. `kind` gives what `kind_of` says of the file with some hash."""
    kinds = {sha: kind(sha) for sha in link["files"].values()}
    return all(kinds.values()) and {sha for sha, what in kinds.items() if what == "program"} <= hosts(link)


def digests(data):
    """The SHA-256 of a file and of the members of the static libraries in it."""
    found = {hashlib.sha256(data).hexdigest()}
    for part in slices(data):
        if part[:8] == b"!<arch>\n":
            # Another tool can pad a member differently, so it is compared without the zeros at its end.
            found |= {hashlib.sha256(member.rstrip(b"\0")).hexdigest() for member in members(part)}
    return found


def facts(path):
    """What a link made: headers, load commands, imports, exports, signature, and the size of each section."""
    found = guest_check.describe(str(path))
    lines, sizes, name = guest_check.run("otool", "-l", str(path))[1].splitlines(), {}, None
    for line in lines:
        words = line.split()
        if words[:1] == ["sectname"]:
            name = words[1] if len(words) > 1 else ""
        elif words[:1] == ["segname"] and name is not None:
            name = f"{words[1] if len(words) > 1 else ''},{name}"
        elif words[:1] == ["size"] and name is not None:
            sizes[name] = sizes.get(name, 0)+int(words[1], 16)
            name = None
    return {**found, "section_sizes": sizes}


def moved(link, root):
    """The arguments of a link whose files are under `root` and not at their own places, without its output."""
    cwd, files, out, i = link["cwd"], set(), ["-syslibroot", str(root)], 0
    for path in link["files"]:
        files.add(os.path.normpath(os.path.join(cwd, path)))
    arguments = link["arguments"]
    while i < len(arguments):
        word, value = arguments[i], arguments[i+1] if i+1 < len(arguments) else None
        if word == "-o" or word in WRITES:
            i += 2
            continue
        if word in TEXT and value is not None:
            out += [word, value]
            i += 2
            continue
        if word[:2] in ("-L", "-F") and word[2:3] == "/" and not f"{word[2:]}/".startswith(SYSTEM):
            word = f"{word[:2]}{root}{word[2:]}"
        elif word.startswith("/") and os.path.normpath(word) in files:
            word = f"{root}{word}"
        out.append(word)
        i += 1
    return out


def place(link, root, blob):
    """Put the inputs of a link where `moved` expects them. `blob` gives the file with some contents."""
    for path, sha in link["files"].items():
        target = Path(f"{root}{os.path.normpath(os.path.join(link['cwd'], path))}")
        target.parent.mkdir(parents=True, exist_ok=True)
        target.unlink(missing_ok=True)
        shutil.copyfile(blob(sha), target)
    # The linker looks for relative paths from here, also through directories that hold no input.
    for path in [".", *link["files"]]:
        Path(f"{root}{os.path.normpath(link['cwd'])}/{'' if path.startswith('/') else os.path.dirname(path)}").mkdir(parents=True, exist_ok=True)


def link_again(link, linker, work, blob):
    """Link the inputs of a record with a linker. Returns the exit code, its messages and the output's path."""
    root, output = work/"root", work/"output"
    if work.exists():
        shutil.rmtree(work)
    root.mkdir(parents=True)
    place(link, root, blob)
    lto = ["-object_path_lto", str(work/"lto.o")] if "-object_path_lto" in link["arguments"] else []
    env = {"PATH": "/usr/bin:/bin", "BALD_CACHE": "0", **link.get("env", {})}
    env.pop("LD_TRACE_FILE", None)
    try:
        done = subprocess.run([linker, *moved(link, root), *lto, "-o", output], cwd=f"{root}{os.path.normpath(link['cwd'])}", env=env,
                              stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=900)
    except subprocess.TimeoutExpired:
        return "timeout", "", output
    return done.returncode, done.stdout[-4000:].decode(errors="replace"), output


def differences(one, other):
    """The facts that differ between two outputs. JSON has no tuples, so a record is compared in the form that JSON gives it."""
    one, other = json.loads(json.dumps(one)), json.loads(json.dumps(other))
    return {key: [one.get(key), other.get(key)] for key in sorted(one.keys() | other.keys()) if one.get(key) != other.get(key)}
