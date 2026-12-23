#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Link real WebAssembly projects with LLD, Bald and the Lean linker, and check the files.

    LEAN_PATH=CHECKERS difftest-wasm-projects.py WORK [--only EXPRESSION] [--variant NAME]

Fetches pinned compilers and sources into WORK, builds each project once with
LLD and records every link. Then it links each record again, with each
linker, in every variant of `VARIANTS`. For each output it

- decides whether the module is valid (`WasmLinkValidMain`) and asks Node too,
- checks that it preserves its inputs (`WasmLinkMeaningReplay`),
- compares Bald's sections with LLD's, if Bald left no room for relinks,
- runs it, for projects with a `runs` entry, and compares what it prints.

LEAN_PATH names the directory with the compiled checkers. If `WasmLinkMain` is
there too, it links the projects whose features it has. See
clanker-docs/wasm-projects.md. The logs and files stay in WORK.
"""

import argparse
import bisect
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import time
import urllib.request

from reference_lld import reference_lld_dir

ROOT = Path(__file__).resolve().parent.parent
CORPUS = ROOT / "verification/wasm_link_programs"
FIXTURES = ROOT / "scripts/fixtures/wasm-projects"
NODE = os.environ.get("NODE", "node")
GITHUB = "https://codeload.github.com/{}/tar.gz/refs/tags/{}"

# Name, address and SHA-256.
SOURCES = {name: (url, sha) for name, url, sha in [
    ("wasi-sdk", "https://github.com/WebAssembly/wasi-sdk/releases/download/wasi-sdk-33/wasi-sdk-33.0-x86_64-linux.tar.gz",
     "0ba8b5bfaeb2adf3f29bab5841d76cf5318ab8e1642ea195f88baba1abd47bce"),
    ("emscripten", "https://storage.googleapis.com/webassembly/emscripten-releases-builds/linux/"
     "0c579737e35d4ae5609d3984dbda51ac113f7dff/wasm-binaries.tar.xz",
     "7f9040402eddaa48a673ba1d4268a83b3271222fe6534d7d579f8607e715ebd0"),
    ("lua", "https://www.lua.org/ftp/lua-5.4.7.tar.gz", "9fbf5e28ef86c69858f6d3d34eccc32e911c1a28b4120ff3e84aaa70cfbf1e30"),
    ("sqlite", "https://sqlite.org/2024/sqlite-amalgamation-3470200.zip",
     "aa73d8748095808471deaa8e6f34aa700e37f2f787f4425744f53fdd15a89c40"),
    ("zlib", GITHUB.format("madler/zlib", "v1.3.1"), "17e88863f3600672ab49182f217281b6fc4d3c762bde361935e436a95214d05c"),
    ("zstd", GITHUB.format("facebook/zstd", "v1.5.6"), "30f35f71c1203369dc979ecde0400ffea93c27391bfd2ac5a9715d2173d92ff7"),
    ("lz4", GITHUB.format("lz4/lz4", "v1.10.0"), "537512904744b35e232912055ccf8ec66d768639ff3abe5788d90d792ec5f48b"),
    ("brotli", GITHUB.format("google/brotli", "v1.1.0"), "e720a6ca29428b803f4ad165371771f5398faba397edf6778837a18599ea13ff"),
    ("quickjs", GITHUB.format("quickjs-ng/quickjs", "v0.10.1"),
     "4e917eea3bb6051a0551fdd3aac45199ff705fa08920c15b824a08c5fbb032e4"),
    ("mbedtls", GITHUB.format("Mbed-TLS/mbedtls", "v3.5.2"),
     "35890edf1a2c7a7e29eac3118d43302c3e1173e0df0ebaf5db56126dabe5bb05"),
    ("wabt", GITHUB.format("WebAssembly/wabt", "1.0.36"), "e07ceeecfc682c12157ff2738b8a4633d7d19da18c1ecf16daae700397ecce2c"),
    # A submodule of wabt.
    ("picosha2", GITHUB.format("okdshin/PicoSHA2", "v1.0.1"), "9983136544234e573fe07cc1a22fdf978ad7979043e7be2e9082f6d4991ff8a8"),
    ("json", GITHUB.format("nlohmann/json", "v3.11.3"), "0d8ef5af7f9794e3263480193c491549b2ba6cc74bb018906202ada498a79406"),
    ("fmt", GITHUB.format("fmtlib/fmt", "11.1.4"), "ac366b7b4c2e9f0dde63a59b3feb5ee59b67974b14ee5dc9ea8ad78aa2c1ee1e"),
    ("re2", GITHUB.format("google/re2", "2022-12-01"), "665b65b6668156db2b46dddd33405cd422bd611352c5052ab3dae6a5fbac5506"),
    ("pugixml", GITHUB.format("zeux/pugixml", "v1.14"), "610f98375424b5614754a6f34a491adbddaaec074e9044577d965160ec103d2e"),
    ("simdjson", GITHUB.format("simdjson/simdjson", "v3.12.2"),
     "8ac7c97073d5079f54ad66d04381ec75e1169c2e20bfe9b6500bc81304da3faf"),
    ("ripgrep", GITHUB.format("BurntSushi/ripgrep", "14.1.1"),
     "4dad02a2f9c8c3c8d89434e47337aa654cb0e2aa50e806589132f186bf5c2b66"),
    ("wasm-tools", GITHUB.format("bytecodealliance/wasm-tools", "v1.224.0"),
     "04d15543c698e0144abff6816b1e6ebdbdd970bf8620af0f2fc1f0d29854389f"),
    ("boa", GITHUB.format("boa-dev/boa", "v0.20"), "10cc1e8c8f62b6fb0b22ec2ddc7031715f99bd8bed6168b14c93a89cb8dab597"),
    ("RustPython", GITHUB.format("RustPython/RustPython", "0.4.0"),
     "17aae8666e09bd8489fa3c0df300bb96922b4f2e11d78bcbd63cbf606a95d5d8"),
]}

# Arguments added to each recorded link. Bald's own relink room is in `default`
# only, so that the others can be compared with LLD's bytes.
VARIANTS = {
    "default": ([], []),
    "plain": ([], ["--no-incremental"]),
    "small": (["--strip-all", "--compress-relocations", "-O2"], ["--no-incremental"]),
    "all": (["--no-gc-sections", "--export-dynamic"], ["--no-incremental"]),
    "loose": (["--no-merge-data-segments", "--no-stack-first", "--build-id=none"], ["--no-incremental"]),
}


@dataclass
class Project:
    """`steps` are shell commands. They can use $SRC, $SDK, $JOBS, $BALD, which
    is Bald's `wasm-ld`, and $LINKER, the directory with the recording `wasm-ld`."""
    name: str
    sdk: str
    needs: tuple
    steps: str
    # The output's name, arguments, standard input and a pattern that must match.
    runs: tuple = ()
    # What emcc needs to know to finish a module that it did not link.
    finish: str = ""
    # What the meaning checker rightly finds wrong in LLD's module.
    wrong: str = ""
    # The variants in which Bald rightly writes other bytes than LLD.
    differs: tuple = ()
    # Files from the build that a run reads.
    beside: tuple = ()


def projects():
    from wasm_projects import PROJECTS
    return [Project(**p) for p in PROJECTS]


def fetch(work, name):
    """Unpack a source into WORK/src, once."""
    where = work / "src" / name
    if where.is_dir():
        return
    url, sha = SOURCES[name]
    archive = work / "downloads" / f"{name}-{Path(url).name}"
    archive.parent.mkdir(parents=True, exist_ok=True)
    if not archive.exists():
        partial = archive.with_suffix(".partial")
        with urllib.request.urlopen(url) as r, open(partial, "wb") as f:
            shutil.copyfileobj(r, f)
        partial.rename(archive)
    with open(archive, "rb") as f:
        found = hashlib.file_digest(f, "sha256").hexdigest()
    if found != sha:
        sys.exit(f"{archive} has SHA-256 {found}, not {sha}")
    partial = work / "src" / f"{name}.partial"
    shutil.rmtree(partial, ignore_errors=True)
    partial.mkdir(parents=True)
    if url.endswith(".zip"):
        shutil.unpack_archive(archive, partial, "zip")
    else:
        subprocess.run(["tar", "-xf", archive, "-C", partial], check=True)
    # Every archive here has one directory at the top.
    top, = partial.iterdir()
    top.rename(where)
    partial.rmdir()


def recorder(work, project):
    """A directory with a `wasm-ld` that records each link beside itself."""
    where = work / "links" / project.name
    where.mkdir(parents=True)
    linker = reference_lld_dir() / "wasm-ld"
    command = shlex.join([sys.executable, str(CORPUS / "record.py"), str(where), str(linker)])
    script = where / "wasm-ld"
    script.write_text(f'#!/bin/sh\nexec {command} "$@"\n')
    script.chmod(0o755)
    return where


def toolchain(work, project, linker):
    env = {**os.environ, "SRC": str(work / "src"), "JOBS": str(os.cpu_count()), "FIXTURES": str(FIXTURES),
           "LINKER": str(linker), "BALD": str(work / "bald/wasm-ld"), "NODE": NODE}
    if project.sdk == "emscripten":
        # emcc takes every LLVM tool from one directory. It rebuilds its
        # libraries if that changes, so all projects share it.
        sdk = work / "src/emscripten"
        tools = work / "emscripten-tools"
        tools.mkdir(exist_ok=True)
        for tool in (sdk / "bin").iterdir():
            if tool.name != "wasm-ld" and not (tools / tool.name).exists():
                (tools / tool.name).symlink_to(tool)
        (tools / "wasm-ld").write_text('#!/bin/sh\nexec "$LINKER/wasm-ld" "$@"\n')
        (tools / "wasm-ld").chmod(0o755)
        config = work / "emscripten.py"
        config.write_text(f"LLVM_ROOT = {str(tools)!r}\nBINARYEN_ROOT = {str(sdk)!r}\n"
                          f"NODE_JS = {shutil.which(NODE)!r}\n")
        env.update(EM_CONFIG=str(config), SDK=str(sdk / "emscripten"),
                   PATH=f"{sdk / 'emscripten'}:{env['PATH']}")
    else:
        env["SDK"] = str(work / "src/wasi-sdk")
    if project.sdk == "rust":
        flags = [f"-Clinker={linker}/wasm-ld", "-Clinker-flavor=wasm-ld"]
        env.update(CARGO_TARGET_DIR=str(work / "build" / project.name / "target"),
                   CARGO_ENCODED_RUSTFLAGS="\x1f".join(flags),
                   RUSTUP_TOOLCHAIN=re.search(r'channel = "(.*)"', (ROOT / "rust-toolchain.toml").read_text())[1])
    return env


def build(work, project):
    """Build a project and record its links, unless that is done."""
    done = work / "links" / project.name / "done"
    if done.exists():
        return
    for name in (*project.needs, *{"wasi": ["wasi-sdk"], "emscripten": ["emscripten"], "rust": []}[project.sdk]):
        fetch(work, name)
    shutil.rmtree(done.parent, ignore_errors=True)
    where = work / "build" / project.name
    # A build tool would not link again what is already there.
    shutil.rmtree(where, ignore_errors=True)
    where.mkdir(parents=True)
    env = toolchain(work, project, recorder(work, project))
    log = work / "links" / project.name / "build.log"
    began = time.time()
    with open(log, "w") as f:
        code = subprocess.run(["bash", "-euxo", "pipefail", "-c", project.steps], cwd=where, env=env,
                              stdout=f, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL).returncode
    if code or not (done.parent / "link-0").exists():
        raise RuntimeError(f"build failed, see {log}")
    done.write_text(f"{time.time() - began:.0f}\n")


def run(args, where, timeout=900, **kwargs):
    began = time.time()
    try:
        r = subprocess.run([str(a) for a in args], cwd=where, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           timeout=timeout, **kwargs)
        return r.returncode, r.stdout, time.time() - began
    except subprocess.TimeoutExpired:
        return "timeout", b"", time.time() - began


def leb(data, p):
    value = shift = 0
    while True:
        value |= (data[p] & 127) << shift
        shift += 7
        p += 1
        if data[p - 1] < 128:
            return value, p


def sections(data):
    """The contents of each section, by number or custom name."""
    p, out = 8, []
    while p < len(data):
        number, (size, q) = data[p], leb(data, p + 1)
        content = data[q:q + size]
        if number == 0:
            n, start = leb(content, 0)
            number, content = content[start:start + n].decode(), content[start + n:]
        out.append((number, content))
        p = q + size
    return out


DEAD = (0xFFFFFFFF, 0xFFFFFFFE)


def functions(parts):
    """Where each function body is in the code section, with its name."""
    names, imported = {}, 0
    for number, content in parts:
        if number == "name":
            p = 0
            while p < len(content):
                kind, (size, q) = content[p], leb(content, p + 1)
                p = q + size
                if kind == 1:
                    n, q = leb(content, q)
                    for _ in range(n):
                        index, q = leb(content, q)
                        size, q = leb(content, q)
                        names[index] = content[q:q + size]
                        q += size
    content = dict((n, c) for n, c in parts if isinstance(n, int))
    if 2 in content:
        n, p = leb(content[2], 0)
        for _ in range(n):
            for _ in range(2):
                size, p = leb(content[2], p)
                p += size
            kind = content[2][p]
            p += 1
            if kind == 0:
                imported += 1
                _, p = leb(content[2], p)
            elif kind == 3:
                p += 2
            elif kind == 4:
                _, p = leb(content[2], p + 1)
            else:
                p += kind == 1
                flags = content[2][p]
                _, p = leb(content[2], p + 1)
                if flags & 1:
                    _, p = leb(content[2], p)
    n, p = leb(content[10], 0)
    found = []
    for i in range(n):
        size, p = leb(content[10], p)
        found.append((p, p + size, names.get(imported + i)))
        p += size
    return found


def compare(lld, bald):
    """How Bald's sections differ from LLD's.

    LLD points the debug information of a weak function that lost to another
    definition at the winner's code. Bald points it at its own code, or marks
    it dead if that is gone, which is right. So a debug address may differ if
    Bald's is dead or both are in functions of the same name."""
    a, b = sections(lld), sections(bald)
    if [n for n, _ in a] != [n for n, _ in b]:
        return [f"sections {[n for n, _ in a]} and {[n for n, _ in b]}"]
    # Without garbage collection LLD may keep several copies of a function in
    # a COMDAT group. Everything after them is then somewhere else.
    kept, fewer = (Counter(name for *_, name in functions(p)) for p in (a, b))
    if kept > fewer and set(kept) == set(fewer):
        return []
    found, bodies = [], None

    def excused(x, y, i):
        nonlocal bodies
        bodies = bodies or functions(b)

        def name(address):
            i = bisect.bisect_right(bodies, address, key=lambda f: f[0]) - 1
            return bodies[i][2] if i >= 0 and address <= bodies[i][1] else None
        for j in range(max(0, i - 3), i + 1):
            was, now = (int.from_bytes(s[j:j + 4], "little") for s in (x, y))
            if now in DEAD or name(now) and name(now) == name(was):
                return True
        return False
    for (name, x), (_, y) in zip(a, b):
        if x == y:
            continue
        if len(x) != len(y):
            found.append(f"{name}: {len(x)} and {len(y)} bytes")
            continue
        places = [i for i in range(len(x)) if x[i] != y[i]]
        if str(name).startswith(".debug"):
            places = [i for i in places if not excused(x, y, i)]
        if places:
            i = places[0]
            found.append(f"{name}: {len(places)} bytes, first at {i:#x}: {x[max(0, i - 4):i + 8].hex()} "
                         f"and {y[max(0, i - 4):i + 8].hex()}")
    return found


COMPILE = """
const fs = require('fs');
const m = new WebAssembly.Module(fs.readFileSync(process.argv[1]));
const names = l => l.map(i => [i.kind, i.module, i.name].join(' ')).sort().join('\\n');
console.log(names(WebAssembly.Module.imports(m)) + '\\n--\\n' + names(WebAssembly.Module.exports(m)));
"""


@dataclass
class Tools:
    lld: Path
    bald: Path
    valid: Path
    meaning: Path
    # The Lean linker, if $LEAN_PATH has it.
    lean: Path | None


def judge(work, project, link, variant, tools):
    """Check one recorded link in one variant. Return a list of findings and
    the seconds that each checker took."""
    command = json.loads((link / "command.json").read_text())
    i = command.index("-o")
    name, args = command[i + 1], command[:i] + command[i + 2:]
    if args[:2] == ["-flavor", "wasm"]:
        args = args[2:]
    both, only = VARIANTS[variant]
    findings, times, outputs, prints = [], {}, {}, {}
    linkers = {"lld": tools.lld, "bald": tools.bald}
    if tools.lean:
        linkers["lean"] = tools.lean
    for linker, path in linkers.items():
        where = link / variant / linker
        where.mkdir(parents=True, exist_ok=True)
        output = where / name
        output.unlink(missing_ok=True)
        full = [*args, *both, *(only if linker == "bald" else [])]
        env = {**os.environ, "BALD_CACHE": str(where / "cache")}
        code, text, times[f"link {linker}"] = run([path, *full, "-o", output], link, env=env)
        (where / "link.txt").write_bytes(text)
        outputs[linker] = output if code == 0 else None
        if code:
            prints[linker] = text.decode(errors="replace")[:600]
            continue
        code, text, times[f"valid {linker}"] = run([tools.valid, output], link)
        if text.strip() != b"valid":
            findings.append(f"{linker} validity: {code} {text.decode(errors='replace')[:400]}")
        code, text, _ = run([NODE, "-e", COMPILE, output], link)
        prints[linker] = [text.decode(errors="replace")]
        if code:
            findings.append(f"{linker} in Node: {text.decode(errors='replace')[-300:]}")
        # Its own options, as Bald's do not change what a link means.
        code, text, times[f"meaning {linker}"] = run([tools.meaning, output, *args, *both], link)
        text = text.decode(errors="replace").strip()
        refused = "relocatable files" if "-r" in args else project.wrong if linker == "lld" else ""
        # LLD then adds the offset of a merged string twice.
        twice = linker == "lld" and "-shared" in args and "--no-merge-data-segments" in both
        if refused:
            if not code or not re.search(refused, text):
                findings.append(f"{linker} meaning: expected {refused!r}: {code} {text[:300]}")
        elif code and not (twice and "contents differ" in text):
            findings.append(f"{linker} meaning: {code} {text[:300]}")
        for program, arguments, stdin, expected in project.runs:
            # em++ needs `target_features`, which --strip-all removes.
            if program != name or project.sdk == "emscripten" and "--strip-all" in both:
                continue
            for other in project.beside:
                shutil.copyfile(work / "build" / project.name / other, where / other)
            if project.sdk == "emscripten":
                code, text, _ = run(["em++", "--post-link", output, "-o", "final.js", *project.finish.split()], where,
                                    env=toolchain(work, project, link.parent))
                if code:
                    findings.append(f"em++ cannot finish {linker}'s output: {text.decode(errors='replace')[-300:]}")
                    continue
                program = [NODE, "--no-warnings", "final.js"]
            else:
                wasm = output if output.suffix == ".wasm" else shutil.copyfile(output, output.with_suffix(".wasm"))
                program = [NODE, "--no-warnings", CORPUS / "run.mjs", "/dev/null", "wasi", wasm]
            code, text, _ = run([*program, *arguments], where, input=stdin.encode())
            prints[linker].append((code, text))
            if not re.search(expected, text.decode(errors="replace")):
                findings.append(f"{linker} ran without printing {expected!r}: {code} {text.decode(errors='replace')[-200:]!r}")
    if len({output is None for output in outputs.values()}) > 1:
        findings.append(f"only one linked: {[p for l, p in prints.items() if outputs[l] is None]}")
    elif outputs["lld"] is not None:
        for linker in list(linkers)[1:]:
            ours, theirs = (prints[which][0].splitlines() for which in (linker, "lld"))
            if "--no-gc-sections" in both and "-Bdynamic" in args:
                # LLD then imports all functions of a shared module, used or not, and
                # the address of data that only debug information mentions.
                theirs = [line for line in theirs if not line.startswith(("function env ", "global GOT.mem ")) or line in ours]
            if linker == "lean":
                # LLD also imports functions that nothing calls: those whose address alone is used, which it
                # takes from the GOT, and some that the module defines and exports.
                uncalled = {line.split()[-1] for line in ours if line.startswith(("global GOT.func ", "function "))}
                theirs = [line for line in theirs
                          if not (line.startswith("function env ") and line.split()[-1] in uncalled) or line in ours]
            if "-r" in args:
                # Object files from Clang import their memory. LLD and Bald define one, and Lean does not.
                ours, theirs = ([line for line in lines if line != "memory env __linear_memory"] for lines in (ours, theirs))
            if ours != theirs:
                findings.append(f"{linker}'s imports or exports differ from LLD's")
            if prints["lld"][1:] != prints[linker][1:]:
                findings.append(f"{linker}'s program prints other things than LLD's")
        if variant not in project.differs and "--no-incremental" in only:
            findings += [f"bytes: {d}" for d in compare(outputs["lld"].read_bytes(), outputs["bald"].read_bytes())]
    return findings, times


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("work", type=Path)
    parser.add_argument("--only", default="", help="projects whose name matches this expression")
    parser.add_argument("--variant", action="append", choices=VARIANTS)
    parser.add_argument("--bald", type=Path, default=ROOT / "target/release/bald-wasm")
    parser.add_argument("--build-only", action="store_true")
    parser.add_argument("--jobs", type=int, default=os.cpu_count())
    args = parser.parse_args()
    work = args.work.resolve()
    lean = Path(os.environ["LEAN_PATH"])
    personality = work / "bald/wasm-ld"
    personality.parent.mkdir(parents=True, exist_ok=True)
    if not personality.is_symlink() or personality.resolve() != args.bald.resolve():
        personality.unlink(missing_ok=True)
        personality.symlink_to(args.bald.resolve())
    tools = Tools(reference_lld_dir() / "wasm-ld", personality, lean / "WasmLinkValidMain", lean / "WasmLinkMeaningReplay",
                  lean / "WasmLinkMain" if (lean / "WasmLinkMain").exists() else None)
    chosen = [p for p in projects() if re.search(args.only, p.name)]
    failed = 0
    built = []
    for project in chosen:
        try:
            build(work, project)
            built.append(project)
        except RuntimeError as e:
            failed += 1
            print(f"FAILED {project.name}: {e}", flush=True)
    if not args.build_only:
        with ThreadPoolExecutor(args.jobs) as pool:
            tasks = [(p, link, v, pool.submit(judge, work, p, link, v, tools)) for p in built
                     for link in sorted((work / "links" / p.name).glob("link-*")) for v in args.variant or VARIANTS]
            for project, link, variant, task in tasks:
                findings, times = task.result()
                spent = ", ".join(f"{k} {t:.0f}s" for k, t in times.items() if t >= 1)
                print(f"{'FOUND' if findings else 'ok   '} {project.name} {link.name} {variant}  {spent}", flush=True)
                for finding in findings:
                    failed += 1
                    print(f"      {finding}", flush=True)
    if failed:
        sys.exit(f"{failed} findings")


if __name__ == "__main__":
    main()
