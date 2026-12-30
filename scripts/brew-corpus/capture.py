#!/usr/bin/env python3
"""Build Homebrew formulae in a guest that is thrown away afterwards, and keep the inputs of their links. `guests.py` runs it.

  capture.py --config release|debug --formulae SNAPSHOT --out DIR FORMULA...

This replaces the linker of the Command Line Tools and changes Homebrew itself, so it refuses to run anywhere else.
Each kept link was done again from the kept files alone, with Homebrew's directory moved away. See README.md."""

import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent/"vcpkg-corpus")]
import machine
from licences import licence_is_free

TOOLS = Path(machine.CLT)/"usr/bin"
CORPUS, WORK = Path("/opt/corpus"), Path("/private/tmp/corpus")
CELLAR = re.compile(r"/opt/homebrew/Cellar/([^/]+)/([^/]+)/")
# What Homebrew sets for a release build, and what a debug build has instead.
LEVEL = "HOMEBREW_OPTIMIZATION_LEVEL"
DEBUG = {
    "extend/ENV/super/setup.rb": [
        (f'self["{LEVEL}"] = compiler.match?(GNU_GCC_REGEXP) ? "O2" : "Os"', f'self["{LEVEL}"] = "O0"'),
        ("set_debug_symbols if debug_symbols", "set_debug_symbols")],
    "extend/ENV/super/flags.rb": [change for level in ("O1", "O3") for change in (
        (f'with_env({LEVEL}: "{level}", &block)', f'with_env({LEVEL}: "O0", &block)'), (f'self["{LEVEL}"] = "{level}"', f'self["{LEVEL}"] = "O0"'))],
    "formula.rb": [("-DCMAKE_BUILD_TYPE=Release", "-DCMAKE_BUILD_TYPE=Debug"), ("--buildtype=release", "--buildtype=debug")],
}
ENV = {**os.environ, **{f"HOMEBREW_NO_{name}": "1" for name in (
    "AUTO_UPDATE", "ANALYTICS", "ENV_HINTS", "INSTALL_CLEANUP", "INSTALLED_DEPENDENTS_CHECK", "INSTALL_UPGRADE", "COLOR", "EMOJI")},
    # Homebrew's own curl stops working while a library that it needs is built.
    "HOMEBREW_CURL_PATH": "/usr/bin/curl", "HOMEBREW_TEMP": "/private/tmp", "DEVELOPER_DIR": machine.CLT}
for name in ("GITHUB_TOKEN", "GH_TOKEN", "HOMEBREW_GITHUB_API_TOKEN"):
    ENV.pop(name, None)


def brew(*words, log=None, timeout=1200):
    with open(log or os.devnull, "ab") as file:
        try:
            return subprocess.run(["brew", *words], env=ENV, stdin=subprocess.DEVNULL, stdout=file, stderr=file, timeout=timeout).returncode
        except subprocess.TimeoutExpired:
            return "timeout"


def inventory():
    """All of Apple's files that a link can use, before any formula ran: size, SHA-256, and digests of the members of libraries."""
    files, members = {}, set()
    sdks = [path for path in Path(machine.CLT, "SDKs").iterdir() if not path.is_symlink()]
    for top in [Path(machine.CLT, "usr/lib"), *(sdk/part for sdk in sdks for part in ("usr/lib", "System/Library"))]:
        for path in top.rglob("*"):
            if path.suffix in (".a", ".o", ".dylib", ".tbd") and path.is_file() and not path.is_symlink():
                data = path.read_bytes()
                own = hashlib.sha256(data).hexdigest()
                files[str(path)] = [len(data), own]
                members |= machine.digests(data)-{own}
    return dict(files=files, members=sorted(members))


def change(name, changes):
    """Replace words in one of Homebrew's own files, each of which must be there once."""
    path = Path(machine.output_of(["brew", "--repository"]))/"Library/Homebrew"/name
    text = path.read_text()
    for old, new in changes:
        if text.count(old) != 1:
            sys.exit(f"Homebrew's {name} does not have {old!r} once")
        text = text.replace(old, new)
    path.write_text(text)


def setup(config, out):
    """Prepare this machine. Returns the versions of its tools."""
    subprocess.run(["sudo", "xcode-select", "-s", machine.CLT], check=True)
    if brew("update", log=out/"update.log"):
        sys.exit("brew update failed")
    brew("uninstall", "--force", "--ignore-dependencies", "curl", log=out/"update.log")
    package = machine.output_of(["pkgutil", "--pkg-info=com.apple.pkg.CLTools_Executables"])
    tools = dict(macos=machine.output_of(["sw_vers", "-productVersion"]), clt=re.search(r"version: (\S+)", package)[1],
                 ld=re.search(r"PROJECT:(\S+)", machine.output_of([TOOLS/"ld-apple", "-v"]))[1], clang=machine.output_of([TOOLS/"clang", "--version"]).split("\n")[0],
                 homebrew=machine.output_of(["brew", "--version"]).split("\n")[0].split()[-1])
    (out/"system.json.gz").write_bytes(gzip.compress(json.dumps({**tools, **inventory()}).encode(), 6, mtime=0))
    if config == "debug":
        for name, changes in DEBUG.items():
            change(name, changes)
    # provision.sh put the recorder in the place of ld. Without Bald beside it, it records Apple's ld alone.
    shutil.copy(HERE/"guest/ld-shim.py", CORPUS)
    (CORPUS/"ld64.lld").unlink(missing_ok=True)
    return tools


def build(formula, logs, hours):
    """Build a formula with the links recorded. Returns the version, or why there is none."""
    for path in (WORK, CORPUS/"mode"):
        subprocess.run(["rm", "-rf", path], check=True)
    log = logs/f"{formula}.log"
    for words in (["install", "--only-dependencies", formula], ["install", "--only-dependencies", "--build-from-source", formula],
                  ["fetch", "--build-from-source", formula]):
        if code := brew(*words, log=log):
            return None, f"brew {' '.join(words)}: {code}"
    brew("uninstall", "--force", "--ignore-dependencies", formula, log=log)
    (CORPUS/"mode").write_text("capture\n")
    code = brew("install", "--build-from-source", "--verbose", formula, log=log, timeout=hours*3600)
    (CORPUS/"mode").unlink()
    if code:
        return None, f"the build failed: {code}"
    listed = subprocess.run(["brew", "list", "--versions", formula], env=ENV, stdout=subprocess.PIPE).stdout.decode().split()
    return (listed[1], None) if len(listed) == 2 else (None, f"not one version: {listed}")


def chosen(record, formula, infos):
    """A record's link as the dataset has it, with the formulae whose files it uses, or why it is left out."""
    if record.get("shim_error"):
        return None, "the recorder failed"
    if record["apple_exit"] != 0:
        return None, "Apple's ld failed"
    cwd, files, system, uses = record["cwd"], {}, [], {}
    for item in record["inputs"]:
        path = item["path"]
        if item.get("missing"):
            return None, "an input was gone after the link"
        if item.get("system"):
            system.append([os.path.realpath(os.path.join(cwd, path)), path])
            continue
        real = item.get("real") or os.path.normpath(os.path.join(cwd, path))
        if keg := CELLAR.match(real):
            if keg[1] != formula:
                info = infos.get(keg[1])
                if not info or not licence_is_free(info["license"]):
                    return None, f"licence of another formula's library: {keg[1]} ({info and info['license']})"
                uses[keg[1]] = keg[2]
        elif not re.match(rf"/private/tmp/(s-\w+/|{re.escape(formula)}-\d)", real):   # Homebrew's own directory of this build
            return None, "an input is neither the formula's nor Homebrew's"
        files[path] = item["sha256"]
    if not files:
        return None, "no inputs"
    if not machine.fit(dict(arguments=record["args"], files=files), lambda sha: machine.kind_of((WORK/"store"/sha).read_bytes())):
        return None, "an input is a program that is not the plugin's host, for another processor or of an unknown kind"
    return dict(cwd=cwd, output=record["output"], arguments=record["args"], env=record["env"], files=files, system=system,
                debug=sum(b"__DWARF" in (WORK/"store"/sha).read_bytes() for sha in set(files.values())), seconds=record["apple_seconds"], uses=uses), None


def keep(formula, version, config, tools, infos, out):
    """Take over what may be kept of the links of a build."""
    links, left_out, probes = [], [], 0
    for path in sorted((WORK/"records").glob("*.json")):
        record = json.loads(path.read_text(errors="replace"))
        if record["probe"] or re.search(r"/CompilerId\w*$", record["cwd"]):
            probes += 1
            continue
        link, reason = chosen(record, formula, infos)
        result = WORK/"out"/path.stem/"apple"
        if link and not result.exists():
            link, reason = None, "there was no output"
        if not link:
            left_out.append([record["output"], reason])
            continue
        for sha in link["files"].values():
            target = out/"files"/sha[:2]/sha
            target.parent.mkdir(parents=True, exist_ok=True)
            if not target.exists():
                shutil.copyfile(WORK/"store"/sha, target)
        links.append(dict(id=path.stem, **link, apple=dict(bytes=result.stat().st_size, **machine.facts(result))))
    return dict(config=config, formula=formula, version=version, tools=tools, links=links, left_out=left_out, probes=probes)


def again(unit, out, work):
    """Do each link again from the kept files. A link that does not give the same facts is left out."""
    kept = []
    for link in unit["links"]:
        code, text, output = machine.link_again(link, TOOLS/"ld-apple", work, lambda sha: out/"files"/sha[:2]/sha)
        if code != 0:
            unit["left_out"].append([link["output"], f"cannot be repeated: {code}, {text[-300:]}"])
            continue
        now = machine.facts(output)
        before = {key: value for key, value in link["apple"].items() if key != "bytes"}
        if other := machine.differences(before, now):
            print(f"  {unit['formula']} {link['output']}: repeated with other {', '.join(other)}: {json.dumps(other)[:600]}")
            unit["left_out"].append([link["output"], f"repeated with other {', '.join(other)}"])
        else:
            kept.append(link)
    unit["links"] = kept


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--config", choices=("release", "debug"), required=True)
    parser.add_argument("--formulae", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--hours", type=int, default=1, help="for the build of one formula")
    parser.add_argument("formula", nargs="+")
    args = parser.parse_args()
    if not (CORPUS/"env.sh").exists() or not (TOOLS/"ld-apple").exists():
        sys.exit("only for a guest of provision.sh: this replaces the linker and changes Homebrew")
    infos = {info["name"]: info for info in json.loads(args.formulae.read_bytes())}
    if refused := [name for name in args.formula if name not in infos or not licence_is_free(infos[name]["license"])]:
        sys.exit(f"unknown, or without a free licence: {' '.join(refused)}")
    out, logs = args.out.resolve(), args.out.resolve()/"logs"
    logs.mkdir(parents=True)
    tools, units, failures = setup(args.config, logs), [], {}
    (logs/"system.json.gz").rename(out/"system.json.gz")
    for formula in dict.fromkeys(args.formula):
        start = time.time()
        version, problem = build(formula, logs, args.hours)
        # CMake's and Meson's debug types can rename libraries, which a recipe does not expect. The compiler gets -O0 -g without them too.
        again_plain = args.config == "debug" and bool(problem) and problem.startswith("the build failed: 1")
        if again_plain:
            types = DEBUG["formula.rb"]
            change("formula.rb", [(new, old) for old, new in types])
            version, problem = build(formula, logs, args.hours)
            change("formula.rb", types)
        if problem:
            failures[formula] = problem
            print("    "+"\n    ".join((logs/f"{formula}.log").read_text(errors="replace").splitlines()[-12:]), flush=True)
            # Others can need it.
            brew("install", formula, log=logs/f"{formula}.log")
        else:
            units.append({**keep(formula, version, args.config, tools, infos, out), **({"build_type": "release"} if again_plain else {})})
        print(f"{formula} {version or problem}: {len(units[-1]['links']) if not problem else 0} links, {time.time()-start:.0f} s", flush=True)
    subprocess.run("rm -rf /private/tmp/corpus; sudo mv /opt/homebrew /opt/homebrew-away", shell=True, check=True)
    for path in [*Path("/private/tmp").glob("s-*"), *(path for unit in units for path in Path("/private/tmp").glob(f"{unit['formula']}-*"))]:
        shutil.rmtree(path, ignore_errors=True)
    needed = set()
    for unit in units:
        again(unit, out, Path("/private/tmp/again"))
        needed |= {sha for link in unit["links"] for sha in link["files"].values()}
        (out/"units").mkdir(exist_ok=True)
        (out/"units"/f"{unit['formula']}.json").write_text(json.dumps(unit))
        print(f"{unit['formula']}: {len(unit['links'])} links repeated from the kept files; left out {len(unit['left_out'])}", flush=True)
        for output, reason in unit["left_out"][:8]:
            print(f"  {output}: {reason[:300]}")
    for path in (out/"files").glob("*/*"):
        if path.name not in needed:
            path.unlink()
    (out/"failures.json").write_text(json.dumps(failures))
    if not units:
        sys.exit("no formula was built")


if __name__ == "__main__":
    main()
