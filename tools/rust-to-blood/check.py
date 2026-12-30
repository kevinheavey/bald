#!/usr/bin/env python3
"""Translate crates, build them with Blood and compare every test with Rust.

    check.py [--stage] [--json FILE] CRATE...

A crate passes when it translates without a refusal, Blood builds it, both
sides have the same tests, and every test has the same outcome. A crate with
refusals can only be `partial`: what does not reach them is built and tested
too, to find wrong translations early, but the crate does not count. Each Blood
test runs in a process of its own. Nothing here is taken as equal because it
could not be run.

Blood builds only what the tests reach. With --stage, `blood check` also looks
at every function that no test reaches: a crate with one that Blood rejects is
`rejected`, whatever its tests say. A crate without tests then `builds`,
which is no pass: nothing was compared. Bald's test programs are not built for
such crates.

A function that depends on its call may have callers in other crates only. Such
a crate is `uncalled`, unless the others that are checked here call them all.
With --stage, a caller that is refused will do: what it calls is translated as
a package of its own (`out/CRATE/callers`). In either case Blood must accept
the function and all that it calls. The last lines tell how many crates pass
so. No test ran those functions, unless a caller's test did.

Blood's store and Bald's test program are deleted once a crate is judged.
"""
import argparse
import concurrent.futures
import functools
import json
import os
import re
import subprocess
import sys
import tempfile
import tomllib
from pathlib import Path

HERE = Path(__file__).resolve().parent
BALD = HERE.parent.parent
OUT = HERE / "out"
BLOOD = "0.0.25"


def run(command, seconds=600, **kwargs):
    try:
        return subprocess.run(command, capture_output=True, text=True, errors="replace", timeout=seconds, **kwargs)
    except subprocess.TimeoutExpired:
        return subprocess.CompletedProcess(command, 124, "", f"stopped after {seconds} seconds")


def tool_environment():
    env = dict(os.environ, RUSTC_BOOTSTRAP="1")
    env["PATH"] = f"{Path.home()}/.blood/bin:{env['PATH']}"
    root = run(["rustc", "--print", "sysroot"], cwd=HERE).stdout.strip()
    env["LD_LIBRARY_PATH"] = f"{root}/lib"
    # Cargo gives this to integration tests.
    env["CARGO_TARGET_TMPDIR"] = str(BALD / "target/tmp")
    env["CARGO"] = f"{root}/bin/cargo"
    return env


ENV = tool_environment()


def blood(command, out):
    """Run Blood on one crate, with a store that is deleted afterwards: they take 90 MB each."""
    with tempfile.TemporaryDirectory() as store:
        return run(["blood", *command, "--db", store], env=ENV, cwd=out)


def has_tests(crate):
    """Whether a crate's text has a test. The translator lists the tests too, so a wrong no is seen."""
    files = (f for d in ("src", "tests") for f in (BALD / "crates" / crate / d).rglob("*.rs"))
    return any(re.search(r"\btest\b", f.read_text()) for f in files)


def rust_binaries(crates, tests=True):
    """Build the Rust tests of all crates, or only what the crates need.

    By crate: the paths of the test programs, the translator's arguments, and
    the arguments and environment for rustc.
    """
    command = ["test", "--no-run", "--lib", "--tests", "--no-fail-fast"] if tests else ["build", "--lib"]
    command = ["cargo", *command, "--profile", "ci-test", "--message-format=json", *(f"-p={c}" for c in crates)]
    done = run(command, 3600, cwd=BALD, env=dict(os.environ, CARGO_INCREMENTAL="0"))
    if done.returncode:
        sys.exit(done.stderr[-4000:])
    found, libraries, builds, programs = {}, {}, {}, {}
    for line in done.stdout.splitlines():
        message = json.loads(line)
        path = Path(message.get("package_id", "").split("#")[0].removeprefix("path+file://"))
        if message.get("reason") == "build-script-executed" and path.parent == BALD / "crates":
            env = [f"OUT_DIR={message['out_dir']}", *("=".join(pair) for pair in message["env"])]
            builds.setdefault(path.name, {})["env"] = env
            if message["cfgs"]:
                builds[path.name]["cfgs"] = message["cfgs"]
        if message.get("reason") == "compiler-artifact" and "custom-build" not in message["target"]["kind"]:
            # What a build script uses is built once more, without optimization and with other features.
            keep = dict.setdefault if message["profile"]["opt_level"] == "0" else dict.__setitem__
            keep(builds.setdefault(path.name, {}), "features", message["features"])
            for file in () if message.get("executable") else message["filenames"]:
                if file.endswith((".rlib", ".so")):
                    name = message["target"]["name"].replace("-", "_")
                    # Other versions are what dependencies need: only their directory counts.
                    libraries[file] = file
                    if versions().get(name) in (None, message["package_id"].rpartition("@")[2]):
                        keep(libraries, name, file)
        if message.get("executable") and message["target"]["kind"] == ["bin"] and not message["profile"]["test"]:
            program = f"CARGO_BIN_EXE_{message['target']['name']}={message['executable']}"
            programs.setdefault(path.name, []).append(program)
        if message.get("executable") and message.get("profile", {}).get("test"):
            crate = Path(message["manifest_path"]).parent.name
            kind = message["target"]["kind"]
            stem = message["target"]["name"].replace("-", "_")
            found.setdefault(crate, []).append(("" if "test" not in kind else f"it_{stem}::", message["executable"]))
    for crate, env in programs.items():
        # Only its own integration tests are told where its programs are.
        builds.setdefault(crate, {})["programs"] = env
    given = {c: externs(c, libraries, builds) for c in crates}
    return found, given, {c: for_rustc(c, libraries, builds) for c in crates}


@functools.cache
def versions():
    """The versions that Bald's crates use, of dependencies that `Cargo.lock` has several of."""
    packages = tomllib.loads((BALD / "Cargo.lock").read_text())["package"]
    uses = [u.split() for p in packages if (BALD / "crates" / p["name"]).is_dir() for u in p.get("dependencies", [])]
    return {u[0].replace("-", "_"): u[1] for u in uses if len(u) > 1}


def manifest(crate):
    return tomllib.loads((BALD / "crates" / crate / "Cargo.toml").read_text())


def named(crate, tests):
    """The crates that a crate names as dependencies."""
    tables = [manifest(crate), *manifest(crate).get("target", {}).values()]
    kinds = ("dependencies", "dev-dependencies") if tests else ("dependencies",)
    return sorted({n for t in tables for k in kinds for n in t.get(k, {})})


def translatable(crate, builds):
    """Whether a crate is Bald's own, and its source is all there is to it."""
    directory = BALD / "crates" / crate
    if not (directory / "src/lib.rs").exists() or "cfgs" in builds.get(crate, {}):
        return False
    return not manifest(crate).get("lib", {}).get("proc-macro")


def settings(crate, builds):
    """What Bald's build sets for a crate."""
    env = [f"CARGO_MANIFEST_DIR={BALD / 'crates' / crate}", f"CARGO_PKG_VERSION={manifest(crate)['package']['version']}"]
    build = builds.get(crate, {})
    return [a for e in env + build.get("env", []) + build.get("programs", []) for a in ("--env", e)]


def externs(crate, libraries, builds):
    """The arguments for the crates that a crate and its tests need.

    Bald's own are translated with it. The others are only named, as rustc needs
    them to say which use is refused.
    """
    merged, others, queue = set(), set(), named(crate, True)
    while queue:
        name = queue.pop()
        # What only another platform needs isn't built.
        if name == crate or name in merged or name.replace("-", "_") not in libraries:
            continue
        if translatable(name, builds):
            merged.add(name)
            queue.extend(named(name, False))
        else:
            others.add(name.replace("-", "_"))
    known = sorted(n for n in others if n in libraries)
    given = [a for f in builds.get(crate, {}).get("features", []) for a in ("--feature", f)] + settings(crate, builds)
    for name in sorted(merged):
        features = [a for f in builds.get(name, {}).get("features", []) for a in ("--feature", f)]
        given += ["--merge", str(BALD / "crates" / name), *features, *settings(name, builds)]
    given += [a for n in known for a in ("--extern", f"{n}={libraries[n]}")]
    return given + [a for d in sorted({str(Path(f).parent) for f in libraries.values()} if known else ()) for a in ("-L", f"dependency={d}")]


def for_rustc(crate, libraries, builds):
    """The arguments and environment that a crate and its tests are compiled with."""
    names = [n.replace("-", "_") for n in named(crate, True) if n != crate]
    given = [a for n in names if n in libraries for a in ("--extern", f"{n}={libraries[n]}")]
    given += [a for d in sorted({str(Path(f).parent) for f in libraries.values()}) for a in ("-L", f"dependency={d}")]
    given += [f'--cfg=feature="{f}"' for f in builds.get(crate, {}).get("features", [])]
    return given, dict(e.split("=", 1) for e in settings(crate, builds)[1::2])


def rust_outcomes(crate, binaries):
    outcomes = {}
    for prefix, binary in binaries:
        # Not from its output, into which a test that starts a program can write.
        with tempfile.TemporaryDirectory() as directory:
            log, cwd = Path(directory) / "log", BALD / "crates" / crate
            names = set(re.findall(r"^(\S+): test$", run([binary, "--list"], cwd=cwd).stdout, re.M))
            run([binary, "--test-threads=2", "--logfile", log], cwd=cwd)
            result = None
            for line in log.read_text().splitlines() if log.exists() else ():
                # A result with a reason can take several lines; the name ends it.
                if started := re.match(r"(ok|failed|ignored)\b", line):
                    result = {"failed": "FAILED"}.get(started[1], started[1])
                name = line.rsplit(" ", 1)[-1]
                if result and name in names:
                    outcomes[prefix + name] = result
                    result = None
    return outcomes


def panic_text(stderr):
    """Blood's traps in Rust's words, for `should_panic(expected)`."""
    text = re.sub(r"index (\d+) out of bounds for len (\d+)", r"index out of bounds: the len is \2 but the index is \1", stderr)
    return text.replace("division by zero", "attempt to divide by zero")


def blood_outcome(program, name, expected, directory):
    done = run([program, name], 120, cwd=directory)
    if expected == "-":
        return ("ok", "") if done.returncode == 0 else ("FAILED", done.stderr[-600:] or f"exit {done.returncode}")
    wanted = re.sub(r"\\(.)", lambda m: {"n": "\n", "t": "\t"}.get(m[1], m[1]), expected.removeprefix("panic:"))
    if done.returncode in (1, 101) and wanted in panic_text(done.stderr) and "that Rust never reaches" not in done.stderr:
        return "ok", ""
    return "FAILED", f"wanted a panic with {wanted!r}, got exit {done.returncode}: {done.stderr[-600:]}"


def rejections(output, out):
    """Blood's complaints, each with the Rust function that it is about, and the Blood functions
    they name. Those are None if a complaint names none, or is of a kind that keeps Blood from
    looking at each function."""
    known = {line.split("\t", 1)[0] for line in (out / "instances.tsv").read_text().splitlines()}
    named = set()
    origins = dict(line.split("\t", 1) for line in (out / "origins.tsv").read_text().splitlines())
    sources = {}
    found = []
    for line in output.splitlines():
        if not re.match(r"\[\w+\] ", line):
            continue
        about = None
        if at := re.search(r"\b(src/\w+\.blood):(\d+)", line):
            source = sources.setdefault(at[1], (out / at[1]).read_text().splitlines())
            for above in reversed(source[: int(at[2])]):
                if head := re.match(r"(?:pub )?fn ([\w.]+)", above):
                    about = head[1]
                    break
        names = [n.split(".", 1)[-1] for n in re.findall(r"\((?:\w+:)?(\w+\.[\w.]+)\)", line)]
        functions = {about, *names} & known
        complete = named is not None and line.startswith(("[check]", "[access]"))
        named = named | functions if functions and complete else None
        if about not in origins:
            # No place, or one in the runtime: the message names the caller.
            about = next((n for n in names if n in origins), about)
        place, name = origins.get(about, "\t").split("\t")
        said = re.sub(r" \((?:\w+:)?\w+\.[\w.]+\)| at src/.*", "", line)
        said = said if len(said) < 160 else said[:160] + "…"
        within = f" in `{name or about}`" if name or about else ""
        found.append(f"{place or 'no Rust function'}: rejected by Blood: {said}{within}")
    return list(dict.fromkeys(found)), named if found else None


def blood_check(out):
    """What Blood rejects in a whole package, and the places of the dependencies' functions in it
    that it accepts, with all that they call."""
    done = blood(["check", "--all-errors"], out)
    said, wrong = [], set()
    if done.returncode:
        said, wrong = rejections(done.stdout + done.stderr, out)
        said = said or [done.stderr[-600:]]
    if wrong is None:
        return said, set()
    lines = [line.split("\t") for line in (out / "instances.tsv").read_text().splitlines()]
    calls = {name: called.split(",") for name, _, called in lines}
    # What calls a wrong one is as good as wrong.
    while more := {name for name in calls if name not in wrong and not wrong.isdisjoint(calls[name])}:
        wrong |= more
    return said, {place for name, places, _ in lines if name not in wrong for place in places.split(",") if place}


def check(crate, binaries, libraries, stage=False):
    try:
        return judged(crate, binaries, libraries, stage)
    finally:
        for _, binary in binaries:
            Path(binary).unlink(missing_ok=True)


def judged(crate, binaries, libraries, stage):
    source, out = BALD / "crates" / crate, OUT / crate
    out.mkdir(parents=True, exist_ok=True)
    (out / "externs.txt").write_text(" ".join(libraries))
    result = {"crate": crate, "tests": 0, "agree": 0, "refused": 0, "stage": "translate", "detail": ""}
    done = run([HERE / "target/release/rust-to-blood", source, out, *libraries], env=ENV)
    # Exit 3: only benchmarks are refused, which are no tests. Exit 4: besides,
    # some functions can only be translated with a caller, and this crate has none.
    refusals = done.stderr[-6000:] if done.returncode in (1, 4) else ""
    result["detail"] = refusals or done.stderr[-6000:]
    status = done.returncode
    result["benches_refused"] = status == 3
    if done.returncode not in (0, 1, 3, 4):
        return result
    result["lines"] = len((out / "src/lib.blood").read_text().splitlines())
    result["stage"] = "build"
    package = crate.replace("-", "_")
    program = out / "program"
    program.unlink(missing_ok=True)
    done = blood(["build", f"{package}.main", "--release", "--symbols", "-o", program], out)
    if done.returncode or not program.exists():
        said = done.stdout + done.stderr
        result["rejected"], _ = rejections(said, out)
        result["detail"] = "\n".join([*result["rejected"][:20], refusals[:3000], said[:3000]])
        return result
    if stage:
        result["unreached"], accepted = blood_check(out)
        if (out / "callers").exists():
            _, called = blood_check(out / "callers")
            result["called"] = sorted(called)
    result["stage"] = "test"
    rust = rust_outcomes(crate, binaries)
    listed = [line.split("\t") for line in (out / "tests.tsv").read_text().splitlines()]
    # A test that Rust ignores shows nothing, so it does not count.
    result["tests"] = sum(outcome != "ignored" for outcome in rust.values())
    problems = []
    if {name for name, *_ in listed} != set(rust):
        problems.append(f"different tests: {sorted({n for n, *_ in listed} ^ set(rust))}")
    for name, state, expected in listed:
        if state == "refused":
            result["refused"] += 1
            continue
        if state == "ignored" and rust.get(name) == "ignored":
            continue
        mine, why = ("ignored", "") if state == "ignored" else blood_outcome(program, name, expected, source)
        if mine == rust.get(name):
            result["agree"] += 1
            if mine == "FAILED":
                result.setdefault("fail", []).append(name)
        else:
            problems.append(f"{name}: Rust {rust.get(name)}, Blood {mine}: {why}")
    result["detail"] = "\n".join(filter(None, [*problems, refusals]))
    if not problems:
        reached = (out / "reached.txt").read_text().splitlines()
        result["reached"] = [place for place in reached if not stage or place in accepted]
        result["stage"] = {1: "partial", 4: "uncalled"}.get(status, "pass" if result["tests"] else "untested")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--json", type=Path)
    parser.add_argument("--stage", action="store_true", help="also check what no test reaches, and crates without tests")
    parser.add_argument("crates", nargs="+")
    args = parser.parse_args()
    if args.json:
        # A run that is cut off leaves no older answer behind.
        args.json.unlink(missing_ok=True)
    version = run(["blood", "--version"], env=ENV).stdout
    if BLOOD not in version:
        sys.exit(f"Blood {BLOOD} is needed, found {version!r}")
    built = run(["cargo", "build", "--release"], 1200, cwd=HERE, env=dict(os.environ, CARGO_INCREMENTAL="0"))
    if built.returncode:
        sys.exit(built.stderr)
    binaries, libraries = {}, {}
    untested = {c for c in args.crates if args.stage and not has_tests(c)}
    for crates, tests in (([c for c in args.crates if c not in untested], True), (sorted(untested), False)):
        if crates:
            found, given, _ = rust_binaries(crates, tests)
            binaries |= found
            libraries |= given
    with concurrent.futures.ThreadPoolExecutor(max(1, (os.cpu_count() or 2) - 1)) as pool:
        results = list(pool.map(lambda c: check(c, binaries.get(c, []), libraries[c], args.stage), args.crates))
    # A function that depends on its caller is translated with the crate that has one.
    reached, called = {}, {}
    for r in results:
        for kind, places in (("reached", reached), ("called", called)):
            for place in r.pop(kind, []):
                places.setdefault(place, r["crate"])
    for r in results:
        if r["stage"] == "uncalled":
            refused = (OUT / r["crate"] / "refused.txt").read_text()
            places = set(re.findall(r"^(/\S+?:\d+):.*depends on its call", refused, re.M))
            r["uncalled"] = sorted(places - reached.keys() - called.keys())
            if places and not r["uncalled"]:
                r["stage"] = "pass" if r["tests"] else "untested"
                r["callers"] = sorted({reached[place] for place in places & reached.keys()})
                r["refused_callers"] = sorted({called[place] for place in places - reached.keys()})
        if r["stage"] == "pass" and r.get("unreached"):
            r["stage"] = "rejected"
        if args.stage and r["stage"] == "untested":
            r["stage"] = "unbuilt" if r["unreached"] else "builds"
    for r in results:
        print(f"{r['stage']:9} {r['agree']:3}/{r['tests']:<3} {r['crate']}")
        if r["stage"] != "pass":
            print("    " + r["detail"][:1500].replace("\n", "\n    "))
        for said in r.get("unreached", []):
            print(f"    no test reaches it: {said}")
    passed = [r for r in results if r["stage"] == "pass"]
    tests = sum(r["tests"] for r in passed)
    part = [r for r in results if r["stage"] == "partial"]
    print(f"{len(part)} are partial: {sum(r['agree'] for r in part)} of their {sum(r['tests'] for r in part)} tests agree, the rest are refused")
    lonely = [r for r in results if r["stage"] == "uncalled"]
    print(f"{len(lonely)} have functions without a caller to translate them for; their {sum(r['tests'] for r in lonely)} tests agree")
    print(f"{len(passed)} of {len(results)} crates pass; their {tests} tests agree")
    others = [r for r in passed if r.get("callers") or r.get("refused_callers")]
    refused = [r for r in others if r["refused_callers"]]
    print(f"{len(others)} of those have functions that only other crates call, for {len(refused)} of them only refused functions")
    if args.stage:
        print(f"{sum(r['stage'] == 'rejected' for r in results)} would pass, but have functions that Blood rejects and no test reaches")
        builds = [r for r in results if r["stage"] == "builds"]
        bare = len(builds) + sum(r["stage"] == "unbuilt" for r in results)
        print(f"{len(builds)} of {bare} crates without tests build; these are no passes")
        whole = sum(r.get("unreached") == [] for r in lonely)
        print(f"{whole} of the {len(lonely)} with functions without a caller build, apart from those functions")
        print(f"{sum(bool(r.get('unreached')) for r in results)} in all have functions that Blood rejects and no test reaches")
    for r in results:
        if r.get("fail"):
            print(f"{r['crate']}: these agree because they fail in Rust too: {', '.join(r['fail'])}")
    if args.json:
        partly = args.json.with_name(f"{args.json.name}.part")
        partly.write_text(json.dumps(results, indent=1) + "\n")
        partly.replace(args.json)
    sys.exit(any(r["stage"] not in ("pass", "builds") for r in results))


if __name__ == "__main__":
    main()
