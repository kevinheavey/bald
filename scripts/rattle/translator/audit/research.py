"""Isolated runtime experiments. Never publish an unproved build as a verdict."""
import json
import re
import subprocess

from verified import WORKSPACE, tree_hash


def bazel(label, *, check=True):
    # Contract checking large dependencies can use several GiB per action.
    return subprocess.run(["bazel", "build", "--keep_going", "--jobs=1", label],
                          cwd=WORKSPACE, text=True, capture_output=True, check=check)


def binary(folder, name, src, deps):
    """Try a normal verdict and separately label failures in empirical reports."""
    crate = folder / name
    (crate / "src").mkdir(parents=True)
    (crate / "src/main.rs").write_bytes(src)
    rendered = json.dumps(["//library/std", *deps])
    prefix = f"//{folder.name}/{name}"
    build = crate / "BUILD.bazel"
    body = (f'rattle_binary(name="{name}", crate_edition="2024", const_eval=True, '
            f'debug_assertions=False, o3=True, fallback=False, deps={rendered}, proved=')
    load = 'load("//bazel:rules.bzl", "rattle_binary")\n'
    build.write_text(load + body + 'True)\n')
    stamp = tree_hash(folder)
    strict = bazel(prefix, check=False)
    path = WORKSPACE / "bazel-bin" / folder.name / name / name
    if stamp != tree_hash(folder):
        raise RuntimeError("inputs changed during proof")
    if strict.returncode == 0:
        if not path.with_suffix(".verdict").is_file():
            raise RuntimeError("missing verdict")
        print(json.dumps({"crate": name, "verdict": True, "input": stamp}), flush=True)
        return path, True
    return trial(folder, name, src, deps, strict.stderr, stamp), False


def foreign_binary(folder, name, src, deps, symbols):
    """Check the client's obligations as a library, with no foreign axioms.

    The Bazel binary rule requires a list of trusted foreign calls to
    even analyze a proved executable. Keep the same source in the
    library and the separate unproved executable.
    """
    crate = folder / name
    (crate / "src").mkdir(parents=True)
    (crate / "src/lib.rs").write_bytes(src)
    rendered = json.dumps(["//library/std", *deps])
    (crate / "BUILD.bazel").write_text(
        'load("//bazel:rules.bzl", "rattle_library")\n'
        f'rattle_library(name="{name}", crate_edition="2024", const_eval=True, '
        f'debug_assertions=False, deps={rendered})\n')
    stamp = tree_hash(folder)
    label = f"//{folder.name}/{name}"
    strict = bazel(label, check=False)
    if stamp != tree_hash(folder):
        raise RuntimeError("foreign client inputs changed")
    errors = [line for line in strict.stderr.splitlines() if line.startswith("error:")]
    expected = [f"error: a proved function uses `{symbol}`, which is foreign and unsafe" for symbol in symbols]
    if not expected or not strict.returncode or sorted(errors) != sorted(expected):
        raise RuntimeError("review foreign calls in client\n" + strict.stderr[-2500:])
    actions = failures(strict.stderr)
    if set(actions) != {f"{label}:{name}"} or actions[f"{label}:{name}"]["errors"] != len(expected):
        raise RuntimeError("unexpected proof action for foreign calls")
    return trial(folder, name, src, deps, strict.stderr, stamp, checked=label, foreign=True)


def check_dependency_first(folder, dependency, name, src, deps):
    """Prove a required library first, before starting expensive downstream checks."""
    if dependency not in deps:
        raise ValueError("the proof target must be a direct dependency")
    stamp = tree_hash(folder)
    result = bazel(dependency, check=False)
    if stamp != tree_hash(folder):
        raise RuntimeError("inputs changed during proof")
    if result.returncode == 0:
        return binary(folder, name, src, deps)
    print(json.dumps({"blocked_by": dependency, "input": stamp,
                      "client_verdict_attempted": False}), flush=True)
    path = trial(folder, name, src, deps, result.stderr, stamp, checked=dependency)
    return path, False


def failures(diagnostic):
    """Separate test-only name resolution failures from library obligations.

    Bazel emits one action's diagnostic block at a time. A RattleTheorem
    action can fail while loading tests or checking names, before any
    proof runs. Its error total alone is not a count of missing proofs.
    """
    result = {}
    target = None
    for line in diagnostic.splitlines():
        if line.startswith("error:") and re.search(
                r"no checked file could be written|no part of module .* can be written|"
                r"\(os error [0-9]+\)|No space left on device|out of memory|internal compiler error", line, re.I):
            raise RuntimeError("build infrastructure failed during theorem checking\n" + line)
        if line == "ERROR: Build did NOT complete successfully":
            continue
        if line.startswith("ERROR:"):
            action = re.search(r"Checking the theorem of (\S+) failed: \(Exit 1\):", line)
            if (target or not action or "executing RattleTheorem command" not in line
                    or action[1] in result):
                raise RuntimeError(diagnostic)
            target = action[1]
            result[target] = {"test_configuration": target.endswith(".tests"),
                              "unresolved_names": [], "errors": None}
        elif match := re.fullmatch(r"found (\d+) errors?", line):
            if not target or int(match[1]) == 0:
                raise RuntimeError(diagnostic)
            result[target]["errors"] = int(match[1])
            target = None
        elif target and (missing := re.match(r"error: nothing named `([^`]+)` is in scope", line)):
            names = result[target]["unresolved_names"]
            if missing[1] not in names:
                names.append(missing[1])
    if target or not result:
        raise RuntimeError(diagnostic)
    return result


def trial(folder, name, src, deps, diagnostic, stamp, *, checked=None, foreign=False):
    actions = failures(diagnostic)
    for line in diagnostic.splitlines():
        if line.startswith(("ERROR:", "found ", "error:")):
            print(line)
    print(json.dumps({"crate": name, "verdict": False, "input": stamp, "checked": checked or name,
                      "diagnostics": actions, "execution": "UNPROVED"}), flush=True)
    # A separate Bazel package prevents the runtime from replacing any
    # strict target, and keeps the proof attempt independently reproducible.
    trial = folder / (name + "_runtime")
    prefix = f"//{folder.name}/{trial.name}:{name}"
    path = WORKSPACE / "bazel-bin" / folder.name / trial.name / name
    rendered = json.dumps(["//library/std", *deps])
    native = "cc_deps=[], " if foreign else ""
    body = (f'rattle_binary(name="{name}", crate_edition="2024", const_eval=True, '
            f'debug_assertions=False, {native}o3=True, fallback=False, deps={rendered}, proved=')
    load = 'load("//bazel:rules.bzl", "rattle_binary")\n'
    (trial / "src").mkdir(parents=True)
    (trial / "src/main.rs").write_bytes(src)
    (trial / "BUILD.bazel").write_text(load + body + 'False)\n')
    stamp = tree_hash(folder)
    result = bazel(prefix, check=False)
    if (result.returncode or not path.with_suffix(".unproved").is_file()
            or path.with_suffix(".verdict").exists() or tree_hash(folder) != stamp):
        raise RuntimeError(result.stderr)
    return path
