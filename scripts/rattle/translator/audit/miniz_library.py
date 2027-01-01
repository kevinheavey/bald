"""Locked miniz release controls, including the complete upstream test list."""
import re
import subprocess

import compression
from measure import digest
import native_release
from research import bazel, failures
import zlib_release


def raw_proof(labels):
    result = bazel(labels["miniz_oxide"], check=False)
    actions = failures(result.stderr) if result.returncode else {}
    expected = {labels["rt_buf"] + ":rt_buf", labels["miniz_oxide"] + ":miniz_oxide.tests"}
    if (set(actions) != expected or any(a["errors"] != 2 or a["unresolved_names"] for a in actions.values())
            or result.stderr.count("error: `!` doesn't implement `Debug`") != 2
            or "error: `view` has goals" not in result.stderr or "__rt_arr` has goals" not in result.stderr):
        raise ValueError(("review unprojected miniz obligations", actions))
    print("raw buffer conversions and !: Debug test failures", actions, flush=True)


def rustc(expected, request="miniz_oxide"):
    args, selected, _ = native_release.build([request], ["adler2", "miniz_oxide"], expected=expected)
    if (args[1] != "--edition=2024" or selected["miniz_oxide"]["target"]["edition"] != "2021"
            or args[-4::2] != ["--extern", "--extern"] or not args[-3].startswith("adler2=")):
        raise ValueError("review miniz release graph")
    cfg = [f'--cfg=feature="{v}"' for v in expected["miniz_oxide"]["features"]]
    return [args[0], "--edition=2021", *args[2:-2], "--crate-name", "miniz_oxide", *cfg], selected


def rust_tests(work, root, expected, request="miniz_oxide"):
    args, selected = rustc(expected, request)
    controls = []
    for name, source in (("upstream", selected["miniz_oxide"]["target"]["src_path"]),
                         ("projected", root / "lib.rs")):
        test = work / name
        subprocess.run([*args, "--test", source, "-o", test], check=True)
        controls.append(test)
    return controls


def client(work, src, expected, code):
    args, _ = rustc(expected)
    library = work / "libminiz_oxide.rlib"
    subprocess.run([*args, "--crate-type=rlib", "-Cembed-bitcode=yes", src / "lib.rs", "-o", library], check=True)
    flags = native_release.compiler(["miniz_oxide", zlib_release.REQUEST], ["adler2", "zlib_rs"],
                                    expected=expected | zlib_release.EXPECTED)
    if flags[0] != args[0]:
        raise ValueError("rustc changed during miniz comparison")
    exe = work / "projected-codec"
    subprocess.run([*flags, "--extern", f"miniz_oxide={library}", "-", "-o", exe], input=code, check=True)
    return exe


def upstream(tests, harness):
    path = harness.with_name("miniz_oxide.tests.test-list")
    jobs = [row.split() for row in path.read_text().splitlines()]
    seen = {name.removeprefix("miniz_oxide::") for _, name in jobs}
    if len(seen) != 29 or len(jobs) != 29 or len({key for key, _ in jobs}) != 29:
        raise ValueError("review the selected upstream tests")
    binaries = [*tests, harness, path]
    stamps = [digest(p) for p in binaries]
    for _ in range(2):
        for test in tests:
            proc = subprocess.run([test, "--test-threads=1"], capture_output=True, text=True, check=True, timeout=60)
            passed = re.findall(r"^test (\S+) \.\.\. ok$", proc.stdout, re.M)
            if (proc.stderr or set(passed) != seen or len(passed) != len(seen)
                    or "ok. 29 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out;" not in proc.stdout):
                raise ValueError(("different test suite", test, sorted(set(passed) ^ seen)))
        for key, name in jobs:
            run = subprocess.run([harness, key], capture_output=True, timeout=60)
            if run.returncode != 50 or run.stderr:
                raise ValueError(("upstream test failed", name, run.returncode, run.stderr[:200]))
    if stamps != [digest(p) for p in binaries]:
        raise ValueError("changed tests")
    print("29 matching upstream tests passed twice", stamps, flush=True)
