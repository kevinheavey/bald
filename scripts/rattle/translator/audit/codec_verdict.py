"""Common executable and record checks for the codec proof clients."""
from hashlib import sha256
import json
import subprocess

from measure import digest
from research import failures
from ruzstd_release import execute
from section_source import once
from verified import WORKSPACE, tree_hash


def verdict(app):
    if (not app.is_file() or app.with_suffix(".unproved").exists()
            or not app.with_suffix(".verdict").is_file() or digest(app) != digest(app.with_suffix(".verdict"))
            or app.with_suffix(".verdict.axioms").exists()):
        raise ValueError(("expected a strict verdict", app))
    if (subprocess.check_output(["nm", "-u", app]) or b"(NEEDED)" in subprocess.check_output(["readelf", "-d", app])):
        raise ValueError(("unexpected linked dependency", app))
    return digest(app)


def compare(programs, title, request, check, count):
    reference = None
    for name, program in programs.items():
        for _ in range(2):
            actual = execute(program, request)
            if reference is None:
                info = check(actual)
                reference = actual
            elif actual != reference:
                first = next((i for i, (x, y) in enumerate(zip(actual, reference)) if x != y),
                             min(len(actual), len(reference)))
                raise ValueError((title, name, "response differs at byte", first,
                                  reference[first:first + 64], actual[first:first + 64]))
    print(json.dumps(dict(group=title, cases=count, coverage=info, requests=sha256(request).hexdigest(),
                          response=sha256(reference).hexdigest(), bytes=len(reference), repetitions=2),
                     sort_keys=True), flush=True)


def verify_pair(root, name, library, machine, mutations):
    """Check a codec client and its test harness with the same proofs.
    Each mutation must fail at its own proof in every affected build.
    """
    base = WORKSPACE / "bazel-bin" / root.name
    app = base / name / name
    tests = base / library / "check_harness"
    stamp = tree_hash(root)
    target = f"//{root.name}/{name}"
    package_name = f"//{root.name}/{library}"
    cmd = ["bazel", "build", "--jobs=2", "--keep_going", target]

    def build():
        out = subprocess.run([*cmd, package_name + ":check"], cwd=WORKSPACE, capture_output=True, text=True)
        if out.returncode or stamp != tree_hash(root):
            raise RuntimeError(out.stderr)
        return verdict(app), verdict(tests), digest(tests.with_name(library + ".tests.test-list"))

    good = build()
    print("strict client, upstream harness and test list", good, flush=True)
    machine(app)
    for file, old, new, reason in mutations:
        path = root / file
        source = path.read_text()
        try:
            path.write_text(once(source, old, new))
            wrong = subprocess.run(cmd, cwd=WORKSPACE, capture_output=True, text=True)
        finally:
            path.write_text(source)
        actions = failures(wrong.stderr) if wrong.returncode else {}
        crate = file.split("/")[0]
        expected = {f"//{root.name}/{crate}:{crate}"}
        if library == crate:
            expected.add(package_name + ":" + library + ".tests")
        # A changed wire field can invalidate several branches of one
        # contract. Match all diagnostics and reject any extra failure.
        reasons = (reason,) if isinstance(reason, str) else reason
        if (not reasons or len(set(reasons)) != len(reasons) or set(actions) != expected
                or any(a["errors"] != len(reasons) or a["unresolved_names"] for a in actions.values())
                or any(wrong.stderr.count(r) != len(expected) for r in reasons)
                or "compiler bug:" in wrong.stderr):
            raise RuntimeError(("expected original obligation to reject mutation", reason, wrong.stderr[:3000]))
        print("rejected", file, repr(new), reason, flush=True)
    if build() != good:
        raise ValueError("verdict changed after restoring codec")
    return app, tests
