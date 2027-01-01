"""Common executable and record checks for the codec proof clients."""
from collections import Counter
from hashlib import sha256
import json
import re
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


def rejected(stderr, expected, reason):
    """Require the right number of occurrences in each affected proof."""
    actions = failures(stderr) if stderr else {}
    reasons = (reason,) if isinstance(reason, str) else reason
    if (not reasons or not all(reasons) or set(actions) != expected or "compiler bug:" in stderr
            or any(a["errors"] != len(reasons) or a["unresolved_names"] for a in actions.values())):
        return False
    blocks = re.split(r"^ERROR: .*?Checking the theorem of \S+ failed: ", stderr, flags=re.M)[1:]
    counts = Counter(reasons)
    return (len(blocks) == len(expected)
            and all(block.count(text) == count for block in blocks for text, count in counts.items()))


def verify_pair(root, name, library, machine, mutations):
    return verify(root, name, machine, mutations, library=library)


def verify(root, name, machine, mutations, *, library=None):
    """Check a codec client and any upstream harness with the same proofs.
    Each mutation must fail at its own proof in every affected build.
    """
    # An observer can introduce a second copy of the expression being
    # tested. Check all edits against the exact staged source before a
    # long build, including edits destined for the last negative check.
    mutations = tuple(mutations)
    for file, old, new, _ in mutations:
        once((root / file).read_text(), old, new)

    base = WORKSPACE / "bazel-bin" / root.name
    app = base / name / name
    tests = base / library / "check_harness" if library else None
    stamp = tree_hash(root)
    target = f"//{root.name}/{name}"
    package_name = f"//{root.name}/{library}"
    cmd = ["bazel", "build", "--jobs=2", "--keep_going", target]

    def build():
        targets = [package_name + ":check"] if library else []
        out = subprocess.run([*cmd, *targets], cwd=WORKSPACE, capture_output=True, text=True)
        if out.returncode or stamp != tree_hash(root):
            raise RuntimeError(out.stderr)
        if not library:
            return (verdict(app),)
        return verdict(app), verdict(tests), digest(tests.with_name(library + ".tests.test-list"))

    good = build()
    title = "strict client, upstream harness and test list" if library else "strict client"
    print(title, good, flush=True)
    machine(app)
    for file, old, new, reason in mutations:
        path = root / file
        source = path.read_text()
        try:
            path.write_text(once(source, old, new))
            wrong = subprocess.run(cmd, cwd=WORKSPACE, capture_output=True, text=True)
        finally:
            path.write_text(source)
        crate = file.split("/")[0]
        expected = {f"//{root.name}/{crate}:{crate}"}
        if library == crate:
            expected.add(package_name + ":" + library + ".tests")
        # A changed wire field can invalidate several branches of one
        # contract. Match all diagnostics and reject any extra failure.
        if not wrong.returncode or not rejected(wrong.stderr, expected, reason):
            raise RuntimeError(("expected original obligation to reject mutation", reason, wrong.stderr[:3000]))
        print("rejected", file, repr(new), reason, flush=True)
    if build() != good:
        raise ValueError("verdict changed after restoring codec")
    return app, tests
