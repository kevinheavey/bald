"""Check a compression executable, reject private mutations and reproduce the strict verdict."""
from measure import digest
from research import bazel, failures
from section_source import once
from verified import WORKSPACE, tree_hash


def verify(root, target, name, library, mutations):
    label = f"//{root.name}/{name}"
    app = WORKSPACE / "bazel-bin" / root.name / name / name
    stamp = tree_hash(root)

    def strict():
        run = bazel(label, check=False)
        if (run.returncode or tree_hash(root) != stamp or not app.with_suffix(".verdict").is_file()
                or app.with_suffix(".unproved").exists() or digest(app.with_suffix(".verdict")) != digest(app)):
            raise RuntimeError(run.stderr)
        return digest(app)

    good = strict()
    print("strict executable and verdict", good, flush=True)

    original = target.read_text()
    for old, bad, symptom in mutations:
        try:
            modified = once(original, old, bad)
            target.write_text(modified)
            wrong = bazel(label, check=False)
        finally:
            target.write_text(original)
        errors = failures(wrong.stderr) if wrong.returncode else {}
        if (set(errors) != {f"//{root.name}/{library}:{library}"} or symptom not in wrong.stderr
                or "compiler bug:" in wrong.stderr or "nothing named" in wrong.stderr):
            raise RuntimeError(("expected a proof failure", old, wrong.stderr[:2400]))
        print("proof rejected", repr(bad), flush=True)
    if strict() != good:
        raise ValueError("strict executable changed after restoration")
    return app
