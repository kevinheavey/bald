"""Offline LegacyNet debug captures, using the LegacyC disposable Docker runner."""
import argparse
import importlib.util
import json
import shutil
import subprocess
from pathlib import Path

from verify_net import verify_capture

HERE = Path(__file__).resolve().parent
LEGACY = HERE.with_name("LegacyC")
spec = importlib.util.spec_from_file_location("legacy_c_runner", LEGACY / "retry.py")
runner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(runner)

PINS = json.loads((HERE / "pins.json").read_text())
RPC = "net-libs/rpcsvc-proto-1.4.4-r1"
NETKIT = "net-misc/netkit-bootparamd-0.17-r5"
BASE = "net-misc/rsync-bpc-3.1.3.0_p20250706"
TARGETS = [cpv for cpv in PINS if cpv != RPC]
CAPTURE = "d29b805ad21eea40e7f3c1336c2f95223a3a1e5c92b759075bb02efdf439fda3"


def prepare(inputs, out):
    import pyarrow.parquet as pq

    release = inputs / "rel-packages.parquet"
    runner.check(release, "5a1cf236ec31604aab5a8f4d89249a40b5620f6223e36fd30e1b3c2541c05c51")
    rows = pq.read_table(release, filters=[("cpv", "in", list(PINS))]).to_pylist()
    if sorted(row["cpv"] for row in rows) != sorted(PINS):
        raise ValueError("unexpected release rows")
    seed = out / "seed"
    dist = seed / "distfiles"
    dist.mkdir(parents=True)
    for name, digest in (runner.BUILD | {"capture.sh": CAPTURE}).items():
        src = HERE.parents[2] if name in ("collect.py", "ld-capture.py") else inputs
        runner.check(src / name, digest)
        shutil.copyfile(src / name, seed / name)
    tree = out / "tree"
    tree.mkdir()
    runner.check(inputs / "tree.tgz", "a7a45c78c6961a6fd90fae0e8f034ba3a60c0baaafbdd5ddaf88cd9af6ab6ce0")
    paths = ["profiles", "eclass", "licenses", "metadata/layout.conf", *(r["cp"] for r in rows)]
    subprocess.run(["tar", "-xzf", inputs / "tree.tgz", "--strip-components=1",
                    "--no-same-owner", "-C", tree, *(f"gentoo-{runner.TREE}/{p}" for p in paths)], check=True)
    base = next(r["dependencies"] for r in rows if r["cpv"] == BASE)
    (seed / "dependencies.json").write_text(base)
    runner.check(seed / "dependencies.json", runner.DEPENDENCIES)
    common = json.loads(base)
    evidence = {}
    for row in rows:
        cpv = row["cpv"]
        stage = inputs / "stage" / cpv
        recipe = stage / "recipe.json"
        pin = PINS[cpv]
        runner.check(recipe, pin["recipe"])
        item = json.loads(recipe.read_text())
        config, = item["configurations"]
        if row["tree_commit"] != runner.TREE or row["use"] != config["use"] or item["cpv"] != cpv:
            raise ValueError(f"release configuration mismatch for {cpv}")
        for path, digest in item["files"].items():
            if path.endswith("/Manifest"):
                full = stage / "tree" / path
                runner.check(full, digest)
                lines = full.read_bytes().splitlines(keepends=True)
                if (tree / path).read_bytes() != b"".join(line for line in lines if line.startswith(b"DIST ")):
                    raise ValueError(f"distfile list mismatch for {cpv}")
            else:
                runner.check(tree / path, digest)
        archive, = item["archives"]
        if archive["file"] != pin["archive"] or archive["sha256"] != pin["sha256"]:
            raise ValueError(cpv)
        src = stage / "build/distfiles" / archive["file"]
        runner.check(src, pin["sha256"])
        shutil.copyfile(src, dist / src.name)
        deps = json.loads(row["dependencies"])
        if any(d not in deps for d in common):
            raise ValueError(f"base dependency mismatch for {cpv}")
        evidence[cpv] = {k: row[k] for k in ("use", "cflags", "ldflags", "build_ok", "bfd_exit", "lld_exit")}
        evidence[cpv]["extra"] = [d for d in deps if d not in common]
    (out / "release.json").write_text(json.dumps(evidence, indent=2))
    shutil.copyfile(LEGACY / "vdb.py", seed / "vdb.py")
    return seed


def compile_script(original, cpv, mode):
    if cpv not in TARGETS:
        raise ValueError(cpv)
    if mode == "baseline":
        return original
    args = '"$flags" "$flags" "$flags"'
    if original.count(args) != 1:
        raise ValueError("unexpected pilot compile script")
    flag = PINS[cpv]["cflag"]
    original = original.replace(args, f'"$flags" "$flags {flag}" "$flags"')
    if cpv == NETKIT:
        # Upstream configure appends -O2 unless its DEBUG switch is set.
        hook = "echo 'export DEBUG=1' >> /etc/portage/bashrc\n"
        return original.replace("start=$(date", hook + "start=$(date")
    return original


def configure_script(original, cpv):
    if cpv != NETKIT:
        return original
    return original.replace("install -m755", (HERE / "rpc.sh").read_text() + "\ninstall -m755")


def run(inputs, out, targets, mode):
    seed = prepare(inputs, out)
    original = (seed / "compile.sh").read_text()
    configure = (seed / "configure.sh").read_text()
    release = json.loads((out / "release.json").read_text())
    failed = []
    base = inputs / "base.tar"
    runner.check(base, "856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843")
    with subprocess.Popen(["python3", seed / "filter.py", base], stdout=subprocess.PIPE) as proc:
        image = runner.docker("import", "-", stdin=proc.stdout, stdout=subprocess.PIPE,
                              text=True).stdout.strip()
    try:
        if proc.returncode:
            raise RuntimeError("base filtering failed")
        for cpv in targets:
            (seed / "packages").write_text(cpv + "\n")
            setup = configure_script(configure, cpv)
            (seed / "configure.sh").write_text(setup)
            script = compile_script(original, cpv, mode)
            # LegacyC names its two dialect checks gnu17 and baseline.
            dialect = "gnu17" if "-std=gnu17" in script else "baseline"
            (out / f"{dialect}.sh").write_text(script)
            runner.attempt(image, out, cpv, dialect)
            root = out / dialect / cpv.replace("/", "__")
            (out / f"{dialect}.sh").rename(root / "compile.sh")
            (root / "configure.sh").write_text(setup)
            try:
                print(cpv, verify_capture(root, PINS[cpv], release[cpv]["use"], mode), flush=True)
            except ValueError as error:
                print(cpv, mode, error, flush=True)
                failed.append(cpv)
    finally:
        runner.docker("image", "rm", image)
    if failed:
        raise SystemExit(f"failed verification: {failed}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--cpv", choices=TARGETS, action="append")
    parser.add_argument("--mode", choices=["baseline", "retry"], default="retry")
    args = parser.parse_args()
    if args.cpv and len(set(args.cpv)) != len(args.cpv):
        parser.error("duplicate CPV")
    args.out.mkdir()
    run(args.inputs, args.out, args.cpv or TARGETS, args.mode)
