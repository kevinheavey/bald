#!/usr/bin/env python3
"""Prepare or run the LegacyC debug experiment from pinned local inputs."""
import argparse
import hashlib
import json
import shutil
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
PACKAGES = json.loads((HERE / "packages.json").read_text())
TREE = "57dec8dc002a965c647f8d7acd4ffb459e7a31fc"
DEPENDENCIES = "d19533b53608db66dacc78f696a399fa64a19fe5194e0d97059c4ceb936fe68f"
VOICE = "media-sound/cvoicecontrol-0.9_alpha-r2"
BASELINE = "-O0 -g -pipe"
BUILD = {
    "configure.sh": "389ed4c2d5223bbc7ecd2a205ccd4aad78db23eb88008c315c3899ef4cbeab90",
    "capture.sh": "30e55b8f9265f1e0aa2eed974c5f679c5cb0aafe40bbe1ecf3819d67df206b9d",
    "compile.sh": "17de6068b048797e8996bcba560f26866984bfd0513fe49a6577ee1b0e0c6d62",
    "filter.py": "b1dbc26c24ffd8f6348fe1bb7ec96617b81b3ed56944912fda7e050a1970d92f",
    "collect.py": "ac1c5f2dad9465950607204cf31451ed28a09c71c94a3ec8ed239376d4ff7139",
    "ld-capture.py": "cfff45c7fbd6406a2979b41e3e7947a31aa6a59b5c5632da4a81710b60702f80",
}


def check(path, expected):
    with path.open("rb") as stream:
        if hashlib.file_digest(stream, "sha256").hexdigest() != expected:
            raise ValueError(f"SHA-256 mismatch for {path}")


def prepare(inputs, out, targets):
    import pyarrow.parquet as pq

    release = inputs / "rel-packages.parquet"
    check(release, "5a1cf236ec31604aab5a8f4d89249a40b5620f6223e36fd30e1b3c2541c05c51")
    rows = pq.read_table(release, filters=[("cpv", "in", targets)]).to_pylist()
    if sorted(row["cpv"] for row in rows) != sorted(targets):
        raise ValueError("expected one release row per target")
    seed = out / "seed"
    dist = seed / "distfiles"
    dist.mkdir(parents=True)
    for name, digest in BUILD.items():
        src = HERE.parents[2] if name in ("collect.py", "ld-capture.py") else inputs
        check(src / name, digest)
        shutil.copyfile(src / name, seed / name)
    tree = out / "tree"
    tree.mkdir()
    check(inputs / "tree.tgz", "a7a45c78c6961a6fd90fae0e8f034ba3a60c0baaafbdd5ddaf88cd9af6ab6ce0")
    paths = ["profiles", "eclass", "licenses", "metadata/layout.conf", *(r["cp"] for r in rows)]
    subprocess.run(["tar", "-xzf", inputs / "tree.tgz", "--strip-components=1",
                    "--no-same-owner", "-C", tree, *(f"gentoo-{TREE}/{p}" for p in paths)], check=True)
    evidence = []
    for row in rows:
        cpv = row["cpv"]
        stage = inputs / "stage" / cpv
        recipe = stage / "recipe.json"
        check(recipe, PACKAGES[cpv])
        item = json.loads(recipe.read_text())
        config, = item["configurations"]
        if row["tree_commit"] != TREE or row["use"] != config["use"] or item["cpv"] != cpv:
            raise ValueError(f"release configuration mismatch for {cpv}")
        if hashlib.sha256(row["dependencies"].encode()).hexdigest() != DEPENDENCIES:
            raise ValueError(f"dependency mismatch for {cpv}")
        for path, digest in item["files"].items():
            if path.endswith("/Manifest"):
                # Git uses thin Manifests. Keep its bytes for the shard recipe.
                full = stage / "tree" / path
                check(full, digest)
                lines = full.read_bytes().splitlines(keepends=True)
                thin = (tree / path).read_bytes()
                if thin != b"".join(line for line in lines if line.startswith(b"DIST ")):
                    raise ValueError(f"distfile list mismatch for {cpv}")
                item["source_manifest_sha256"] = digest
                item["files"][path] = hashlib.sha256(thin).hexdigest()
            else:
                check(tree / path, digest)
        for archive in item["archives"]:
            src = stage / "build/distfiles" / archive["file"]
            check(src, archive["sha256"])
            shutil.copyfile(src, dist / src.name)
        item["dependencies_sha256"] = DEPENDENCIES
        item["release"] = {k: row[k] for k in ("cflags", "ldflags", "build_ok", "bfd_exit", "lld_exit")}
        item["baseline"] = BASELINE
        item["retry_cflags"] = BASELINE + " -std=gnu17"
        if cpv == VOICE:
            item["accessor_patch_sha256"] = hashlib.sha256(
                (HERE / "cvoicecontrol-getcurx.patch").read_bytes()).hexdigest()
        evidence.append(item)
    (out / "inputs.json").write_text(json.dumps(evidence, indent=2))
    (seed / "dependencies.json").write_text(rows[0]["dependencies"])
    (seed / "packages").write_text("".join(cpv + "\n" for cpv in targets))
    return seed


def compile_script(original, mode):
    # The pinned script writes COMMON_FLAGS, CFLAGS, CXXFLAGS in this order.
    if mode == "baseline":
        return original
    if mode == "accessor":
        patch = (HERE / "cvoicecontrol-getcurx.patch").read_text()
        install = f"""test "$cpv" = {VOICE}
echo "Applying explicit LegacyC ncurses getcurx patch for $cpv"
dir=/etc/portage/patches/$cpv
mkdir -p "$dir"
cat > "$dir/legacyc-getcurx.patch" <<'PATCH'
{patch}PATCH
"""
        return compile_script(original, "gnu17").replace("start=$(date", install + "start=$(date")
    if mode != "gnu17":
        raise ValueError(mode)
    args = '"$flags" "$flags" "$flags"'
    if original.count(args) != 1:
        raise ValueError("unexpected compile script")
    return original.replace(args, '"$flags" "$flags -std=gnu17" "$flags"')


def verify_flags(effective, mode):
    flags = effective["CFLAGS"].split()
    required = BASELINE.split()
    standards = [f for f in flags if f.startswith("-std=")]
    if (not set(required) <= set(flags)
            or [f for f in flags if f.startswith("-O")] != ["-O0"]
            or "-g0" in flags or "-fpermissive" in flags
            or standards != ([] if mode == "baseline" else ["-std=gnu17"])):
        raise ValueError(f"unexpected CFLAGS {flags}")


def docker(*args, **kwargs):
    return subprocess.run(["docker", *args], check=True, **kwargs)


def attempt(image, out, cpv, mode):
    dest = out / mode / cpv.replace("/", "__")
    dest.parent.mkdir(exist_ok=True)
    cid = docker("create", "--network=none", "--hostname=corpus", "--pids-limit=512",
                 image, "/bin/bash", "-lc", "sleep 3600", stdout=subprocess.PIPE,
                 text=True).stdout.strip()
    try:
        docker("start", cid, stdout=subprocess.DEVNULL)
        docker("exec", cid, "mkdir", "-p", "/var/db/repos/gentoo")
        docker("cp", str(out / "tree") + "/.", cid + ":/var/db/repos/gentoo/")
        docker("cp", out / "seed", cid + ":/seed")
        docker("cp", out / f"{mode}.sh", cid + ":/seed/compile.sh")
        with Path(str(dest) + ".log").open("wb") as log:
            opts = dict(stdout=log, stderr=subprocess.STDOUT)
            docker("exec", cid, "/bin/bash", "-lec",
                   "chmod -R a+rX /var/db/repos/gentoo; bash /seed/configure.sh; "
                   "python3 /seed/vdb.py", **opts)
            result = subprocess.run(["docker", "exec", cid, "/bin/bash", "-lc",
                                     'bash /seed/capture.sh "$1"', "bash", cpv],
                                    timeout=900, **opts)
        docker("cp", cid + ":/corpus", dest)
        status = int((dest / "status").read_text())
        if status != result.returncode:
            raise RuntimeError(f"{cpv}: capture failed outside compile")
        if status == 0:
            effective = json.loads((dest / "effective.json").read_text())
            verify_flags(effective, mode)
        print(cpv, mode, status, flush=True)
        return status
    finally:
        docker("rm", "-f", cid, stdout=subprocess.DEVNULL)


def run(inputs, out, targets, modes):
    seed = prepare(inputs, out, targets)
    shutil.copyfile(HERE / "vdb.py", seed / "vdb.py")
    for mode in modes or ["baseline", "gnu17", "accessor"]:
        script = compile_script((seed / "compile.sh").read_text(), mode)
        (out / f"{mode}.sh").write_text(script)
    if not modes:
        return
    base = inputs / "base.tar"
    check(base, "856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843")
    with subprocess.Popen(["python3", seed / "filter.py", base], stdout=subprocess.PIPE) as proc:
        image = docker("import", "-", stdin=proc.stdout, stdout=subprocess.PIPE,
                       text=True).stdout.strip()
    failed = []
    try:
        if proc.returncode:
            raise RuntimeError("base filtering failed")
        for cpv in targets:
            attempts = [m for m in modes if m != "accessor" or cpv == VOICE]
            for mode in attempts:
                status = attempt(image, out, cpv, mode)
                if status and mode == attempts[-1]:
                    failed.append(cpv)
    finally:
        docker("image", "rm", image)
    if failed:
        raise SystemExit(f"compile failures: {failed}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--cpv", choices=PACKAGES, action="append")
    parser.add_argument("--mode", choices=["prepare", "baseline", "gnu17", "accessor", "compare"],
                        default="prepare")
    args = parser.parse_args()
    if args.mode == "accessor" and args.cpv != [VOICE]:
        parser.error(f"accessor requires --cpv {VOICE}")
    modes = {"prepare": [], "compare": ["baseline", "gnu17", "accessor"]}.get(args.mode, [args.mode])
    args.out.mkdir()
    run(args.inputs, args.out, args.cpv or list(PACKAGES), modes)


if __name__ == "__main__":
    main()
