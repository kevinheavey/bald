"""Fetch public inputs separately from disposable offline compilation."""
import argparse
import hashlib
import io
import json
from pathlib import Path
import subprocess
import tarfile

HERE = Path(__file__).resolve().parent
LOCK = json.loads((HERE / "lock.json").read_text())
URL = "https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e/"
BASE = "856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843"
EXTRA = {
    "sci-libs/punc-1.5-r1": ("superlu-7.0.1.tar.gz", "a24fcbdf7efa455bf272f63e7bc4ddeced9bfcecb69ce6ddffd12360d43bed3c"),
    "dev-scheme/skribilo-0.10.0-r101": ("guile-lib-0.2.7.tar.gz", "e4ef3b845f121882c7c0cf04f81a1cb8fd360c6f64b56b868de5546214f904de"),
}


def checked(data, sha):
    if hashlib.sha256(data).hexdigest() != sha:
        raise ValueError(f"expected SHA256 {sha}")
    return data


def dependencies(root, cpv, fetch):
    files = {}
    curl = ["curl", "-qfsSL", "--retry", "2"]
    for dep, (pack, start, size, sha) in LOCK[cpv]["deps"].items():
        path = root / (dep.split("/")[1] + ".gpkg")
        if fetch and not path.exists():
            frame = subprocess.check_output(curl + [
                "--max-filesize", str(size), "-r", f"{start}-{start+size-1}", URL + pack])
            if len(frame) != size:
                raise ValueError(dep)
            data = subprocess.check_output(["zstd", "-dc"], input=frame)
            path.write_bytes(checked(data, sha))
        files[path.name] = checked(path.read_bytes(), sha)
    if cpv in EXTRA:
        name, sha = EXTRA[cpv]
        path = root / name
        if fetch and not path.exists():
            prefix = hashlib.blake2b(name.encode()).hexdigest()[:2]
            url = f"https://distfiles.gentoo.org/distfiles/{prefix}/{name}"
            path.write_bytes(checked(subprocess.check_output(curl + [url]), sha))
        files[name] = checked(path.read_bytes(), sha)
    return files


def inputs(root, cpv, fetch=False):
    spec = LOCK[cpv]
    stage = root / "stage" / cpv
    recipe = json.loads(checked((stage / "recipe.json").read_bytes(), spec["recipe"]))
    archive, = recipe["archives"]
    configuration, = [c for c in recipe["configurations"] if c["use"] == spec["use"]]
    if (recipe["cpv"] != cpv or archive["file"] != spec["A"]
            or archive["sha256"] != spec["sha256"]
            or [Path(f).name for f in configuration["files"]] != [spec["A"]]):
        raise ValueError("unexpected effective A")
    files = dependencies(root, cpv, fetch)
    for name, digest in recipe["files"].items():
        files["tree/" + name] = checked((stage / "tree" / name).read_bytes(), digest)
    name = "build/distfiles/" + spec["A"]
    files[name] = checked((stage / name).read_bytes(), archive["sha256"])
    files["build.sh"] = (HERE / "build.sh").read_bytes()
    files["verify.py"] = (HERE / "verify.py").read_bytes()
    files["bin/ld"] = (HERE.parents[2] / "ld-capture.py").read_bytes()
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w") as tar:
        for name, data in files.items():
            entry = tarfile.TarInfo(name)
            entry.size = len(data)
            tar.addfile(entry, io.BytesIO(data))
    return buf.getvalue()


def run(image, cpv, payload, out):
    out.mkdir(parents=True)
    with (out / "build.log").open("wb") as log, (out / "raw.tar").open("wb") as raw:
        result = subprocess.run([
            "docker", "run", "--rm", "-i", "--network=none", "--cap-drop=ALL",
            "--security-opt=no-new-privileges", "--pids-limit=256", "--memory=4g",
            image, "/bin/bash", "-ec",
            'mkdir /job; tar xf - -C /job; bash /job/build.sh "$@" >&2; tar cf - -C /corpus records store',
            "scientific", cpv, LOCK[cpv]["A"],
        ], input=payload, stdout=raw, stderr=log)
    print(cpv, result.returncode, out, flush=True)
    return result.returncode


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("cpv", choices=[*LOCK, "all"])
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--fetch", action="store_true")
    mode.add_argument("--run", type=Path)
    args = parser.parse_args()
    cpvs = LOCK if args.cpv == "all" else [args.cpv]
    if args.fetch:
        for cpv in cpvs:
            print(cpv, hashlib.sha256(inputs(args.root, cpv, True)).hexdigest())
        return
    base = args.root / "base.tar"
    with base.open("rb") as stream:
        if hashlib.file_digest(stream, "sha256").hexdigest() != BASE:
            raise ValueError("wrong base")
    args.run.mkdir()
    image = subprocess.check_output(["docker", "import", str(base)], text=True).strip()
    failed = False
    try:
        for cpv in cpvs:
            failed |= bool(run(image, cpv, inputs(args.root, cpv), args.run / cpv))
    finally:
        subprocess.run(["docker", "image", "rm", image], check=True)
    raise SystemExit(int(failed))


if __name__ == "__main__":
    main()
