"""Prepare one sealed build input and run it offline on the release base."""
import argparse
import hashlib
import io
import json
from pathlib import Path
import subprocess
import tarfile

HERE = Path(__file__).resolve().parent
SOURCES = json.loads((HERE / "sources.json").read_text())
RELEASE = "https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/ccdc15369331c3f30017552b19ee2e2250848f6e"
BASE = "856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843"
# objects.parquet ranges in data/pack-00201.tar
SUITE = (12067840, 23972, "121f221aa381af931596c93db4281b6a4ea9644c3341dc2aaf9b285a4829cb26")
BLAS = (399550976, 76394, "a2763a96e79bc59b7e2332bbe97772493a25e8d3aa33e6028475bc5d18f75422")
DEPS = {
    "sci-libs/btf-1.2.6": SUITE,
    "sci-libs/ldl-2.2.6-r1": SUITE,
    "sci-libs/cgcode-1.0-r2": BLAS,
    "sci-mathematics/calc-2.13.0.1": None,
}


def checked(data, digest):
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"expected SHA256 {digest}")
    return data


def dependency(spec, cache, fetch):
    start, size, digest = spec
    path = cache / (digest + ".gpkg")
    if fetch and not path.exists():
        blob = subprocess.check_output([
            "curl", "-qfsSL", "--max-filesize", str(size), "-r", f"{start}-{start+size-1}",
            RELEASE + "/data/pack-00201.tar",
        ])
        if len(blob) != size:
            raise ValueError("incomplete dependency range")
        data = subprocess.check_output(["zstd", "-dc"], input=blob)
        cache.mkdir(parents=True, exist_ok=True)
        path.write_bytes(checked(data, digest))
    return checked(path.read_bytes(), digest)


def inputs(cpv, stage, cache, fetch=False):
    files = {name: checked((stage / cpv / name).read_bytes(), sha)
             for name, sha in SOURCES[cpv].items()}
    if DEPS[cpv]:
        files["dep.gpkg"] = dependency(DEPS[cpv], cache, fetch)
    files["build.sh"] = (HERE / "build.sh").read_bytes()
    files["bin/ld"] = (HERE.parents[2] / "ld-capture.py").read_bytes()
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w") as archive:
        for name, data in files.items():
            entry = tarfile.TarInfo(name)
            entry.size = len(data)
            archive.addfile(entry, io.BytesIO(data))
    return buf.getvalue()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cpv", choices=[*SOURCES, "all"])
    parser.add_argument("stage", type=Path)
    parser.add_argument("cache", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--fetch", action="store_true")
    mode.add_argument("--run", type=Path, metavar="NEW_DIR")
    args = parser.parse_args()
    cpvs = SOURCES if args.cpv == "all" else [args.cpv]
    jobs = {}
    for cpv in cpvs:
        payload = inputs(cpv, args.stage, args.cache, args.fetch)
        print(cpv, hashlib.sha256(payload).hexdigest(), flush=True)
        jobs[cpv] = payload
    if args.fetch:
        return
    base = args.cache / "base.tar"
    with base.open("rb") as stream:
        if hashlib.file_digest(stream, "sha256").hexdigest() != BASE:
            raise ValueError("wrong release base")
    args.run.mkdir()
    image = subprocess.check_output(["docker", "import", str(base)], text=True).strip()
    try:
        for cpv, payload in jobs.items():
            out = args.run / cpv
            out.mkdir(parents=True)
            with (out / "build.log").open("wb") as log, (out / "raw.tar").open("wb") as raw:
                subprocess.run([
                    "docker", "run", "--rm", "-i", "--network=none", "--cap-drop=ALL",
                    "--security-opt=no-new-privileges", "--pids-limit=256", "--memory=3g",
                    image, "/bin/bash", "-ec",
                    'mkdir /job; tar xf - -C /job; bash /job/build.sh "$1" >&2; tar cf - -C /corpus records store',
                    "mathdeps", cpv,
                ], input=payload, stdout=raw, stderr=log, check=True)
    finally:
        subprocess.run(["docker", "image", "rm", image], check=True)


if __name__ == "__main__":
    main()
