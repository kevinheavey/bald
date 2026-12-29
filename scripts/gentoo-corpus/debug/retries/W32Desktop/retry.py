"""Reuse the Audio binary staging protocol with the Desktop lock and pilot."""
import argparse
import importlib.util
import json
import shutil
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("audio", HERE.parent / "Audio/retry.py")
audio = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audio)
audio.RELEASE = audio.ROOT + "74401795299e7be1654b8dd0f72a8b41ab0f639e/"
audio.SHARD = audio.RELEASE + "gentoo-debug/recovery-20261230/w001/part-01/"
audio.SUMS = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
LOCK = json.loads((HERE / "inputs.json").read_text())
PROTO = "xorgproto-2025.1.tar.xz"
PROTO_HASH = "56898c716c0578df8a2d828c9c3e5c528277705c0484381a81960fe1a67668e8"


def fetch_base(cache):
    # objects.parquet stores this object immediately after the tar header.
    base = cache / "base.tar"
    if not base.exists():
        compressed = cache / "base.zst"
        audio.download(compressed, audio.RELEASE + "data/pack-00004.tar",
                       "--range", "512-492624921", "--max-filesize", "492624410")
        tmp = cache / "base.part"
        with tmp.open("wb") as dest:
            subprocess.run(["zstd", "-dc", "--long=27", compressed], stdout=dest, check=True)
        audio.check(tmp, json.loads((cache / "provenance.json").read_text())["base_tar_sha256"])
        tmp.replace(base)
        compressed.unlink()
    audio.check(base, json.loads((cache / "provenance.json").read_text())["base_tar_sha256"])


def prepare(cache, out, targets):
    online = out is None
    cache.mkdir(parents=True, exist_ok=True)
    headers = audio.obtain(cache / PROTO, "https://www.x.org/releases/individual/proto/" + PROTO,
                           PROTO_HASH, online)
    audio.LOCK = LOCK
    audio.prepare(cache, out, targets, online)
    if online:
        fetch_base(cache)
    for cpv in targets:
        recipe = LOCK["packages"][cpv]
        variants = {name: audio.binary(cache, obj, online)
                    for name, obj in recipe.get("variants", {}).items()}
        if online:
            continue
        seed = out / cpv.replace("/", "__")
        shutil.copy(headers, seed)
        (seed / "package.use").write_text(recipe["package_use"])
        plan = seed / "retry.json"
        data = json.loads(plan.read_text())
        for name, path in variants.items():
            shutil.copy(path, seed / "binpkgs" / (name + ".gpkg.tar"))
            data["objects"][name] = recipe["variants"][name]
        plan.write_text(json.dumps(data, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("targets", nargs="*")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--fetch", action="store_true")
    mode.add_argument("--stage", type=Path)
    args = parser.parse_args()
    targets = args.targets or list(LOCK["packages"])
    if set(targets) - LOCK["packages"].keys() or len(set(targets)) != len(targets):
        parser.error("expected distinct exact Desktop CPVs")
    prepare(args.cache, args.stage, targets)
