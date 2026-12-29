"""Stage verified Mail inputs with the existing per-package pilot stager."""
import argparse
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
LOCK = json.loads((HERE / "inputs.json").read_text())
RELEASE = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
EXTRA = {
    "mail-filter/exim-geoip-0.1-r1": (
        "exim.tar.xz",
        "https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/resolve/"
        "d816a027f196fc4fa25e17e3fa50815deac0e394/distfiles/4b/exim-4.100.2.tar.xz",
        "04c9958bf15e7e3d518fb55f8b343cba4789447212bc699a9be2b1d11c1016f6"),
    "net-mail/asmail-2.1-r4": (
        "proto", "https://www.x.org/releases/individual/proto/xorgproto-2025.1.tar.xz",
        "56898c716c0578df8a2d828c9c3e5c528277705c0484381a81960fe1a67668e8"),
}


def stager():
    # Private instance so the Audio command and tests keep their own pins.
    spec = importlib.util.spec_from_file_location("pilot_stage", HERE.parent / "Audio/retry.py")
    stage = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(stage)
    stage.LOCK = LOCK
    stage.RELEASE = stage.ROOT + RELEASE + "/"
    stage.SHARD = stage.RELEASE + "gentoo-debug/recovery-20261230/w001/part-01/"
    stage.SUMS = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
    return stage


def prepare(cache, out, targets):
    stage = stager()
    online = out is None
    stage.prepare(cache, out, targets, online)
    for cpv in targets:
        if cpv in EXTRA:
            name, url, digest = EXTRA[cpv]
            path = stage.obtain(cache / name, url, digest, online)
            if out:
                shutil.copy(path, out / cpv.replace("/", "__"))
    if online:
        pins = json.loads((cache / "provenance.json").read_text())
        base = cache / "base.tar"
        if not base.exists():
            pack = "data/pack-00004.tar"
            src = stage.obtain(cache / Path(pack).name, stage.RELEASE + pack,
                               pins["release_files"][pack], True)
            tmp = cache / "base.part"
            with tmp.open("wb") as dest, subprocess.Popen(
                ["tar", "xOf", src, pins["base_tar_sha256"] + ".zst"], stdout=subprocess.PIPE
            ) as tar:
                subprocess.run(["zstd", "-dc", "--long=27"], stdin=tar.stdout,
                               stdout=dest, check=True)
                if tar.wait():
                    raise ValueError("base extraction failed")
            stage.check(tmp, pins["base_tar_sha256"])
            tmp.replace(base)
        stage.check(base, pins["base_tar_sha256"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("cpv", nargs="*")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--fetch", action="store_true")
    mode.add_argument("--stage", type=Path)
    args = parser.parse_args()
    targets = args.cpv or list(LOCK["packages"])
    if len(set(targets)) != len(targets) or set(targets) - LOCK["packages"].keys():
        parser.error("expected distinct exact Mail CPVs")
    prepare(args.cache, args.stage, targets)
