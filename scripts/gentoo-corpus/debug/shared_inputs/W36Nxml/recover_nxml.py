# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow==27.0.0", "pyelftools==0.33", "zstandard==0.26.0"]
# ///
"""Recover private net-libs/libnxml-0.18.6 evidence. See README.md."""

import argparse
import json
import os
import subprocess
import tarfile
import tempfile
from pathlib import Path

import nxml_inputs
import nxml_roles
import nxml_sources
import zstandard
from elftools.common.exceptions import ELFError


def write(out, name, data):
    raw = (json.dumps(data, indent=2, sort_keys=True) + "\n").encode()
    with (out / name).open("xb") as stream:
        stream.write(raw)
    return nxml_inputs.sha(raw)


def recover(cache, out, fetch=False):
    if out.exists() or out.is_symlink():
        raise ValueError(f"expected a new output directory: {out}")
    pins = nxml_inputs.prepare(cache, fetch)
    target, data, files, ebuild, source = nxml_sources.source(cache)
    release = nxml_roles.recover(cache, files, ebuild, nxml_sources.build_rules(files))
    # This is metadata from a numbered GPKG. Keep its true location and the
    # absent RESTRICT member, even though its saved environment declares "".
    recipe = {
        k: release["dependency"][k]
        for k in (
            "cpv",
            "flags",
            "location",
            "ebuild_sha256",
            "build_environment_sha256",
        )
    }
    recipe["archives"] = [source["archive"]]
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        stage = Path(tmp)
        evidence, members, comparison = nxml_sources.notices(cache, stage, target, data)
        release.update(
            review_required=True,
            pins=pins,
            source=source,
            members=members,
            comparison_only=comparison,
            base_recipes_sha256=write(stage, "base-recipes.json", [recipe]),
            evidence_sha256=write(stage, "evidence.json", evidence),
        )
        digest = write(stage, "release.json", release)
        stage.rename(out)
    return digest


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--fetch", action="store_true", help="fetch missing public files with curl")
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path, help="new private directory outside Git")
    args = parser.parse_args(argv)
    os.umask(0o077)
    try:
        print(recover(**vars(args)), " release.json")
    except (
        OSError,
        ValueError,
        KeyError,
        TypeError,
        EOFError,
        subprocess.SubprocessError,
        tarfile.TarError,
        ELFError,
        zstandard.ZstdError,
    ) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
