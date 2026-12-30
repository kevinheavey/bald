"""Check the compile evidence and layer without running any package output."""

from collections import Counter
import hashlib
import json
from pathlib import Path
import sys
import tarfile
import tempfile
from types import SimpleNamespace

from gtk_widgets import DEBUG, PINS, TARGETS, check, release, require

sys.path.insert(0, str(DEBUG.parent))
import check_capture as gate
import replay


# The base VDB records /lib64/libm.so.6 for sys-libs/glibc-2.43-r7.
# XSensors names the merged-usr path. Pin that file from the same base.tar.
LIBM_SHA256 = "939372cfd195c108af1d9e6ee916342de3351d23a2713d5a2ad79c8c9e10d309"


def settings(root, cpv):
    job = TARGETS[cpv]
    gate.metadata(root, cpv, dict(CFLAGS=gate.DEFAULT, CXXFLAGS=gate.DEFAULT, LDFLAGS=gate.LDFLAGS))
    effective = json.loads(gate.regular(root, "effective.json").read_bytes())
    installed = json.loads(gate.regular(root, "records/installed.json").read_bytes())
    require(effective["CHOST"] == "x86_64-pc-linux-gnu", "wrong CHOST")
    require(sorted(effective["USE"].split()) == sorted(job["use"].split()), "wrong USE")
    observed = {tuple(line.split()) for line in gate.regular(root, "archives").read_text().splitlines()}
    require(observed == {(job["file"],)} and effective["A"].split() == [job["file"]]
            and installed["target_distfiles"] == [job["file"]], "compile A mismatch")
    digest = gate.regular(root, "archive.sha256").read_text().split()
    require(digest == [job["sha256"], job["file"]], "guest distfile mismatch")
    return effective, installed


def providers(expected, packages):
    actual = {p["cpv"]: p for p in packages}
    for name, fields in expected.items():
        require(name in actual and release.identity(name, fields) == release.identity(name, actual[name]),
                f"wrong installed binary: {name}")


def libraries(seed, expected):
    # Verify the captured shared libraries against the exact binary payloads.
    directory = seed / "gpkg"
    present = {p.relative_to(directory).as_posix().removesuffix(".tar")
               for p in directory.glob("*/*.tar")}
    require(present == expected.keys(), "GPKG and provider lists differ")
    result = {}
    for name in expected:
        path = directory / (name + ".tar")
        with tarfile.open(check(path, PINS["binaries"][name])) as package:
            member, = [m for m in package if m.name.endswith("/image.tar.xz")]
            with tarfile.open(fileobj=package.extractfile(member), mode="r|xz") as image:
                for file in image:
                    if file.isfile() and file.name.startswith("image/usr/lib64/") and ".so" in file.name:
                        digest = hashlib.file_digest(image.extractfile(file), "sha256").hexdigest()
                        result[file.name.removeprefix("image")] = (name, digest)
    return result


def layer_inputs(record, installed, layer):
    owners = {}
    for item in record["inputs"]:
        path = item["path"]
        real = item.get("real", path)
        if not real.startswith("/usr/lib64/") or ".so" not in real:
            continue
        if real == "/usr/lib64/libm.so.6":
            require(item["sha256"] == LIBM_SHA256, f"wrong base libm: {path}")
        elif real in layer:
            owner, digest = layer[real]
            require(item["sha256"] == digest, f"unmatched library: {path}")
            require(installed.get(path, installed.get(real)) == owner, f"wrong library owner: {path}")
            owners[path] = owner
        else:
            require(path in installed and installed[path] not in PINS["binaries"],
                    f"unmatched library: {path}")
    return owners


def final_elf(root, link, objects):
    elf = gate.regular(root, "final.elf")
    require(replay.sha256(elf) == link["sha256"], "wrong final ELF")
    size, producers = gate.dwarf(elf)
    expected = [p for obj in link["direct"] for p in objects[obj["sha256"]]["producers"]]
    require(Counter(expected) == Counter(producers), "final producer mismatch")
    return dict(debug_info_bytes=size, producers=producers)


def verify(root, seed, cpv):
    effective, installed = settings(root, cpv)
    job = TARGETS[cpv]
    check(seed / "distfiles" / job["file"], job["sha256"])
    expected = json.loads(gate.regular(seed, "providers.json").read_bytes())
    providers(expected, installed["packages"])
    layer = libraries(seed, expected)
    links, excluded, cache, producers = [], {}, {}, {}
    with tempfile.TemporaryDirectory() as tmp:
        args = SimpleNamespace(scratch=Path(tmp), store=root / "store")
        for path in sorted((root / "records/links-bfd").glob("*.json")):
            raw = gate.regular(root, path.relative_to(root)).read_bytes()
            record = json.loads(raw)
            reason = gate.classify(record, cpv)
            if reason in ("configure probe", "relocatable"):
                excluded[path.name] = reason
                continue
            require(not reason and record["env"]["EBUILD_PHASE"] == "compile", "bad compile link")
            direct = gate.inspect_inputs(replay, args, record, cache, producers)
            owners = layer_inputs(record, installed["input_owners"], layer)
            primary = Path(record["output"]).name == job["output"]
            if primary:
                require("x11-libs/gtk+-3.24.52" in owners.values(), "missing GTK+ 3")
            links.append(dict(record=path.name, capture_sha256=hashlib.sha256(raw).hexdigest(),
                              output=record["output"], primary=primary, sha256=record["output_sha256"],
                              direct=direct, layer_owners=owners))
    primary = [link for link in links if link["primary"]]
    require(len(primary) == 1, "missing or duplicate primary output")
    # gate.dwarf checks each CU for enabled debug and the last -O option.
    for item in producers.values():
        for producer in item["producers"]:
            require("-g" in producer.split(), f"missing literal -g: {producer}")
    return dict(cpv=cpv, effective=effective, archive_sha256=job["sha256"], links=links,
                objects=producers, excluded=excluded, final=final_elf(root, primary[0], producers))


if __name__ == "__main__":
    root, seed = (Path(p).resolve(strict=True) for p in sys.argv[1:])
    print(json.dumps(verify(root, seed, (seed / "packages").read_text().strip()), indent=2))
