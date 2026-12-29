"""Screen candidate links and their package inputs, excluding probes."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

LOCK = json.loads(Path(__file__).with_name("inputs.json").read_text())
OUTPUTS = {
    "freeverb3": r"libfreeverb3[^/]*\.so\.[0-9.]+",
    "smpeg2": r"libsmpeg[^/]*\.so\.[0-9.]+",
    "jack-audio-connection-kit": r"jackd",
    "jack_capture": "jack_capture",
    "moc": "mocp",
    "ncmpcpp": "ncmpcpp",
}


def settings(recipe, effective, archives):
    expected = [Path(f).name for f in recipe["files"]]
    if sorted(archives.split()) != sorted(expected) or effective["A"].split() != archives.split():
        raise ValueError("unexpected A")
    if effective["CHOST"] != "x86_64-pc-linux-gnu":
        raise ValueError("unexpected CHOST")
    if set(effective["USE"].split()) != set(recipe["use"].split()):
        raise ValueError("unexpected USE")
    for key in ("CFLAGS", "CXXFLAGS"):
        if effective[key] != "-O0 -g -pipe":
            raise ValueError(f"unexpected {key}: {effective[key]}")
    if effective["LDFLAGS"] != (recipe["ldflags"] or "-Wl,-O1 -Wl,--as-needed -Wl,-z,pack-relative-relocs"):
        raise ValueError("unexpected LDFLAGS")


def producers(dump):
    lines = [s.split("DW_AT_producer", 1)[1].strip() for s in dump.splitlines()
             if "DW_AT_producer" in s]
    if not lines:
        raise ValueError("missing DWARF producer")
    for line in lines:
        flags = line.split()
        if "-g" not in flags or {f for f in flags if f.startswith("-O")} != {"-O0"}:
            raise ValueError(f"unexpected producer {line}")
    return lines


# The release disables clock, outputs, taglib and visualizer. These translation
# units have zero-sized .text, .data and .bss and no .debug_info.
EMPTY_CPP = {
    "screens/clock.o": "d448269f8d51087797c4b9bf10bebc0dd90c400c692dea7328bf4b4e9b75f6b3",
    "screens/outputs.o": "4c2d1ea468f7d193b4532db6d6285168b5e92ef937beac1e90634ede6d2922a2",
    "screens/tag_editor.o": "8c642770f67bc1df67b8c863fad8f5f63fded01ee307a3e13a7ae4e03416fb94",
    "screens/tiny_tag_editor.o": "2d6a156784ea8f3476c7b0abe2f947bedc4ef36a06c7370895c16b0fcee7fa77",
    "screens/visualizer.o": "0d7168d7c2a424a9c6615199ea024b4db35e7ff4448b21d0cef8e25d7e5c2a6d",
    "tags.o": "da94f8d31a8f7879d1488a0784f74d39e653c22151e8067960a412f8e04c5939",
}


def empty_input(cpv, name, digest):
    if cpv == "media-sound/ncmpcpp-0.10.1-r1":
        return name in EMPTY_CPP and EMPTY_CPP[name] == digest
    return (cpv == "media-libs/smpeg2-2.0.0-r4" and
            name in {".libs/mmxflags_asm.o", ".libs/mmxidct_asm.o"} and
            digest == "d3810d7d99d615d619ae3a56e4d023dde070df6a27f672bae6de83f5c0fdfa7a")


def inspect(raw, digest, archive, empty=False):
    if not re.fullmatch("[0-9a-f]{64}", digest):
        raise ValueError("invalid object hash")
    blob = raw / "store" / digest[:2] / (digest + ".zst")
    with tempfile.NamedTemporaryFile() as obj:
        subprocess.run(["zstd", "-dc", blob], check=True, stdout=obj)
        obj.seek(0)
        if hashlib.file_digest(obj, "sha256").hexdigest() != digest:
            raise ValueError(f"corrupt object {digest}")
        if empty:
            return []
        obj.seek(0)
        if archive and obj.read(8) != b"!<arch>\n":
            raise ValueError("expected regular archive")
        dump = subprocess.check_output(["readelf", "-wiN", obj.name], errors="replace")
        if archive:
            members = subprocess.check_output(["ar", "t", obj.name], errors="replace").splitlines()
            sections = dump.split("File: " + obj.name + "(")[1:]
            if not members or len(members) != len(sections):
                raise ValueError("missing archive member")
            return [dict(member=name, producers=producers(section))
                    for name, section in zip(members, sections)]
        return producers(dump)


def verify(root):
    raw = root / "raw"
    if (raw / "status").read_text().strip() != "0":
        raise ValueError("compile failed")
    cpv = root.name.replace("__", "/")
    recipe = LOCK["packages"][cpv]
    settings(recipe, json.loads((raw / "effective.json").read_text()), (raw / "archives").read_text())
    installed = json.loads((raw / "records/installed.json").read_text())
    packages = {p["cpv"]: p for p in installed["packages"]}
    for name in recipe["dependencies"]:
        dep = LOCK["objects"][name]
        if (packages[name]["BINPKGMD5"] != dep["md5"] or
                set(packages[name]["USE"].split()) != set(dep["use"].split())):
            raise ValueError(f"wrong dependency {name}")
    pattern = OUTPUTS[Path(recipe["ebuild"]).parent.name]
    outputs = {}
    objects = set()
    for path in (raw / "records/links-bfd").glob("*.json"):
        record = json.loads(path.read_text())
        target = Path(record["output"]).name
        jack_link = pattern == "jackd" and record["output"].startswith(".libs/")
        if record["exit"] or not (jack_link or re.fullmatch(pattern, target)):
            continue
        if not re.fullmatch("[0-9a-f]{64}", record.get("output_sha256", "")):
            raise ValueError("missing output digest")
        outputs[target] = record["output_sha256"]
        count = 0
        for item in record["inputs"]:
            obj = Path(item["path"])
            if obj.suffix in (".o", ".a") and (not obj.is_absolute() or str(obj).startswith("/var/tmp/portage/" + cpv + "/")):
                objects.add((item["sha256"], str(obj)))
                count += 1
        if not count:
            raise ValueError(f"no package inputs for {target}")
    if pattern == "jackd" and not {"jackd", "libjack.so.0.0.28", "libjackserver.so.0.0.28",
                                   "jack_evmon"}.issubset(outputs):
        raise ValueError("incomplete JACK capture")
    if not outputs or not objects:
        raise ValueError(f"missing primary link or package inputs: {outputs}")
    evidence = []
    skipped = []
    for digest, name in sorted(objects):
        try:
            empty = empty_input(cpv, name, digest)
            dwarf = inspect(raw, digest, name.endswith(".a"), empty)
            if empty:
                skipped.append(dict(name=name, sha256=digest))
            else:
                evidence.append(dict(name=name, sha256=digest, dwarf=dwarf))
        except ValueError as error:
            raise ValueError(f"{name}: {error}") from error
    if not evidence:
        raise ValueError("no producer evidence")
    report = dict(outputs=outputs, objects=evidence, without_producer=skipped)
    (root / "evidence.json").write_text(json.dumps(report, indent=2))
    print(cpv, sorted(outputs), len(evidence), "verified package inputs",
          len(skipped), "empty inputs without producers", recipe["files"])


if __name__ == "__main__":
    for folder in sys.argv[1:]:
        verify(Path(folder))
