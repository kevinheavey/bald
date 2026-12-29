"""Check Go compile captures, distinguishing temporary probes from final links."""
import hashlib
import json
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import check_capture

FLAGS = check_capture.DEFAULT
ARCHIVES = {
    "dev-db/rqlite-9.4.1": {
        "rqlite-9.4.1.tar.gz": "a1801d0709b46187573b655a3182021f92ceaae4a1c0a14b3f0c13aa7b642312",
        "rqlite-9.4.1-deps.tar.xz": "ffca0b75e06ffd0c2296f6775ec4a815184cd9d445b3ef7c2bf9035236a53304",
    },
    "dev-util/git-bug-0.12.0": {
        "git-bug-0.12.0.tar.gz": "d02f75b5ca4a6ab7d8cd0bf028cee8f090ccd7f07854b5edeb4953957b75e39a",
        "git-bug-0.12.0-vendor.tar.xz": "685013921de042792151d0c8d2bf395429a759871f1f6b9c74d0e1ce4da57f20",
    },
}


def check_settings(cpv, effective, release, commands):
    if sorted(effective["A"].split()) != sorted(ARCHIVES[cpv]):
        raise ValueError("wrong effective A")
    if (effective["CFLAGS"] != FLAGS or effective["CXXFLAGS"] != FLAGS
            or effective["LDFLAGS"] != release["ldflags"]
            or sorted(effective["USE"].split()) != sorted(release["use"].split())):
        raise ValueError("unexpected effective flags")
    compiled = False
    for line in commands:
        args = shlex.split(line)
        if "-c" not in args or args[-2:] != ["-O0", "-g"]:
            raise ValueError("overridden native flags")
        compiled |= any(arg.endswith(".c") for arg in args)
    if not compiled:
        raise ValueError("missing C compile evidence")


def final_link(cpv, record):
    prefix = f"/var/tmp/portage/{cpv}/temp/"
    return (record["mode"] == record["flavor"] == "bfd" and record["exit"] == 0
            and record["env"].get("EBUILD_PHASE") == "compile"
            and re.fullmatch(re.escape(prefix) + r"go-build\d+/b\d+/exe/a\.out", record["output"])
            and re.fullmatch("[a-f0-9]{64}", record.get("output_sha256", ""))
            and "-s" not in record["args"])


def inspect(root, record):
    count = 0
    missing = []
    assembly = []
    for item in record["inputs"]:
        if item["path"] not in record["args"] or not re.search(r"/go-link-\d+/\d+\.o$", item["path"]):
            continue
        digest = item["sha256"]
        if not re.fullmatch("[a-f0-9]{64}", digest):
            raise ValueError("invalid digest")
        blob = root / "store" / digest[:2] / (digest + ".zst")
        with tempfile.NamedTemporaryFile() as f:
            subprocess.run(["zstd", "-dc", blob], check=True, stdout=f)
            f.seek(0)
            if hashlib.file_digest(f, "sha256").hexdigest() != digest:
                raise ValueError("corrupt cgo input")
            sections = subprocess.check_output(["readelf", "-SW", f.name])
            if b".debug_info " in sections:
                # GNU as reports its version, without GCC optimization flags.
                info = subprocess.check_output(["readelf", "-wi", "-wN", "--dwarf-depth=1", f.name])
                if (info.count(b"DW_TAG_compile_unit") == 1
                        and re.search(rb"DW_AT_producer .*: GNU AS 2\.47\.0$", info, re.M)
                        and re.search(rb"DW_AT_name .*: gcc_amd64\.S$", info, re.M)):
                    assembly.append(item["path"])
                else:
                    check_capture.dwarf(f.name)
                    count += 1
            else:
                # The vendored SQLite file is entirely conditional. Report it
                # separately and never count it as a debug-bearing object.
                symbols = subprocess.check_output(["readelf", "-sW", f.name])
                if (b"FILE" not in symbols or b"sqlite3_opt_unlock_notify.c" not in symbols
                        or b"contains 2 entries" not in symbols):
                    raise ValueError(f"missing native DWARF: {item['path']}")
                missing.append(item["path"])
    if not count:
        raise ValueError("missing native DWARF")
    return dict(c_dwarf=count, assembly=assembly, missing_dwarf=missing, output=record["output"])


def verify(dest):
    root = dest / "corpus"
    recipe = json.loads((dest / "recipe.json").read_text())
    cpv = recipe["cpv"]
    if {a["file"]: a["sha256"] for a in recipe["archives"]} != ARCHIVES[cpv]:
        raise ValueError("archive digest mismatch")
    if json.loads((root / "records/installed.json").read_text())["target"] != cpv:
        raise ValueError("wrong installed target")
    if (root / "status").read_text().strip() != "0":
        raise ValueError("compile failed")
    effective = json.loads((root / "effective.json").read_text())
    release = json.loads((dest / "release.json").read_text())
    commands = (root / "cc.log").read_text().splitlines()
    check_settings(cpv, effective, release, commands)
    links = {}
    for path in (root / "records/links-bfd").glob("*.json"):
        record = json.loads(path.read_text())
        if final_link(cpv, record):
            links[path.name] = inspect(root, record)
    expected = Path(release["link"]["output"]).parts[-3:]
    if not any(Path(info["output"]).parts[-3:] == expected for info in links.values()):
        raise ValueError("missing final BFD link")
    print(cpv, effective["A"], FLAGS, len(commands), "compiler calls, native DWARF counts", links)


if __name__ == "__main__":
    verify(Path(sys.argv[1]))
