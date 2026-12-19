"""Portable artifact snapshots for the static GNU library survey.

The inventory describes every object, including unselected archive members.
Only bald-validate decides if an image agrees with the requested link.
"""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
import subprocess
import tempfile
import threading
from pathlib import Path

from elf_facts import Elf, PT, STB, STT, STV, flag_string, section_type
from script_support import load_script, save_json, sha256_file
from static_elf_verification import require, section


# Pin the denominator, independently of the cases the driver manages to run.
VERSION = 1
CASES = {f"{library}/{edit}/{i}": archive
         for library, archive in (("zlib", "libz.a"), ("brotli", "libbrotlicommon.a"))
         for edit, count in (("cold", 1), ("byte", 3), ("selection", 4))
         for i in range(count)}
# On an unfamiliar host run in survey mode. A replay also requires every case
# that passed in the original capture. --require-all makes every row required.
BASELINE = {"zlib/selection/1", "zlib/selection/3"}


def inventory(data):
    """Retain section identities, all flags and symbol policies even after a rejection."""
    elf = Elf(data)
    sections = []
    symbols = Counter()
    for s in elf.sections:
        if s["type"] in (2, 11):
            for sym in elf.symbols(s):
                policy = (STB.get(sym["bind"], sym["bind"]), STT.get(sym["type"], sym["type"]),
                          STV.get(sym["vis"], sym["vis"]), elf.section_name(sym["shndx"]))
                symbols[" ".join(map(str, policy))] += 1
        row = dict(s, type=section_type(s["type"]), flags=flag_string(s["flags"]))
        if s["type"] in (4, 9):
            row["relocations"] = Counter(kind for _, kind, _, _ in elf.relocations(s))
        sections.append(row)
    segments = [dict(p, kind=PT.get(p["type"], p["type"])) for p in elf.segments]
    return dict(machine=elf.machine, type=elf.type, entry=elf.entry, sections=sections,
                symbol_policies=symbols, segments=segments)


def archive_inventory(data):
    # Reuse the Wild shim's ar reader, which preserves duplicate member names.
    require(data.startswith(b"!<arch>\n"), "survey requires an ordinary archive")
    members = load_script("wild-testsuite-linker.py").archive_members(data)
    rows = []
    for name, spans in members.items():
        for start, end in spans:
            body = data[start:end]
            rows.append(dict(name=name.decode(errors="replace"), data_offset=start,
                             sha256=hashlib.sha256(body).hexdigest(), **inventory(body)))
    return sorted(rows, key=lambda member: member["data_offset"])


def artifacts(case):
    return ["entry.o", "probe.o", CASES[case], "out"]


def history(case):
    """Relative paths to earlier stages only. The validator checks the chain."""
    _, edit, stage = case.split("/")
    if edit != "selection":
        return ""
    *inputs, image = artifacts(case)
    return "".join("\t".join(f"../{i}/{name}" for name in [image, *inputs]) + "\n" for i in range(int(stage)))


def cold_damage(directory, case, elf):
    """Damage the active library's code and the probe's call to it independently."""
    target = "adler32" if case.startswith("zlib/") else "BrotliGetTransforms"
    obj = Elf((directory / "probe.o").read_bytes())
    symbols = obj.symbols(section(obj, ".symtab"))
    field, = [offset for offset, kind, sym, addend in obj.relocations(section(obj, ".rela.text.probe"))
              if kind == 4 and addend == -4 and symbols[sym]["name"] == target]
    def file_offset(name):
        symbol, = [s for s in elf.symbols(section(elf, ".symtab")) if s["name"] == name]
        text = elf.sections[symbol["shndx"]]
        return text["offset"] + symbol["value"] - text["addr"]

    yield file_offset(target), "unrelocated byte"
    yield file_offset("probe") + field, f"relocation type 4 at {field:#x}"


def retired_damage(directory, elf):
    """Target the lookup byte used in stage 0 and still present after retirement."""
    prior = Elf((directory.parent / "0" / "out").read_bytes())
    table, = [s for s in prior.symbols(section(prior, ".symtab")) if s["name"] == "_kBrotliContextLookupTable"]
    before = prior.sections[table["shndx"]]
    after = section(elf, before["name"])
    start = table["value"] - before["addr"]
    end = start + table["size"]
    require(before["addr"] == after["addr"] and 0 <= start < start + 89 < end <= after["size"] and
            prior.body(before)[start:end] == elf.body(after)[start:end], "expected retired Brotli lookup table")
    yield after["offset"] + start + 89, "unexplained bytes in"


def controls(validator, directory, case, flags):
    original = (directory / "out").read_bytes()
    elf = Elf(original)
    if "/cold/" in case:
        mutations = cold_damage(directory, case, elf)
    elif case == "brotli/selection/1":
        mutations = retired_damage(directory, elf)
    else:
        return
    with tempfile.TemporaryDirectory() as temporary:
        damaged = Path(temporary) / "damaged"
        for offset, reason in mutations:
            changed = bytearray(original)
            changed[offset] ^= 1
            damaged.write_bytes(changed)
            run = subprocess.run([validator, *flags, "--gc-sections", damaged, *artifacts(case)[:-1]],
                                 cwd=directory, capture_output=True, text=True, timeout=30)
            require(run.returncode == 1 and run.stderr.startswith("contradiction:") and reason in run.stderr,
                    f"{case}: expected contradiction for {reason}: {run.stdout}{run.stderr}")
            print(f"Rust control {case}: {run.stderr.strip()}")


def check(validator, directory, case, require_all):
    # Derive the profile and arguments locally. Never execute commands from a capture.
    entry, probe, library, image = artifacts(case)
    flags = [] if "/cold/" in case else ["--replaced"]
    if history(case):
        flags.extend(["--history", "history.tsv"])
    run = subprocess.run([validator, *flags, "--gc-sections", image, entry, probe, library],
                         cwd=directory, capture_output=True, text=True, timeout=30)
    require((run.returncode == 0 and run.stdout.startswith("verified ")) or
            (run.returncode == 2 and run.stderr.startswith("unsupported:")),
            f"{case}: validator exit {run.returncode}: {run.stdout}{run.stderr}")
    message = (run.stderr if run.returncode else run.stdout).strip()
    print(f"Rust survey {case}: {message}")
    if not run.returncode and require_all:
        controls(validator, directory, case, flags)
    return dict(status="verified" if run.returncode == 0 else "unsupported", message=message)


def summary(rows, required):
    require(set(rows) == set(CASES), "incomplete library survey")
    hits = {case for case, row in rows.items() if row["status"] == "verified"}
    print(f"Rust library survey v{VERSION}: {len(hits)}/{len(CASES)} verified, "
          f"{len(CASES) - len(hits)} unsupported")
    if BASELINE - hits:
        print("Previous baseline cases unsupported:", sorted(BASELINE - hits))
    require(not (required - hits), f"required library cases unsupported: {sorted(required - hits)}")


class Survey:
    def __init__(self, validator, capture, cc, linker, require_all):
        self.validator = validator
        self.require_all = require_all
        self.capture = capture
        self.rows = {}
        self.compiler = subprocess.check_output([cc, "--version"], text=True).splitlines()[0]
        self.linker = sha256_file(linker)
        self.libraries = {}
        self._lock = threading.Lock()
        capture.mkdir(parents=True, exist_ok=False)

    def link(self, work, command, env, api, edit, stage):
        """Freeze one set of operands and its result before the next edit."""
        library = "zlib" if api == "adler32" else "brotli"
        case = f"{library}/{edit}/{stage}"
        with self._lock:
            require(case in CASES and case not in self.rows, f"unexpected or duplicate case: {case}")
        inputs = [work / path for path in command[-3:]]
        names = artifacts(case)
        archive = inputs[-1]
        dest = self.capture / case
        dest.mkdir(parents=True)
        hashes = {}
        for src, name in zip(inputs, names):
            (dest / name).write_bytes(src.read_bytes())
            hashes[name] = sha256_file(dest / name)
        with self._lock:
            if library not in self.libraries:
                self.libraries[library] = hashes[CASES[case]]
                print(f"{library}: {self.compiler}, {archive} sha256={self.libraries[library]}")
            expected_lib = self.libraries[library]
        require(hashes[CASES[case]] == expected_lib, f"{case}: installed archive changed")
        linked = subprocess.run(command, cwd=work, env=env, capture_output=True, text=True, check=True, timeout=30)
        for src, name in zip(inputs, names):
            require(sha256_file(src) == hashes[name], f"{case}: {src} changed during link")
        (dest / "out").write_bytes((work / "out").read_bytes())
        hashes["out"] = sha256_file(dest / "out")
        save_json(dest / "inventory.json", {
            name: (archive_inventory if name.endswith(".a") else inventory)((dest / name).read_bytes())
            for name in names
        })
        if history(case):
            (dest / "history.tsv").write_text(history(case))
        result = check(self.validator, dest, case, self.require_all)
        route = next((r for r in ("patch", "replace", "null") if f"bald: {r}-link:" in linked.stderr), "full")
        with self._lock:
            self.rows[case] = dict(result, cwd=str(work), argv=list(map(str, command)), route=route, sha256=hashes,
                                   environment={k: env[k] for k in ("BALD_CACHE", "BALD_INTERNAL_REPLACE_SPACING")})
        return linked

    def finish(self):
        ordered = {case: self.rows[case] for case in CASES if case in self.rows}
        ordered.update({case: row for case, row in self.rows.items() if case not in ordered})
        save_json(self.capture / "manifest.json", dict(version=VERSION, compiler=self.compiler,
                  linker_sha256=self.linker, validator_sha256=sha256_file(self.validator), cases=ordered))
        summary(ordered, set(CASES) if self.require_all else set())


def replay(directory, validator, require_all=False):
    """Revalidate all frozen artifacts after relocation. No linker or SDK required."""
    data = json.loads((directory / "manifest.json").read_text())
    require(data["version"] == VERSION, "unknown library capture version")
    cases = data["cases"]
    require(set(cases) == set(CASES), "wrong library capture case set")
    # Check every artifact, including each entire archive, before the first invocation.
    for case, row in cases.items():
        require(row["status"] in ("unsupported", "verified"), f"{case}: invalid previous verdict")
        require(set(row["sha256"]) == set(artifacts(case)), f"{case}: missing input or output identity")
        for name in artifacts(case):
            path = directory / case / name
            require(path.is_file() and sha256_file(path) == row["sha256"][name], f"{case}: stale or missing {name}")
        if history(case):
            path = directory / case / "history.tsv"
            require(path.is_file() and path.read_text() == history(case), f"{case}: stale or missing history")
    required = {case for case, row in cases.items() if require_all or row["status"] == "verified"}
    case_list = list(CASES)
    with ThreadPoolExecutor(max_workers=min(4, os.cpu_count() or 4)) as pool:
        results = list(pool.map(lambda case: check(validator, directory / case, case, require_all), case_list))
    rows = dict(zip(case_list, results, strict=True))
    summary(rows, required)
