#!/usr/bin/env python3
"""Replay native checks for X01–X21 and the x86-64 field validator in a Git archive of HEAD.

Use --check to lint the working tree, or pass bald-... package names to run
a subset. The publication check requires x86-64 Linux, GNU as and a temporary
filesystem that supports in-place executable edits.
"""

import argparse
import csv
from dataclasses import dataclass
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


@dataclass(frozen=True)
class Fault:
    before: str
    after: str
    assertion: str
    source: str = "src/lib.rs"
    producer: str | None = None


@dataclass(frozen=True)
class Case:
    package: str
    test: str
    witness: str
    faults: tuple[Fault, ...]
    # Some native tests link the producer and consumer in a separate package.
    consumer: str | None = None
    suite: str | None = None


CLOSURE = "assert_eq!(bits(&live), expected);"

FIELD = "assert!(matches!(test(&actual, &rows), Err(Error::Contradiction(_))));"

CASES = (
    Case("bald-output-dyn-relocs", "emitted_sites_and_short_sections", "tests/relr.rs", (
        Fault("if index < self.count { word(index) } else { 1 }", "if index < self.count { word(index) } else { 0 }", "assert_eq!(w, 1);"),
    )),
    Case("bald-relr-collect", "packing::deletion_and_script_alignment_change_the_partition", "src/packing.rs", (
        Fault("pack && offset & 1 == 0 && address & address_mask == 0",
              "pack && (offset & 1 == 0 || address & address_mask == 0)", "assert_eq!(collected, expected);"),
    )),
    Case("bald-layout-settle", "relr::same_size_move", "src/relr.rs", (
        Fault("if other_sizes_fit {", "if other_sizes_fit || *hint == 16 {",
              "assert!(matches!(settle_relr(&mut hints.relr, Some(first), ELF64, short), RelrPass::Retry));",
              "src/relr.rs", "bald-layout-records"),
    )),
    Case("bald-elf-replace-relr", "successive_moves_and_removal", "tests/history.rs", (
        Fault("record.addend.to_le_bytes()", "0_i64.to_le_bytes()", "assert!(a == b);", "src/edit.rs"),
        Fault("(!gone(place)).then_some(place)", "(!gone(place) || place.is_multiple_of(8)).then_some(place)",
              "assert_eq!(word(272), 1 | (1 << ((expected[1].offset - expected[0].offset) / 8)));"),
    )),
    Case("bald-pauth-relr", "partition::signed_limits_preserve_the_schema_and_update_the_bitmap", "src/partition.rs", (
        Fault("encoded & 0xffff_ffff_0000_0000", "encoded & 0x7fff_ffff_0000_0000",
              "assert_eq!(word >> 32, old >> 32);"),
        Fault("let packed = addresses.0.len()", "addresses.0.dedup(); let packed = addresses.0.len()",
              "assert_eq!(plan.packed, 2 * u64::from(data) + u64::from(got));"),
        Fault("words.get(index).copied().unwrap_or(1)",
              "if index == 1 { 3 } else { words.get(index).copied().unwrap_or(1) }",
              "assert_eq!(read(&image, 40, big), if data && got { 5 } else { untouched });"),
    )),
    Case("bald-output-patch", "two_edits_preview_and_commit_only_the_fresh_field", "tests/fields.rs", (
        Fault("ValidatedPatchOperation::FieldWrite(p) => Some(p.output().as_range()),",
              "ValidatedPatchOperation::FieldWrite(_) => None,",
              "assert_eq!(view.read(lo..hi).unwrap(), expected[lo..hi]);", "src/preview.rs"),
    )),
    Case("bald-output-patch", "disjoint::both_modes_commit_the_disjoint_tail_and_refuse_overlapping_slots",
         "tests/disjoint/mod.rs", (
        Fault("ValidatedPatchOperation::Window(p) => Some(p.slot().as_range()),",
              "ValidatedPatchOperation::Window(_) => None,",
              'assert_eq!(view.read(lo..hi).unwrap(), expected[lo..hi], "reads={reads} {lo}..{hi}");',
              "src/preview.rs"),
    ), suite="fields"),
    Case("bald-gc-closure", "marked_and_swept_sections_match_transitive_closure", "tests/closure.rs", (
        Fault("file_targets.get(index).and_then(|target| target.section())",
              "file_targets.get(index).and_then(|target| target.section()).filter(|_| false)",
              "assert_eq!(found.len(), usize::from(pending.is_some()));"),
        Fault("GcEdgeTarget::Local(section) => InputSectionId::new(file, section),",
              "GcEdgeTarget::Local(_) => continue,", CLOSURE),
        Fault("r.next(section.section())", "r.next(section.section()).filter(|_| false)", CLOSURE),
        Fault("par.iter(groups)", "par.iter(&groups[..1])", CLOSURE),
        Fault("activated = changed;", "activated = changed && !found.is_empty();", CLOSURE),
    )),
    Case("bald-elf-replace-imports-kept", "history::the_replaced_root_breaks_the_old_chain", "src/history.rs", (
        Fault("self.holds(name) || named()", "(self.current)(name) || named()",
              "assert!(live == (calls && !replaced_again && !superseded));"),
    )),
    Case("bald-dynamic", "dynsym::lookup::shared_object_finds_the_original_definition", "src/dynsym/lookup.rs", (
        Fault("hdr.sh_offset, count, \"versym\"", "hdr.sh_offset.saturating_sub(2), count, \"versym\"",
              "assert_eq!(found.unwrap().version, NAMES[i].get(2..));"),
    ), consumer="bald-layout-dyn-info"),
    Case("bald-veneer-islands", "tests::binned_calls_crossing_a_new_group", "src/tests.rs", (
        Fault("if after { crossing } else { 0 }", "if after { 0 } else { crossing }", "assert!(needed[1] == reroute);"),
        Fault("site_offset >= end", "site_offset > end", "assert!(needed[0] && !needed[2]);"),
    )),
    Case("bald-pdb-msf", "directory_order_and_page_ownership_are_independent", "tests/directory.rs", (
        Fault("for &block in blocks {", "for &block in blocks.iter().rev() {",
              "assert_eq!(word(dir + 4 * i), value);", "src/write.rs", producer="bald-pdb-msf-write"),
        Fault("if *mark {", "if *mark && page != 5 {", "assert!(aliased.unaliased().is_none());", "src/msf.rs"),
    )),
    Case("bald-elf-incr-endbr", "field_history", "scripts/validator_edit_history.py", (
        Fault("for (fi, writes) in scalar_writes {", "for (fi, writes) in scalar_writes.into_iter().skip(1) {",
              "relocation type 1 at 0x1 ", "src/transitions.rs"),
    )),
    Case("bald-validate-got", "adjacent_fields_and_copied_bytes_are_all_checked", "tests/fields.rs", (
        Fault("if observed != Some(address) {",
              "if observed.is_none() {", FIELD, "src/fields.rs"),
        Fault("unchanged(original, actual, run)?;", "unchanged(original, actual, run.end..run.end)?;",
              FIELD, "src/fields.rs"),
        Fault("unchanged(original, actual, cursor..original.len())?;", "unchanged(original, actual, cursor..cursor)?;",
              FIELD, "src/fields.rs"),
    )),
)


# The original native checks still run for both deleted Kani cases and
# the RELR properties now checked in Lean.
DELETED = {"X03", "X06", "X07", "X08", "X09", "X12", "X14", "X15", "X16", "X18", "X19"}
MIGRATED = {"X01", "X02", "X04", "X05", "X10", "X11", "X13", "X17", "X20", "X21"}
OUTLIVED = {
    "bald-output-dyn-relocs", "bald-layout-settle", "bald-pauth-relr",
    "bald-validate-got", "bald-dynamic", "bald-elf-incr-endbr", "bald-relr-collect", "bald-elf-replace-relr",
    "bald-veneer-islands", "bald-gc-closure", "bald-output-patch",
    "bald-pdb-msf", "bald-elf-replace-imports-kept",
}


def original_packages(root):
    # A proof can exercise production code in a different package (e.g. X07).
    # The historical timing table is not the source of catalog membership.
    # These were deleted with Kani proofs that used include! or that kept
    # their crates over the size limit; their native replays remain
    # (X14–X16's closure replay moved to bald-gc-closure).
    required = {f"X{i:02}" for i in range(1, 22)} - DELETED - MIGRATED
    packages = set()
    with (root / "scripts/kani-compositions.tsv").open(newline="") as stream:
        for row in csv.DictReader(stream, delimiter="\t", quoting=csv.QUOTE_NONE):
            name = row.get("case")
            if name in required:
                match = re.match(r"crates/(bald-[\w-]+)/", row.get("proof") or "")
                if not match:
                    raise ValueError(f"{name}: missing proof package")
                packages.add(match[1])
                required.remove(name)
    if required:
        raise ValueError(f"Missing original compositions: {sorted(required)}")
    return packages


def validate(root, cases=CASES):
    packages = original_packages(root) | OUTLIVED
    catalog = {case.package for case in CASES}
    if packages != catalog:
        raise ValueError(f"Native packages differ from X01–X21 and the field validator: {sorted(packages ^ catalog)}")
    for case in cases:
        package = case.package
        witness = (root / case.witness if case.witness.endswith(".py")
                   else root / "crates" / (case.consumer or case.package) / case.witness)
        contents = witness.read_text()
        if not case.faults or case.test.split("::")[-1] not in contents:
            raise ValueError(f"{package}: missing test or mutations")
        for fault in case.faults:
            source = root / "crates" / (fault.producer or package) / fault.source
            if not source.resolve().is_relative_to(root.resolve()):
                raise ValueError(f"{source}: edit outside archive")
            if fault.before == fault.after or source.read_text().count(fault.before) != 1:
                raise ValueError(f"{source}: stale or ambiguous edit {fault.before!r}")
            if fault.assertion not in contents:
                raise ValueError(f"{witness}: missing {fault.assertion!r}")


def rust_verdict(root, case, fault, status, output):
    """Match the exact test and failed assertion, allowing source line numbers to move."""
    if fault is None:
        return (status == 0 and f"test {case.test} ... ok" in output
                and "test result: ok. 1 passed; 0 failed; 0 ignored;" in output)
    if status != 101 or "test result: FAILED. 0 passed; 1 failed; 0 ignored;" not in output:
        return False
    panic = re.search(rf"thread '{re.escape(case.test)}'(?: \(\d+\))? panicked at (.+):(\d+):\d+:\nassertion ", output)
    if not panic:
        return False
    expected = root / "crates" / (case.consumer or case.package) / case.witness
    lines = expected.read_text().splitlines()
    line = int(panic[2])
    return ((root / panic[1]).resolve() == expected and 1 <= line <= len(lines)
            and lines[line - 1].strip() == fault.assertion)


def field_verdict(fault, status, output):
    if fault is None:
        return status == 0 and output.strip() == "10 9"
    return status == 1 and any(
        line.startswith("ValueError: out: expected verified image, got contradiction: ") and fault.assertion in line
        for line in output.splitlines()
    )


def run(root, case, fault=None):
    target = root / "target"
    env = dict(os.environ, CARGO_TARGET_DIR=str(target), CARGO_INCREMENTAL="0", CARGO_PROFILE_DEV_DEBUG="0")
    if case.test == "field_history":
        # Exercise pending route clearance in a real linker process.
        # The independent validator checks the image before execution.
        subprocess.run(["cargo", "build", "--locked", "--quiet", "--no-default-features", "-p", "bald-elf",
                        "-p", "bald-validate"], cwd=root, env=env, check=True, timeout=900)
        command = """from validator_edit_history import field_history
from pathlib import Path
import tempfile
with tempfile.TemporaryDirectory() as work:
    binaries = Path('../target/debug').resolve()
    counts = field_history(binaries / 'bald-elf', binaries / 'bald-validate', Path(work))
    print(counts['field image pairs verified'], counts['field patch'])
"""
        result = subprocess.run([sys.executable, "-c", command], cwd=root / "scripts", env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=120)
        ok = field_verdict(fault, result.returncode, result.stdout)
    else:
        path = Path(case.witness)
        name = case.suite or (path.stem if path.parent == Path("tests") else None)
        suite = ["--test", name] if name else ["--lib"]
        result = subprocess.run(["cargo", "test", "--locked", "-p", case.consumer or case.package, *suite,
                                 "--", "--exact", case.test, "--color", "never"], cwd=root, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=900)
        ok = rust_verdict(root, case, fault, result.returncode, result.stdout)
    if not ok:
        phase = "baseline" if fault is None else f"mutation of {fault.before!r}"
        raise ValueError(f"{case.package}: inconclusive {phase}\n{result.stdout[-3000:]}")


def replay(root, case):
    package = case.package
    print(f"{package}: checking {case.test}", flush=True)
    run(root, case)
    for fault in case.faults:
        source = root / "crates" / (fault.producer or package) / fault.source
        original = source.read_text()
        try:
            source.write_text(original.replace(fault.before, fault.after))
            run(root, case, fault)
            print(f"  caught {fault.before!r} -> {fault.after!r}", flush=True)
        finally:
            source.write_text(original)


def prebuild(root, cases):
    """Compile all selected test harnesses in one Cargo pass before running mutations."""
    target = root / "target"
    env = dict(os.environ, CARGO_TARGET_DIR=str(target), CARGO_INCREMENTAL="0", CARGO_PROFILE_DEV_DEBUG="0")
    packages = []
    seen = set()
    for case in cases:
        if case.test == "field_history":
            continue
        pkg = case.consumer or case.package
        if pkg not in seen:
            seen.add(pkg)
            packages.extend(("-p", pkg))
    if packages:
        subprocess.run(["cargo", "test", "--locked", "--no-run", *packages],
                       cwd=root, env=env, check=True, timeout=900)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="validate the working-tree catalog only")
    parser.add_argument("--work-dir", type=Path,
                        help="deterministic scratch directory for the git archive (improves sccache reuse)")
    parser.add_argument("packages", nargs="*")
    args = parser.parse_args()
    if args.check and args.packages:
        parser.error("--check takes no selection")
    packages = {case.package for case in CASES}
    if unknown := set(args.packages) - packages:
        parser.error(f"unknown packages: {sorted(unknown)}")
    selected = set(args.packages) or packages
    cases = [case for case in CASES if case.package in selected]
    total = sum(len(case.faults) for case in cases)
    if args.check:
        validate(ROOT)
        print(f"Validated {total} native mutations across {len(selected)} packages")
        return
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    print(f"Checking native controls on {revision}", flush=True)
    if args.work_dir is not None:
        root = args.work_dir.resolve()
        shutil.rmtree(root, ignore_errors=True)
        root.mkdir(parents=True)
        cleanup = lambda: shutil.rmtree(root, ignore_errors=True)
    else:
        tmp_dir = tempfile.TemporaryDirectory(prefix="bald-compositions-")
        root = Path(tmp_dir.name).resolve()
        cleanup = tmp_dir.cleanup
    try:
        with tempfile.TemporaryFile() as archive:
            subprocess.run(["git", "archive", revision], cwd=ROOT, stdout=archive, check=True)
            archive.seek(0)
            subprocess.run(["tar", "-xf", "-"], cwd=root, stdin=archive, check=True)
        validate(root, cases)
        prebuild(root, cases)
        for case in cases:
            replay(root, case)
    finally:
        cleanup()
    faults = "mutation" if total == 1 else "mutations"
    packages = "package" if len(selected) == 1 else "packages"
    print(f"Caught {total} native {faults} across {len(selected)} {packages}")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        raise SystemExit(str(error)) from error
