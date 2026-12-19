#!/usr/bin/env python3
"""Compare static incremental links using installed zlib and Brotli archives with GNU BFD."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

from elf_facts import Elf
from elf_verify import Checker
from static_elf_verification import require, section
from static_relink_benchmark import timings
from validator_library_survey import Survey, replay

ENTRY = """.globl _start
.type _start,@function
_start:
.cfi_startproc
call probe
mov %eax,%edi
mov $60,%eax
syscall
.cfi_endproc
.size _start,.-_start
.section .note.GNU-stack,"",@progbits
"""

ADLER = """
extern unsigned long adler32(unsigned long, const unsigned char *, unsigned int);
static int check(void) { return adler32(1, (const unsigned char *)"abc", 3) == 0x024d0127ul; }
"""

BROTLI = """
struct BrotliTransforms;
extern const struct BrotliTransforms *BrotliGetTransforms(void);
extern int BrotliTransformDictionaryWord(unsigned char *, const unsigned char *, int,
                                         const struct BrotliTransforms *, int);
static int check(void) {
    unsigned char dst[16];
    int n = BrotliTransformDictionaryWord(dst, (const unsigned char *)"abc", 3, BrotliGetTransforms(), 0);
    return n == 3 && dst[0] == 'a' && dst[1] == 'b' && dst[2] == 'c';
}
"""


def global_definitions(path):
    elf = Elf(path.read_bytes())
    return {s["name"]: (s["bind"], s["type"], s["size"]) for s in elf.symbols(section(elf, ".symtab"))
            if s["bind"] != 0 and s["shndx"] != 0}


def cold(history, driver, archive, api, survey, env):
    """Use exactly the unedited C inputs from the GNU byte-edit history."""
    work = history / "cold"
    work.mkdir()
    for name in ("entry.o", "probe.o"):
        (work / name).write_bytes((history / name).read_bytes())
    args = ["-static", "--gc-sections", "--build-id=none", "-e", "_start", "entry.o", "probe.o", archive]
    command = [driver, "--no-incremental", "--no-fork", "--threads=1", "-o", "out", *args]
    survey.link(work, command, env, api, "cold", 0)
    subprocess.run(["ld.bfd", "-o", "fresh", *args], cwd=work, check=True, timeout=30)
    for name in ("out", "fresh"):
        path = work / name
        require(api in global_definitions(path), f"{archive}: {api} missing in cold {name}")
        require(subprocess.run([path], timeout=30).returncode == 17, f"{archive}: wrong cold {name} result")


def history(work, linker, cc, archive, source, api, baseline, pairs, calibration_pairs, threads, survey=None):
    run = lambda args, **kw: subprocess.run(args, cwd=work, check=True, capture_output=True, text=True, **kw)
    env = dict(os.environ, BALD_CACHE=str(work / "cache"), BALD_INTERNAL_REPLACE_SPACING="0")
    run(["as", "-o", "entry.o"], input=ENTRY)
    rows = run(["nm", "-g", "--defined-only", str(archive)]).stdout.splitlines()
    library_names = {row.split()[-1] for row in rows if len(row.split()) >= 3}
    variants = []
    for stage, delta in enumerate([0, 1, 2]):
        program = source + f"\nint probe(void) {{ return (check() ? 17 : 90) + {delta}; }}\n"
        run([cc, "-x", "c", "-", "-O2", "-ffunction-sections", "-fdata-sections", "-fno-stack-protector",
             "-fno-pie", "-fno-pic", "-c", "-o", "probe.o"], input=program)
        variants.append(("probe.o", (work / "probe.o").read_bytes()))
        args = ["-static", "--gc-sections", "--eh-frame-hdr", "-e", "_start", "entry.o", "probe.o", archive]
        command = [linker, "--incremental", "--stats", "--no-fork", "--threads=1", "-o", "out", *args]
        if survey:
            if stage == 0:
                cold(work, linker, archive, api, survey, env)
            linked = survey.link(work, command, env, api, "byte", stage)
        else:
            linked = run(command, env=env)
        run(["ld.bfd", "-o", "fresh", *args])
        if stage:
            require("bald: patch-link:" in linked.stderr or "bald: replace-link:" in linked.stderr, linked.stderr)
        observed = []
        for image in ("out", "fresh"):
            require(subprocess.run([work / image]).returncode == 17 + delta, f"{archive.name} stage {stage}: {image}")
            observed.append({k: v for k, v in global_definitions(work / image).items() if k in library_names})
        require(api in observed[1] and observed[0] == observed[1], f"{archive.name}: {observed}")

    if baseline:
        stages = [("cold", 0, ()), ("null", None, ("null-link",)), ("byte edit", 1, ("patch-link", "replace-link")),
                  ("second edit", 2, ("patch-link", "replace-link"))]
        timings(work, (baseline, linker), ["--incremental", "--no-fork", *threads, "-o", "out", *args],
                variants, stages, pairs, archive.name, calibration_pairs=calibration_pairs)


def structural(work, driver, archive, api, baseline, pairs, calibration_pairs, threads, survey=None):
    env = dict(os.environ, BALD_CACHE=str(work / "cache"), BALD_INTERNAL_REPLACE_SPACING="0")
    def run(args, **kwargs):
        return subprocess.run(args, cwd=work, check=True, capture_output=True, text=True, **kwargs)
    run(["as", "-o", "entry.o"], input=ENTRY)
    if api == "adler32":
        # SysV's call alignment, followed by Adler-32 of the three stack bytes.
        call = ("sub $8,%rsp\nmovl $0x636261,(%rsp)\nmov %rsp,%rsi\nmov $1,%edi\nmov $3,%edx\n"
                "call adler32\nadd $8,%rsp\ncmpl $0x024d0127,%eax\nsete %al\nmovzbl %al,%eax\nret")
    else:
        api = "_kBrotliContextLookupTable"
        call = f"movzbl {api}+89(%rip),%eax\nret"
    rows = run(["nm", "-g", "--defined-only", archive]).stdout.splitlines()
    names = {row.split()[-1] for row in rows if len(row.split()) >= 3}
    args = ["-static", "--gc-sections", "--eh-frame-hdr", "-e", "_start", "entry.o", "probe.o", archive]
    variants = []
    for stage, active in enumerate([True, False, True, False]):
        body = call if active else "mov $9,%eax\nret"
        run(["as", "-o", "probe.o"], input=(
            '.section .text.probe,"ax",@progbits\n.globl probe\n.type probe,@function\nprobe:\n.cfi_startproc\n' +
            body + '\n.fill 80-(.-probe),1,0x90\n.cfi_endproc\n.size probe,.-probe\n.section .note.GNU-stack,"",@progbits\n'))
        variants.append(("probe.o", (work / "probe.o").read_bytes()))
        command = [driver, "--incremental", "--stats", "--no-fork", "--threads=1", "--build-id=none", "-o", "out", *args]
        if survey and driver.name == "ld.bfd":
            result = survey.link(work, command, env, api, "selection", stage)
        else:
            result = run(command, env=env)
        if stage:
            require("bald: replace-link:" in result.stderr, result.stderr)
        run([driver.name, "--build-id=none", "-o", "fresh", *args])
        observations = []
        for name in ("out", "fresh"):
            path = work / name
            elf = Elf(path.read_bytes())
            checker = Checker(elf)
            checker.eh_frame()
            require(not checker.problems, checker.problems)
            tables = {}
            for sym in elf.symbols(section(elf, ".symtab")):
                if sym["name"] in names and sym["shndx"]:
                    sec = elf.sections[sym["shndx"]]
                    off = sym["value"] - sec["addr"]
                    tables[sym["name"]] = (sym["bind"], sym["type"], sym["size"], elf.body(sec)[off:off+sym["size"]])
            require((api in tables) == active, (api, stage, tables.keys()))
            # The real selected library contributions contain no address-dependent fields.
            notes = [elf.body(sec) for sec in elf.sections if sec["name"] == ".note.gnu.property"]
            stack = [ph["flags"] for ph in elf.segments if ph["type"] == 0x6474e551]
            status = subprocess.run([path]).returncode
            expected = (1 if api == "adler32" else tables[api][3][89]) if active else 9
            require(status == expected, (name, stage, status, expected))
            observations.append((tables, notes, stack))
        require(observations[0] == observations[1], (driver.name, archive.name, stage))
    if baseline:
        stages = [("cold", 0, ()), ("null", None, ("null-link",)), ("remove", 1, ("replace-link",)),
                  ("restore", 2, ("replace-link",))]
        timings(work, (baseline, driver), ["--incremental", "--no-fork", *threads, "--build-id=none", "-o", "out", *args],
                variants, stages, pairs, f"{archive.name} member changes, {driver.name}", {"remove", "restore"}, calibration_pairs)


def changed_features(work, driver):
    # With CET on the direct inputs, the last no-note archive member clears
    # IBT/SHSTK. Its retirement changes the process contract even if the
    # remaining functions all fit at their cached addresses.
    note = ('.section .note.gnu.property,"a",@note\n.balign 8\n.long 4,16,5\n.asciz "GNU"\n'
            '.long 0xc0000002,4,3,0\n')
    stack = '.section .note.GNU-stack,"",@progbits\n'
    def asm(name, body):
        subprocess.run(["as", "-o", name], input=body, cwd=work, text=True, check=True)
    asm("entry.o", ENTRY + note)
    asm("optional.o", '.text\n.globl optional\n.type optional,@function\noptional: mov $7,%eax\nret\n' + stack)
    subprocess.run(["ar", "rcs", "optional.a", "optional.o"], cwd=work, check=True)
    env = dict(os.environ, BALD_CACHE=str(work / "cache"), BALD_INTERNAL_REPLACE_SPACING="0")
    observed = []
    args = ["-static", "--gc-sections", "-e", "_start", "entry.o", "probe.o", "optional.a"]
    for live in (True, False, True):
        body = "jmp optional" if live else "mov $9,%eax\nret"
        asm("probe.o", '.text\n.globl probe\n.type probe,@function\nprobe: ' + body + '\n' + stack + note)
        subprocess.run([driver, "--incremental", "--no-fork", "--threads=1", "--build-id=none", "-o", "out", *args],
                       cwd=work, env=env, capture_output=True, check=True)
        subprocess.run([driver.name, "--build-id=none", "-o", "fresh", *args], cwd=work, check=True)
        properties = []
        for image in ("out", "fresh"):
            elf = Elf((work / image).read_bytes())
            properties.append([elf.body(s) for s in elf.sections if s["name"] == ".note.gnu.property"])
            require(subprocess.run([work / image]).returncode == (7 if live else 9), (image, live))
        require(properties[0] == properties[1], (driver.name, live, properties))
        observed.append(properties[0])
    require(observed[0] != observed[1] and observed[0] == observed[2], observed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("linker", type=Path, nargs="?")
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--survey-validator", type=Path, help="report Rust validator coverage of GNU archive histories")
    snapshots = parser.add_mutually_exclusive_group()
    snapshots.add_argument("--capture", type=Path, help="save all 16 GNU cases and their ELF inventories in a new directory")
    snapshots.add_argument("--replay", type=Path, help="revalidate saved cases without linking or executing their images")
    parser.add_argument("--require-all", action="store_true", help="fail if any survey case is unsupported")
    parser.add_argument("--benchmark-against", type=Path)
    parser.add_argument("--calibrate", nargs="?", type=int, const=0, dest="calibration_pairs", metavar="PAIRS",
                        help="measure baseline repeatability first (default: as many pairs as the comparison)")
    parser.add_argument("--benchmark-default-threads", action="store_true", help="time the default worker policy")
    parser.add_argument("--pairs", type=int, default=60)
    args = parser.parse_args()
    if (args.capture or args.replay or args.require_all) and not args.survey_validator:
        parser.error("--capture, --replay and --require-all need --survey-validator")
    validator = args.survey_validator.resolve(strict=True) if args.survey_validator else None
    if args.replay:
        if args.linker or args.benchmark_against:
            parser.error("--replay takes no linker or benchmark baseline")
        replay(args.replay, validator, args.require_all)
        return
    if not args.linker:
        parser.error("linker is required unless using --replay")
    if args.calibration_pairs is not None and args.calibration_pairs < 0:
        parser.error("calibration pair count must be nonnegative")
    if args.pairs < 1:
        parser.error("pairs must be positive")
    threads = [] if args.benchmark_default_threads else ["--threads=1"]
    baseline = args.benchmark_against.resolve(strict=True) if args.benchmark_against else None
    linker = args.linker.resolve(strict=True)
    with tempfile.TemporaryDirectory() as temporary:
        capture = args.capture or Path(temporary) / "survey"
        survey = Survey(validator, capture, args.cc, linker, args.require_all) if validator else None
        verify(args, linker, baseline, threads, survey)


def verify(args, linker, baseline, threads, survey):
    from concurrent.futures import ThreadPoolExecutor

    tasks = []
    for name, source, api in [("libz.a", ADLER, "adler32"), ("libbrotlicommon.a", BROTLI, "BrotliGetTransforms")]:
        result = subprocess.check_output([args.cc, "-print-file-name=" + name], text=True).strip()
        archive = Path(result).resolve(strict=True)

        def run_history(archive=archive, source=source, api=api):
            with tempfile.TemporaryDirectory() as directory:
                history(Path(directory), linker, args.cc, archive, source, api, baseline, args.pairs, args.calibration_pairs, threads)

        tasks.append(run_history)
        if survey:
            # The validator covers GNU positional extraction. Run that driver
            # explicitly without changing the existing benchmark or LLD links.
            def run_survey_history(archive=archive, source=source, api=api):
                with tempfile.TemporaryDirectory() as directory:
                    driver = Path(directory) / "ld.bfd"
                    driver.symlink_to(linker)
                    history(Path(directory), driver, args.cc, archive, source, api, None, args.pairs,
                            args.calibration_pairs, threads, survey)

            tasks.append(run_survey_history)
        for flavor in ("ld.bfd", "ld.lld"):
            def run_structural(flavor=flavor, archive=archive, api=api):
                with tempfile.TemporaryDirectory() as directory:
                    work = Path(directory)
                    candidate = work / flavor
                    candidate.symlink_to(linker)
                    old = None
                    if baseline:
                        (work / "baseline").mkdir()
                        old = work / "baseline" / flavor
                        old.symlink_to(baseline)
                    structural(work, candidate, archive, api, old, args.pairs, args.calibration_pairs, threads, survey)

            tasks.append(run_structural)
    for flavor in ("ld.bfd", "ld.lld"):
        def run_features(flavor=flavor):
            with tempfile.TemporaryDirectory() as directory:
                work = Path(directory)
                driver = work / flavor
                driver.symlink_to(linker)
                changed_features(work, driver)

        tasks.append(run_features)
    if baseline is not None:
        for task in tasks:
            task()
    else:
        with ThreadPoolExecutor(max_workers=min(4, os.cpu_count() or 4)) as pool:
            for future in [pool.submit(task) for task in tasks]:
                future.result()
    if survey:
        survey.finish()
    print("Verified zlib and Brotli calls, six byte-edit images and sixteen archive-selection images, including twelve structural patches.")


if __name__ == "__main__":
    main()
