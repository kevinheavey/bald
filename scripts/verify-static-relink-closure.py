"""Differentially verify an actual static relink with a moved, then preempted, function."""

import argparse
import os
from pathlib import Path
import re
from statistics import median
import subprocess
import tempfile
from time import perf_counter_ns

from elf_facts import Elf
from verify_static_relink_image import compare, symbols
from static_elf_verification import build_linker, require, section, verify_policy_harnesses


def assemble(work, name, body):
    subprocess.run(["as", "--64", "-o", work / f"{name}.o"],
                   input=body + '\n.section .note.GNU-stack,"",@progbits\n', text=True, check=True)


def provider(work, name, binding, value, padding):
    symbol = "target" if binding else "alternate"
    assemble(work, name, f"""
.text
.{binding or 'globl'} {symbol}
.type {symbol},@function
.local body_{name}
.type body_{name},@function
body_{name}:
{symbol}:
.cfi_startproc
.fill {padding},1,0x90
push ${value}
pop %rax
ret
.cfi_endproc
.size {symbol},.-{symbol}
.size body_{name},.-body_{name}
.data
.globl saved_{name}
saved_{name}: .quad {symbol}
""")


def inputs(work, count, compiled=False, history=False):
    calls = "".join(f"call c{i}\nadd %eax,%ebx\n" for i in range(count))
    assemble(work, "entry", ".text\n.globl _start\n_start:\nmov zero(%rip),%ebx\n" + calls +
             "add salt(%rip),%ebx\nmov %ebx,%edi\nmov $60,%eax\nsyscall\n"
             ".section .rodata\n.globl salt\nsalt: .long 1\n.bss\n.globl zero\nzero: .skip 52")
    for i in range(count):
        caller(work, i, compiled, "alternate" if history and i == 0 else "target")


def caller(work, i, compiled, callee):
    if compiled:
        source = (f"extern int {callee}(void);\nint (*volatile p{i})(void) = {callee};\n"
                  f"int c{i}(void) {{ int direct = {callee}(); return direct + p{i}(); }}\n")
        subprocess.run(["cc", "-O2", "-fno-pie", "-fno-pic", "-fasynchronous-unwind-tables",
                        "-fcf-protection=none", "-x", "c", "-c", "-", "-o", work / f"c{i}.o"],
                       input=source, text=True, check=True)
        return
    assemble(work, f"c{i}", f"""
.text
.globl c{i}
.type c{i},@function
c{i}:
.cfi_startproc
call {callee}
mov %eax,%ecx
call *p{i}(%rip)
add %ecx,%eax
ret
.cfi_endproc
.size c{i},.-c{i}
.data
.globl p{i}
p{i}: .quad {callee}
""")


def reject_corruptions(work, objects):
    original = (work / "out").read_bytes()
    elf = Elf(original)
    syms = symbols(elf)

    def offset(name):
        sym = syms[name]
        sec = elf.sections[sym["shndx"]]
        return sec["offset"] + sym["value"] - sec["addr"]

    load = next(i for i, p in enumerate(elf.segments) if p["type"] == 1 and p["flags"] == 5)
    for label, at in [("direct call", offset("c0") + 1), ("saved pointer", offset("p0")),
                      ("read-only data", offset("salt")), ("load permissions", elf.phoff + load * elf.phentsize + 4),
                      ("unwind lookup", section(elf, ".eh_frame_hdr")["offset"] + 12)]:
        damaged = bytearray(original)
        damaged[at] ^= 1
        try:
            compare(work, objects, damaged)
        except ValueError:
            continue
        raise ValueError(f"image checker accepted corrupted {label}")


def proofs():
    model = Path(__file__).resolve().parents[1] / "verification" / "static-relink-closure.smt2"
    result = subprocess.run(["z3", model], capture_output=True, text=True, check=True)
    print(result.stdout, end="", flush=True)
    answers = result.stdout.splitlines()
    require(len(answers) == 10 and answers[1::2] == ["unsat"] * 5, "incomplete induction proof")
    verify_policy_harnesses(["captured_global_survives_the_dependency_prefilter"], ["embedded nonempty symbol name"],
                            package="bald-input-name", target="--lib", extra_args=("-Z", "stubbing"))
    verify_policy_harnesses(["recorded_reference_is_in_the_global_index", "sorted_hash_lookup_preserves_each_collision",
                             "moved_entry_through_symbol_lookup_to_caller_bytes"],
                            ["undefined weak user", "four colliding global records", "both unchanged fields reach moved body",
                             "unrelated hash collision retains both fields"],
                            package="bald-elf-replace-index", extra_args=("-Z", "stubbing"))
    verify_policy_harnesses(["unique_owner_step_agrees_with_full_link_binding"],
                            ["strong definition displaces weak prefix", "duplicate strong definitions decline"],
                            package="bald-elf-replace-copies")
    verify_policy_harnesses(["changing_a_public_entry_reports_its_old_address"], ["changed public address reported"],
                            package="bald-elf-replace-copies")
    verify_policy_harnesses(["ownership_sweep_preserves_every_future_conflict"],
                            ["single shared byte keeps ownership guard", "disjoint owners release guard"],
                            package="bald-elf-replace-spans", target="--lib")
    verify_policy_harnesses(["arbitrary_edit_pc32", "arbitrary_edit_plt32", "arbitrary_edit_64"],
                            ["unchanged site retained verbatim", "unchanged caller repaired", "unrepresentable edit declined"],
                            package="bald-elf-replace-reloc")


def incremental(binary, work, objects):
    flags = ["--no-fork", "--threads=1", "--stats", "-static", "--eh-frame-hdr",
             "--incremental", "--build-id=none", "-e", "_start", "-o", "out"]
    env = dict(os.environ, BALD_CACHE=str(work / "cache"))
    return [binary, *flags, *objects], env


def validate(work, validator, objects, previous):
    subprocess.run([validator, "--replaced", "out", *objects], cwd=work, check=True, capture_output=False)
    if previous is None:
        return
    # Keep the new call, function bodies, public names and all other data.
    # Only the unchanged caller's saved pointer still targets the old body.
    image = bytearray((work / "out").read_bytes())
    elf = Elf(image)
    pointer = symbols(elf)["p0"]
    data = elf.sections[pointer["shndx"]]
    at = data["offset"] + pointer["value"] - data["addr"]
    image[at:at + 8] = previous.to_bytes(8, "little")
    (work / "stale").write_bytes(image)
    result = subprocess.run([validator, "--replaced", "stale", *objects], cwd=work, text=True, capture_output=True)
    require(result.returncode == 1 and "relocation type 1 at " in result.stderr
            and f'VA {pointer["value"]:#x}' in result.stderr, f"stale pointer: {result}")


def verify(binary, work, count, reverse, compiled=False, history=False, validator=None):
    inputs(work, count, compiled, history)
    provider(work, "left", "weak", 3, 0)
    provider(work, "right", None, 11, 16)
    providers = ["right.o", "left.o"] if reverse else ["left.o", "right.o"]
    objects = ["entry.o", *providers, *(f"c{i}.o" for i in range(count))]
    args, env = incremental(binary, work, objects)
    # A paused debug build can otherwise train the elapsed-time fallback to reject the next edit.
    env["BALD_INTERNAL_REPLACE_SPACING"] = "0"
    previous = None
    stages = [(0, 3), (1, 5), (2, 7), (3, 9), (4, 9)]
    if history:
        stages.insert(1, (-1, 3))
        stages.append((5, 11))
    for stage, value in stages:
        if stage == -1:
            caller(work, 0, compiled, "target")
        elif stage == 1:
            provider(work, "left", "weak", value, 256)
        elif stage in (2, 3):
            provider(work, "right", "globl", value, 128)
        elif stage == 4:
            provider(work, "left", "weak", 13, 256)
        elif stage == 5:
            provider(work, "left", "weak", 17, 256)
            provider(work, "right", "globl", value, 128)
        log = subprocess.run(args, cwd=work, env=env, capture_output=True, text=True, check=True).stderr
        if stage:
            require(re.search(r"bald: (replace|patch)-link:", log), f"edit {stage} was not incremental\n{log}")
        if stage in (3, 4, 5):
            require("bald: replace-scan:" not in log, f"disjoint body-only edit repeated layout\n{log}")
        if stage in (1, 2):
            require(f"{count + stage - 1} added from unchanged inputs" in log, log)
        target = compare(work, objects)["target"]
        if stage in (1, 2):
            require(target["value"] != previous, f"edit {stage} kept the public address")
        if validator:
            validate(work, validator, objects, previous if stage in (1, 2) else None)
        require(target["bind"] == (2 if stage < 2 else 1), "winner strength")
        if stage == 2 and count == 1 and not reverse:
            reject_corruptions(work, objects)
        previous = target["value"]
        expected = (2 * count * value + 1 + (16 if history and stage == 0 else 0)) % 256
        for executable in ("out", "oracle"):
            require(subprocess.run([work / executable], timeout=5).returncode == expected,
                    f"{executable} execution after edit {stage}")

    # A second strong definition must still diagnose a duplicate after several successful commits.
    provider(work, "left", "globl", 3, 256)
    for command in (args, ["ld.bfd", "-static", "-o", "rejected", *objects]):
        result = subprocess.run(command, cwd=work, env=env, text=True, capture_output=True)
        require(result.returncode != 0 and "target" in result.stderr
                and re.search("duplicate|multiple definition", result.stderr, flags=re.I), result.stderr)


def verify_got_fallback(binary, work, validator=None):
    inputs(work, 1)
    assemble(work, "c0", ".text\n.globl c0\nc0: mov target@GOTPCREL(%rip),%rdx\ncall *%rdx\nadd %eax,%eax\nret")
    provider(work, "left", "weak", 3, 0)
    provider(work, "right", None, 11, 16)
    objects = ["entry.o", "left.o", "right.o", "c0.o"]
    args, env = incremental(binary, work, objects)
    subprocess.run(args, cwd=work, env=env, capture_output=True, check=True)
    if validator:
        validate(work, validator, objects, None)
    provider(work, "right", "globl", 7, 128)
    log = subprocess.run(args, cwd=work, env=env, capture_output=True, text=True, check=True).stderr
    if validator:
        validate(work, validator, objects, None)
    require("a reference to the promoted function needs another relocation form" in log
            and not re.search(r"bald: (replace|patch)-link:", log), log)
    subprocess.run(["ld.bfd", "-static", "-e", "_start", "-o", "oracle", *objects], cwd=work, check=True)
    for executable in ("out", "oracle"):
        require(subprocess.run([work / executable], timeout=5).returncode == 15, "GOT fallback execution")


def benchmark(work, baseline, candidate, pairs, default_threads):
    inputs(work, 12, compiled=True)
    objects = ["entry.o", "left.o", "right.o", *(f"c{i}.o" for i in range(12))]
    stages = [("cold", None), ("null", None), ("in-place", ("left", "weak", 4, 0)),
              ("growth", ("left", "weak", 5, 256)), ("promotion", ("right", "globl", 7, 128)),
              ("strong body", ("right", "globl", 9, 128)), ("weak body", ("left", "weak", 11, 256))]
    initial = [("left", "weak", 3, 0), ("right", None, 11, 16)]
    edits = {}
    for args in [*initial, *(args for _, args in stages if args)]:
        provider(work, *args)
        obj = work / f"{args[0]}.o"
        edits[args] = (obj, obj.read_bytes())
    samples = {stage: [[], []] for stage, _ in stages}
    for pair in range(pairs + 4):
        for index in ((0, 1) if pair % 2 == 0 else (1, 0)):
            for path in [work / "out", *work.glob("cache*")]:
                path.unlink(missing_ok=True)
            for edit in initial:
                obj, data = edits[edit]
                obj.write_bytes(data)
            command, env = incremental((baseline, candidate)[index], work, objects)
            if default_threads:
                command.remove("--threads=1")
            if pair >= 4:
                command.remove("--stats")
            previous_state = None
            for stage, edit in stages:
                if edit:
                    obj, data = edits[edit]
                    obj.write_bytes(data)
                start = perf_counter_ns()
                result = subprocess.run(command, cwd=work, env=env, capture_output=True, check=True)
                elapsed = (perf_counter_ns() - start) / 1e6
                if index and stage in ("growth", "promotion", "strong body", "weak body"):
                    if pair < 4:
                        require(b"bald: replace-link:" in result.stderr, f"{stage} used a full link")
                    # Every committed replacement records the new input hash and
                    # output length, within the full link's original generation.
                    state = (work / "cache.elf-replace").read_bytes()
                    require(len(state) >= 32 and int.from_bytes(state[24:32], "little") == (work / "out").stat().st_size,
                            f"{stage} has no matching replacement state")
                    if previous_state is not None:
                        require(state != previous_state and state[8:24] == previous_state[8:24],
                                f"{stage} did not advance the same replacement history")
                    previous_state = state
                if pair >= 4:
                    samples[stage][index].append(elapsed)
            require(subprocess.run([work / "out"], timeout=5).returncode == 217, "timed executable result")
    print(f"Median wall time in ms over {pairs} alternating pairs")
    print(f"{'link':14} {'baseline':>10} {'candidate':>10} {'paired delta':>14}")
    for stage, (old, new) in samples.items():
        delta = median(b - a for a, b in zip(old, new, strict=True))
        print(f"{stage:14} {median(old):10.3f} {median(new):10.3f} {delta:14.3f}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path)
    parser.add_argument("--validator", type=Path, help="check the 37 ordinary images and reject stale caller pointers")
    parser.add_argument("--work-dir", type=Path, help="parent on a filesystem supporting incremental output")
    parser.add_argument("--proofs", action="store_true", help="also run the Kani and Z3 obligations")
    parser.add_argument("--benchmark-against", type=Path, help="also time paired links against this baseline binary")
    parser.add_argument("--benchmark-default-threads", action="store_true", help="time the default worker policy")
    parser.add_argument("--pairs", type=int, default=81, help="timed pairs per benchmark case")
    args = parser.parse_args()
    if args.pairs < 1:
        parser.error("--pairs must be positive")
    if args.proofs:
        proofs()
    binary = args.binary.resolve() if args.binary else build_linker()
    validator = args.validator.resolve(strict=True) if args.validator else None
    from concurrent.futures import ThreadPoolExecutor

    def run_verify(count, reverse, compiled, history=False):
        with tempfile.TemporaryDirectory(dir=args.work_dir) as work:
            verify(binary, Path(work), count, reverse, compiled, history=history, validator=validator)

    def run_got():
        with tempfile.TemporaryDirectory(dir=args.work_dir) as work:
            verify_got_fallback(binary, Path(work), validator)

    tasks = [
        *(lambda c=count, r=reverse, comp=compiled: run_verify(c, r, comp)
          for count, compiled in ((1, False), (12, False), (12, True))
          for reverse in (False, True)),
        lambda: run_verify(12, False, False, history=True),
        run_got,
    ]
    with ThreadPoolExecutor(max_workers=min(4, os.cpu_count() or 4)) as pool:
        for future in [pool.submit(task) for task in tasks]:
            future.result()
    if validator:
        print("Validator checked 37 ordinary images and rejected 14 stale pointers.")
    print("Checked the GOT fallback, 37 images, including 30 incremental edits, and seven duplicate-definition refusals.")
    if args.benchmark_against:
        with tempfile.TemporaryDirectory(dir=args.work_dir) as work:
            benchmark(Path(work), args.benchmark_against.resolve(strict=True), binary, args.pairs, args.benchmark_default_threads)
