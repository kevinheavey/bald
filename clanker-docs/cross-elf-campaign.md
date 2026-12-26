# Cross-architecture ELF compatibility

Read this first if you are coordinating the second team's work on Bald.
Start with **one coordinator and up to 20 workers**. The goal is to find
and fix cases where a supported non-x86-64 ELF link produces the wrong
program, rejects valid input or accepts invalid input. Leave a small,
repeatable regression test for each fix. A comparison with no discrepancies
is useful if it covers a previously untested boundary.

The table below proposes experiments. No row asserts that Bald has a bug.
The starting inventory was checked at `ad04d7d826`. Fetch current `main`
before assigning work. Read [AGENTS.md](../AGENTS.md), [how to use these
notes](README.md) and the relevant [compatibility section](compatibility.md).

## Coordinator's first pass

1. Inspect recent changes to the target crates and tests, existing worker
   branches and the [GNU ld baselines](../scripts/expectations/gnu-ld-testsuite/).
   Check which cross compilers, sysroots, binutils, LLVM tools and emulators
   actually work. Give workers with missing emulators object-level work first.
2. Record each ID, owner, base SHA, toolchain, files claimed and state in
   your own task tracker. Assign one row per independent checkout. If
   capacity is limited, start with A1, R1, P1 and L1, then one worker per
   remaining architecture before doubling up. No row needs another row's fix.
3. Give each worker the brief below with its ID and a unique branch.
   Workers can investigate separate behaviors in the same backend at once.
   Before editing, compare file claims. If two fixes need the same function,
   give one worker the implementation and the other the independent test.
4. Integrate verified changes as they arrive. Do not wait for all 20.
   Track cases compared, skipped and newly passing separately for each
   target and reference. Report outstanding shared-code decisions to Kevin.

## Ownership and publication

This team owns target-specific ELF Rust implementation and test changes.
The other team owns x86-64 ELF, Lean, Aeneas, translation validation and
proof CI. Leave `verification/`, proof catalogs, shared workflows and
`codex/ready/*` to that team. Keep PE, Mach-O, Wasm and the undecided
in-memory API outside this campaign.

- With repository write access and Kevin's authorization, workers push
  only to `cross-elf/ready/<ID>`, for example `cross-elf/ready/A1`.
  Use normal fast-forward pushes. If the name is already in use, agree
  on a fresh suffix first. Never overwrite another worker's work.
- The coordinator alone publishes `rollup/cross-elf`. Start it from
  current `origin/main` if absent. Review each worker's diff, reproduce
  the result, combine compatible fixes, and rerun the relevant suites
  and repository checks on the combined tree. Only the existing main
  publisher integrates into `main`. **Give Kevin the roll-up SHA and a
  short list of tests and dependencies for that publisher.** The existing
  publisher may need to add this branch to its watch list.
- Use Kevin Heavey <kevinheavey123@gmail.com> as author and committer
  for authorized campaign commits. Run `scripts/check-before-commit.sh`
  before worker commits. Publishers integrating checked work follow
  [AGENTS.md](../AGENTS.md) and record [rollup verification](../scripts/README.md#rollup-verification).
  Keep raw logs, profiles, archives, downloaded
  suites and build products out of Git.
- If the root cause is in shared parsing, layout, driver or incremental
  code, first isolate the failure with a target-specific test. Send the
  coordinator a minimal reproducer and the shared function involved.
  Coordinate one owner with the main team before editing it. Check
  `scripts/crates-aeneas*.toml` for proof coverage even in target crates.
  Flag proof impact with the proposed fix. Do not weaken a proof or change
  shared semantics merely to make a comparison pass.

## First 20 assignments

IDs are branch suffixes. Each row specifies a first comparison and what to
observe. Use the same objects on both sides. Exercise a boundary on both
sides of the limit or include a negative control.

| ID | Target and scope | First experiment and evidence |
| --- | --- | --- |
| A1 | AArch64 branch veneers | Place calls just inside and outside branch reach. Check destination, return path and landing instruction with BTI enabled. |
| A2 | AArch64 TLS | Compare descriptor access in a PIE and a shared library. Check per-thread values, relaxation and dynamic relocations. |
| A3 | AArch64 GOT and page offsets | Vary addends across a 4 KiB page boundary. Reconstruct the address from the instruction pair and compare the referenced data. |
| R1 | RISC-V relaxation | Compare direct links and links through `ld -r` with padding at alignment limits. Check RV64 and RV32 instruction alignment and results. |
| R2 | RISC-V PC-relative pairs | Use several low relocations sharing a high relocation, then an unmatched low. Check target addresses and diagnostics with relaxation disabled. |
| R3 | RISC-V attributes | Combine compatible ISA extensions in both orders, then incompatible float ABIs. Check merged attributes, ELF flags and rejection. |
| P1 | PowerPC64 little-endian ELFv2 | Force a call across TOC ranges. Check local versus global entry selection, TOC restoration and return value. |
| P2 | PowerPC64 big-endian ELFv1 | Compare direct calls and calls through function pointers after partial linking. Inspect `.opd` entries, TOC and relocations. Use GNU ld. |
| P3 | PowerPC32 | Link a PIE with imported data and functions under secure PLT. Check addresses and calls through a DSO. Keep BSS PLT out of scope. |
| L1 | LoongArch64 relaxation | Vary alignment around a relaxable call and compare enabled and disabled relaxation. Check final branch targets and symbol offsets. |
| L2 | LoongArch64 TLS | Compare executable-local and imported TLS addresses. Check descriptor sequences and remaining loader work. |
| T1 | ARM32 interworking | Call between ARM and Thumb in both directions, directly and after a partial link. Check state bits and veneer targets. |
| T2 | ARM32 unwind tables | Reorder and discard functions. Decode `.ARM.exidx` ranges and verify that live functions keep the right unwind entries. |
| Z1 | s390x PC-relative fields | Exercise signed displacement limits and odd targets for scaled fields. Inspect big-endian bytes and overflow behavior. |
| Z2 | s390x dynamic linking | Vary binding and visibility across a DSO. Check GOT slots, PLT calls and data identity at runtime. |
| S1 | SPARC V9 | Reconstruct split high and low address fields with nonzero addends. Check carries, sign handling and big-endian output. |
| M1 | m68k | Probe absolute and PC-relative narrow fields at their limits. Compare the encoded bytes and refusal of out-of-range inputs. |
| H1 | SuperH SH-4 | Check in-place addends through a partial link and final link. Compare relocated words and ensure addends are applied once. |
| G1 | AMDGPU | Mix compatible and conflicting XNACK and SRAM ECC attributes in both input orders. Check flags and diagnostics against supported LLD cases. |
| I1 | i386 | Exercise REL addends for local and imported data through `ld -r` and final PIE links. Check the stored words and loader relocations. |

## Worker brief

> Take assignment **<ID>** above. Work from the coordinator's base SHA.
> Find the nearest existing regression and check what it already asserts.
> Reproduce the proposed comparison with the correct reference and Bald
> personality. If already covered, vary one untested interaction within
> your scope. Reduce a real discrepancy to a small case, demonstrate the
> failure on the base, fix the target-specific cause and verify the result.
> Add a permanent regression that fails before and passes after. Run focused
> tests and the full commit checks. Publish checked work on your assigned
> branch and report the remote SHA. If the tools or shared ownership block
> one case, continue independent cases. If no defect is found, report the
> measured coverage and remaining gap. Avoid empty commits and duplicate tests.

Start with [architecture tests](../crates/bald/tests/elf_arch_backends/),
[target suites](../crates/bald/tests/elf_target_suites/) and
[relocation fields](../crates/bald/tests/elf_relocation_fields/).
Follow the relocation name into `crates/bald-reloc-scan-*`,
`crates/bald-output-apply-*` or the matching `bald-elf-*` crate.
Use separate test modules. Coordinate shared test registration and edits
to the same compatibility section. Update inaccurate documentation with the fix.

## Reproduction commands

Run these examples in Bash from the repository root on Linux. Use a separate work directory per
worker and per toolchain version. The examples below are alternatives.
Pick the one that actually supports your target.

```bash
cargo build --locked --release -p bald
work=$(mktemp -d)
bald="$PWD/target/release/bald"
git rev-parse HEAD
"$bald" --version
```

**GNU ld.** The [DejaGnu runner](../scripts/difftest-gnu-ld-testsuite.py)
builds cross binutils and compares against its own GNU ld baseline. It needs
`runtest`, C and C++ compilers, bison, flex and texinfo. Most dump tests need
only the target assembler and linker. Runtime cases need more tooling.

```bash
triple=aarch64-linux-gnu
expect="scripts/expectations/gnu-ld-testsuite/bald-passes-$triple.txt"
args=()
if test -f "$expect"; then args+=(--expect "$expect"); fi
python3 scripts/difftest-gnu-ld-testsuite.py "$work/gnu" \
  --bald "$bald" --version 2.44 --target "$triple" "${args[@]}"
```

Inspect `regressions-<triple>.tsv` and `causes-<triple>.txt` even on a
successful baseline check. At the starting revision the cross baselines
cover AArch64, RISC-V 64, PowerPC64 LE and LoongArch64. A missing file
means there is no checked-in pass list for that triple. Never use
`--update` to hide a regression. Have the coordinator review any baseline
change against the same tool versions and exclusions.

**LLD.** Use the [lit runner](../scripts/difftest-lld-lit.py) with the
pinned reference, matching LLVM tools and corresponding upstream test
checkout. Set `suite` to the absolute path of its `lld/test` directory.
The example selects AArch64 assembly tests. Change the pattern for other targets.

```bash
suite=${suite:?Set suite to the absolute path of lld/test}
tests=()
for file in "$suite"/ELF/aarch64*.s; do
  if test -f "$file"; then tests+=("ELF/${file##*/}"); fi
done
if (( ${#tests[@]} == 0 )); then echo "No matching tests" >&2; exit 1; fi
scripts/difftest-lld-lit.py run --suite "$suite" --work "$work/lit" \
  --bald "$bald" "${tests[@]}"
scripts/difftest-lld-lit.py report --work "$work/lit"
```

**Runtime.** The [cross runner](../scripts/difftest-cross.py) handles
`aarch64`, `riscv64` and `ppc64le`. The [seeded runtime runner](../scripts/README.md#runtime-differential-fuzzing)
covers more targets and families. Use a cross compiler, sysroot and
qemu-user for the chosen ABI. If unavailable, compare object bytes,
relocations and metadata and say which runtime checks remain open.

```bash
scripts/difftest-cross.py --target aarch64 --bald "$bald"
uv run --script scripts/difftest-elf-runtime.py "$work/rt" \
  --bald "$bald" --target riscv64,riscv32 --family relax --seed 0 --seeds 20
```

## Decide what counts as a result

- Compare Bald as `--flavor ld.bfd` with GNU ld and as `--flavor ld.lld`
  with LLD where supported. Record the exact tool versions and flags.
  Check that each comparison actually ran. Separate missing tools, skipped
  cases and failures of the reference itself.
- Prefer observable behavior, ABI requirements and decoded references
  over whole-file equality. A layout difference alone proves little.
  When references disagree, explain the applicable ABI and intended mode.
  Check determinism with repeated identical links.
- Prioritize wrong programs, then incorrect acceptance or rejection,
  then diagnostics. Do not silently expand scope to unsupported features.
  For a shared cause across targets, keep one fix and test each affected ABI.
- Report **ID, base and result SHAs, files touched, toolchain, exact replay
  command or seed, counts run and skipped, expected and actual behavior,
  regression test, checks and remaining risk**. Keep the fixture small
  enough to run in ordinary tests. Send the next independent experiment
  to the coordinator when done.
