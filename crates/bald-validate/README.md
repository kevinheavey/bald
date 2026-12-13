# bald-validate

Check one static x86-64 ELF executable against its ordered objects and regular GNU archives.
Supply the exact objects in command order, including repeated objects. Keep
the files unchanged between linking and checking. The checker reads bytes
and never runs the executable. Neither the library nor the command invokes
Bald, Python or another linker.

```sh
cargo build --locked -p bald-validate
target/debug/bald-validate app start.o left.o right.o
target/debug/bald-validate --gc-sections app start.o left.o right.o
target/debug/bald-validate --reserved relinked-app start.o left.o right.o
target/debug/bald-validate --gc-sections --replaced app entry.o provider.o
target/debug/bald-validate --stripped --text 0x420000 --data 0x480000 app start.o left.o right.o
```

Use `--stripped` for strip-all. Both modes require section headers. Set
`--text` and `--data` when those addresses were requested. Otherwise their
observed bases are free within mapping constraints. Addresses accept decimal
or hexadecimal with a `0x` prefix. The library takes the same facts in
`Options` and accepts byte slices via `bald_validate::validate`.

| Exit | Meaning |
| --- | --- |
| 0 | All required checks passed. Counts include BSS and exclude alignment gaps. |
| 1 | The image or its metadata contradicts the invocation or inputs. |
| 2 | Unsupported case or invalid input object. |
| 3 | Command usage or file error. |

Treat every other outcome, including a timeout, as a failed check.

## Contract

Use little-endian ELF64 ET_REL inputs, static ET_EXEC output, ordinary
input-order layout, separate page mappings and `_start` in text. For Bald
use `--no-incremental --build-id=none -static -e _start`. The test driver
must supply the intended mode. The checker cannot infer all original flags
or prove it received the correct files.

* Only ordinary output families `.text`, `.rodata`, `.data` and `.bss` are in
  scope. Check aligned contribution placement, load permissions and extents,
  section-to-file mapping, BSS zero fill and entry. Check all unchanged input
  bytes and all non-overlapping RELA fields. Padding bytes are unconstrained.
* For each ordinary global name require the unique strong definition or the
  first weak definition. Undefined weak references resolve to zero. Local
  references use the defining file and symbol index. In unstripped images
  check input global definitions and retained named local symbols, including
  repeated names. Extra linker-defined names are outside the claim.
* Decode x86-64 64, PC32, PLT32, PC64, 32 and 32S fields from the image
  with their ABI widths and signedness. PLT32 binds directly. Compare the
  reconstructed target with the input-derived definition. A matching output
  symbol cannot excuse a misdirected call.

This profile excludes folding, instruction rewriting, TLS,
LTO, custom scripts, generated sections, dynamic binding and sectionless
images. A pass does not certify arbitrary ELF metadata, loader behavior or
execution. The binary reader uses the low-level ELF API of `object`. No
validator package uses Bald's parsers, resolver, layout or relocation code.

## Section garbage collection

Pass `--gc-sections` only when the linker was asked to collect sections.
The checker starts with the winning `_start` section and allocated sections
marked `SHF_GNU_RETAIN`. It follows input RELA records through the selected
definition of each name or the referenced local section. A detached cycle
is dead even when every member has an incoming edge. Unresolved weak names
add no edge. An unresolved strong reference in discarded code is harmless.
Duplicate strong definitions are checked across all selected objects.

Placement, contribution counts, byte counts and relocation coverage refer to
the resulting live set. Unstripped images must also omit discarded definitions.
Ordinary inputs may use per-function and per-data suffixes such as
`.text.stage0` and `.rodata.table`. Group surviving inputs by output family
in object and section-table order, respecting individual alignments.
Special ordering classes such as `.text.hot`, RELRO and mergeable
constants are outside this rule. Use the stated roots. Extra roots from
command options, special hooks, section groups and mergeable fragments are outside
this profile. Input section identities use object occurrence and section
index. A stripped image can establish only observable equivalence when two
different inputs would produce the same bytes and addresses.

## Ordinary unwind records

The validator checks the compiler's x86-64 DWARF32 `zR` records with
PC-relative 32-bit pointers to local code sections. It checks live code
ranges, common records and instruction bytes. An unwind record describes
code and never makes it live. The report counts these records separately.
Compiler correctness and general exception handling are outside this check.

## Regular archives

Supply archive paths in their original positions. Use GNU mode
(`ld.bfd` as the Bald driver name), explicit `-e _start` and ordinary GNU
indexed archives. The validator checks index names and member offsets
against the objects and derives extraction from unresolved strong names
before GC. A demand in later-discarded code can still pull a member.
Repeated archive occurrences are distinct. Groups, thin archives and
Bald's fallback for otherwise unresolved backward references are unsupported.

## Incremental images

For Bald's standard x86-64 `--incremental` layout use `--reserved`. Supply
the **current** objects after each edit. The checker independently enumerates
the permitted text slot sizes and checks the contribution at the resulting
address. It ignores unused slot tails and reads no cache. A different layout
that preserves old addresses outside those slots is outside this profile.
The result certifies neither the route taken nor cache publication.

Use `--replaced --gc-sections` for Bald's unstripped, code-only
`--incremental --gc-sections --eh-frame-hdr` links with individual
function sections. This profile also accepts the initial link before
spare segments appear. Each live section must contain one named global
or weak function that spans it. Its output symbol proposes a placement.
The validator requires all live placements to fit without overlap, checks
their contents, calls and entry, and checks gaps for the supported trap
fill and alignment padding. The placement need not match a fresh link.

The checker verifies the patch load geometry, the read-only unwind mapping,
the search table in PC order and its program header. It allows retired
zero-range records outside the search table. It does not certify unused
read-only capacity or reconstruct the edit history. Mixed data and code
re-placement, stripped re-placement and other padding policies remain
outside this profile.

## Checks

```sh
cargo test --locked -p bald-validate -p bald-validate-elf -p bald-validate-archive -p bald-validate-frames
python3 scripts/kani.py bald-validate
```

The integration tests use GNU as and ld.bfd on x86-64 Linux. The GC unit
test compares reachability with simple paths for all 4,096 combinations
of three nodes, their directed edges and their entry references. The Kani
checks cover selection across three definitions, the PC32/PLT32 decoding
predicate and the byte partition for two fields. They assume decoded records.
See the [roadmap](../../clanker-docs/translation-validation-plan.md) for
open work and the [pilot report](../../clanker-docs/translation-validation-pilot.md)
for the first end-to-end results.

To exercise the real linker, run the existing multi-object survey with the
Rust validator enabled. Use an executable temporary filesystem where Bald
can patch in place. On Linux with an OverlayFS workspace, an executable tmpfs
such as `/dev/shm` can serve as `TMPDIR`.

```sh
cargo build --locked --no-default-features -p bald-elf -p bald-validate
export BALD_INTERNAL_TEST_GC_LINKER="$PWD/target/debug/bald-elf"
export BALD_INTERNAL_TEST_VALIDATOR="$PWD/target/debug/bald-validate"
cargo test --locked -p bald-validate --test gc --test suffix --test archive
python3 scripts/verify-static-link-core.py --linker target/debug/bald-elf --validator target/debug/bald-validate
python3 scripts/verify-validator-edits.py --linker target/debug/bald-elf --validator target/debug/bald-validate
cargo test --locked -p bald-test-support-fuzz --example fuzz-incremental validate_generated_edits -- --ignored
```

The GC command reruns the same fixtures with Bald, including a stripped
image with the right section sizes but the wrong surviving bytes.
The Python driver checks every successful image against the input objects. It
separately requires patch and reuse routes from the linker's statistics.
It also gives the checker the previous executable with the new inputs
after body edits and a transfer of strong ownership. Only a contradiction
counts as a successful negative control.

The edit driver requires the expected full, patch or re-placement route and
checks each image before comparing execution with a fresh GNU link. To
reproduce the historical bad call, add `--broken-linker PATH` pointing to
a separate `bald-elf` built from `8a8ff1c81f` with default features disabled.
The driver checks the final broken image without executing it.

With zlib and Brotli development archives installed, survey additional
GNU-mode workloads with the following command. Unsupported cases are
printed separately. Any contradiction fails the survey.

```sh
python3 scripts/verify-static-gc-libraries.py target/debug/bald-elf --survey-validator target/debug/bald-validate
```
