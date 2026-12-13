# Roadmap for Bald's test-time Rust validator

**Milestone reached.** The Rust validator caught the
[lost callee regression](../crates/bald/tests/incremental_relinks/elf_replace_gc_survivors.rs)
fixed in `3cfb355188`. After two edits the path `_start → weak f10 → f19`
still existed. In the [history replay](../scripts/verify-validator-edits.py)
the pre-fix linker moved `f19` to `0x254000` and updated its symbol, but the
call in `f10` still targeted `0x20101a`. The validator rejected the PLT32
field at `0x201011`. It accepted each step on the fixed linker. Addresses
are observations from one Linux x86-64 run with GCC 14.2. The driver adds
padding to the initial entry so the next edit fits and both edits take
the incremental re-placement route.

## Evidence and next work

* [Compiler matrix](../scripts/verify-static-link-core.py) — all 32 cold
  variants below pass, up from eight. The survey checks 430 successful
  images overall, plus five deliberate corruptions and 18 stale images.
  Temporary checker variants that skipped the last field, chose the last
  weak definition or rooted a detached cycle all failed tests.
* [Incremental edits](../scripts/verify-validator-edits.py) — four histories
  exercised five full links, eight re-placements and one patch. Cases cover
  the weak caller, cycle removal and return, a strong owner transfer and
  archive member retirement, restoration and rebuild. The optional historical
  run used `8a8ff1c81f`. [Fuzzer seeds](../crates/bald-test-support-fuzz/examples/fuzz-incremental/main.rs)
  22, 38 and 68 added nine code-only images from three generated histories.
* [Archives](../crates/bald-validate-archive/src/lib.rs) — regular indexed GNU
  mode only. An independent comparison with GNU ld agreed on member order
  for all 512 combinations of three initial demands and six cross-member
  edges among three distinct providers.
* [Library survey](../scripts/verify-static-gc-libraries.py) — two of 14
  GNU images passed, both after the zlib member was retired. No image with
  active zlib or Brotli code passed. Six cases first hit mergeable strings,
  four hit GNU property notes, and two retired Brotli images shared a
  read-only load with data and unwind records. These are first blockers,
  so removing one may expose another.

Next, isolate a cold real-library link and inventory all blockers before
adding rules. Prioritize checking mergeable strings by input byte ranges
and references, including suffix sharing. Keep the merged addresses as
untrusted evidence. A pass on one library still requires accounting for
its other live data, metadata and relocations. The existing general
moved-function differential suite covers mixed data and code outside
the current re-placement profile. See the [commands and precise limits](../crates/bald-validate/README.md).

For each successful link in scope, can we account for the required input
bytes at their loaded addresses, with every relocation referring to the
right definition? A pass applies to one invocation and one image. It
doesn't certify the cache, the route taken, performance or program behavior.
Keep execution tests, differential links and [production Kani proofs](kani-roadmap.md)
as separate evidence.

## Original baseline

The [Rust library and command](../crates/bald-validate/README.md) support
static x86-64 ELF direct objects, six relocation kinds, stripped images
with section headers, standard reserved text slots and GC from `_start`
and explicit retain roots. The [ELF reader](../crates/bald-validate-elf/src/lib.rs)
uses the low-level `object` API. Neither package depends on linker code.
The [static survey](../scripts/verify-static-link-core.py) with `--validator`
checked 402 successful images and rejected 18 stale ones at `08d66fc5a4`.
Those results cover the non-GC survey. The [GC tests](../crates/bald-validate/tests/gc.rs)
also passed with both GNU ld and Bald.

A local experiment used the survey's 33-object `compiled_chain` with GCC
14.2, Bald from `0ce26f548e` and the validator from `08d66fc5a4`. Each row
used both object orders, GC on and off, stripped and unstripped, with
`--no-incremental --build-id=none`. All 32 links succeeded.

| Compiler flags appended to the fixture | Validator passes | First unsupported section |
| --- | ---: | --- |
| None | 8/8 | — |
| `-ffunction-sections -fdata-sections` | 0/8 | `.text.stage0` or `.text.stage31` |
| `-fasynchronous-unwind-tables` | 0/8 | `.eh_frame` |
| All three flags | 0/8 | `.text.stage0` or `.text.stage31` |

The first row checked 129 contributions and 160 fields without GC, 112
and 143 with GC. Derive obligations from the inputs on each toolchain.
The other 24 results measure gaps in the checker. They provide no evidence
of bad linker output. This matrix measures one fixture's coverage only.

## Milestone acceptance criteria

### 1. Make the baseline repeatable and test the checker itself

Add the 32 cold cases above to the `compiled_chain` driver. Keep the
existing incremental runs. Record the verdict and first unsupported
feature for each case. Require all eight baseline passes. Promote each
newly supported case to a required test so shrinking support fails the run. Exercise the real
Bald binary in a Linux verification job using the commands in the README.

Run the existing image corruptions through Rust as well as the Python
reference. Require a contradiction for the intended reason. An unsupported
verdict, crash or timeout cannot satisfy a negative test. Temporarily break
the checker by skipping a relocation, reversing weak precedence and
retaining a detached cycle. Require each fault to fail a test.

### 2. Check per-function and per-data sections

Keep the original object occurrence and section index through GC. Only
then group ordinary suffixed input sections into their output families.
Specify the admitted ordering and alignment. Keep special ordering,
mergeable data, COMDAT and scripts outside this first rule. Reject swaps
of equal-sized bodies, a dropped live section, a retained dead cycle and
a call redirected to an identical body. Require all 16 cases without
unwind tables from step 1 to pass, including stripped GC links.

### 3. Check the unwind records used by the fixture

Start with the compiler's observed `.eh_frame` encodings. Relate each live
input frame description to the correct output code range, common record
and unwind instructions. Allow equivalent sharing of common records.
Require dead ranges to disappear. Check missing, duplicate, stale and
misdirected records. Keep unknown encodings and generated lookup headers
unsupported until their own obligations are covered. Require all 32 cold
images from step 1 to pass. General exception handling remains
outside this claim.

### 4. Replay the lost callee and other edits

Check the initial link and both edits against current input snapshots.
Require the fixed output to pass and the old broken image to contradict
the inputs. If the old build is unavailable, remove or redirect the live
target in a controlled fixture and record that the historical replay is
still open. Check the actual incremental route from statistics separately.
A full relink can pass image validation without exercising the patch.

Reuse [moved-function histories](static-relink-closure.md) and the
[static incremental fuzzer](../crates/bald-test-support-fuzz/examples/fuzz-incremental/main.rs).
Start with deterministic seeds in scope. Include removal and restoration
of the last edge into a cycle, a change of strong owner and a stale image
after a body edit. Keep fresh-link comparisons and execution checks.

If legal placements no longer follow standard slots, try existing maps
first. Only if needed, trial a test-only list of input sections and output
ranges. Check completeness against the independently derived live set,
alignment, permitted order, disjointness, bytes and fixups. Delete, repeat,
swap and replay stale rows. A missing row can never justify a discard.
For indistinguishable placements claim only that a valid mapping exists.

### 5. Add regular archives once direct-object histories work

Start with ordinary positional archives in GNU mode. Identify members by
archive occurrence and member offset. Check the outstanding demand at
extraction, eligible providers in order and the absence of skipped demands.
Selection precedes GC. A reference in a section later discarded can pull
a member, while a weak undefined name alone cannot. Exercise cascading
pulls, duplicate definitions and member retirement and restoration with the
[archive histories](static-archive-gc.md). Require a wrong same-sized
provider and a stale member after a rebuild to fail. Treat LLD backward
references, groups and thin archives as separate extensions.

Then measure blockers in the [zlib and Brotli workloads](../scripts/verify-static-gc-libraries.py).
Choose the next extension from real unsupported links and observed faults.
Leave folding, PIE, dynamic binding, TLS, other architectures and formats
for separate decisions.

## Design limits

Keep validation in safe Rust outside the production dependency graph.
Use the test driver for fixture generation and known invocation options.
Keep the verdict independent of Python, other linkers and executing the
image. Run bounded proofs on small semantic predicates. Use independent
examples, mutations and differential tests for parsing and composition.

For each extension, identify an observable obligation, how to enumerate
it from the inputs and a wrong image that could fool a weaker check.
If checking a choice requires repeating a complex linker search, ask for
the smallest piece of untrusted evidence that removes the search. If the
evidence cannot be checked simply, report the case as unsupported.

## What the checker may trust

* The test driver supplies the intended mode, ordered input snapshots,
  requested entry and any fixed addresses. Identify files by occurrence in
  the command, sections and symbols by their input table indices. Preserve
  raw name bytes. Capture the same immutable inputs for linking and checking.
* The executable, linker maps, caches and any future hints are claims to
  check. They cannot decide which obligations exist. An output symbol value
  cannot establish its own correctness. Never run the image to decide a pass.
* The trusted code includes the invocation adapter, binary readers and
  semantic checks. Audit the admitted paths for bounds, truncation,
  name handling and implicit defaults. Compare selected parses against
  binutils on the corpus. A shared reader bug could otherwise affect several
  checks at once.

## Review checklist for each link family

1. **Admit a precise link family.** The baseline uses static, little-endian
   ELF64 direct-object cases, ordinary local and default-visible strong and
   weak symbols, `_start`, RELA, and six x86-64 relocation types (`64`, `PC32`,
   `PLT32`, `32`, `32S` and `PC64`).
   Allow strip-all with section headers. Check the four ordinary output
   sections, the chosen placement policy and any GC roots. Preserve the
   narrower [sectionless call check](static-calls.md).
   Have the test driver construct the known command. Do not parse the entire CLI.
2. **Inventory before looking at the result.** Enumerate allocated contributions,
   definitions, references and relocation sites from the ordered input bytes.
   Resolve ordinary names with one transparent rule per name. A unique strong
   definition wins, otherwise the first weak definition wins. Account for
   missing weak names and local references explicitly. Reject duplicate
   strong definitions across selected objects and unresolved strong references
   in live sections.
   Reject unsupported field overlaps instead of silently applying writes in order.
3. **Check the supplied placement.** Use observed section bases where layout
   is free. Enforce requested addresses, contribution order and alignment,
   disjoint extents, page permissions, file bounds and BSS zero fill. Check
   program headers against section claims. Check the entry through its input
   definition. Account for every allocated output range within the profile,
   including headers, permissible alignment gaps and zero fill. Reject
   unexplained allocated content. Never search for a better placement.
4. **Check what the loader sees.** Compare unchanged byte runs directly.
   At each field use input symbol identity, addend, observed placement and
   the ABI's width, signedness and overflow rules to check the loaded bytes.
   For calls also decode the destination from the following instruction.
   Report the input occurrence, section, offset, binding, expected value and
   observed bytes on disagreement. A wrong destination remains wrong even
   when both functions have identical bodies.
5. **Keep metadata checks separate.** Check the loaded image independently
   of the unstripped symbol table. Require symbols when the
   invocation calls for them. A missing table must never switch a failing
   unstripped check into a passing stripped one.

The result should distinguish a **pass**, a **contradiction** and an
**unsupported case**. A crash, timeout or incomplete scan is a checker error.
Only a pass counts in a required test. Report counts of expected and checked
sections, fields and bytes. Match identities and ranges, since a duplicated
row can hide an omission even when counts agree.

## How to earn confidence in the checker

| Experiment | Required result |
| --- | --- |
| Existing unstripped matrix, including local symbols | Preserve all checks and rejection cases |
| Compiled chain in both orders, stripped and unstripped | Check every live input field and contribution independently of output symbols |
| Same inputs at two legal text and data bases | Accept both when free, reject either against the other's fixed-address request |
| Change a field, entry, permission, non-relocated byte or BSS boundary | Reject each for its intended reason |
| Redirect a call and edit the corresponding output symbol to agree | Reject against the input-derived winner, including byte-identical providers |
| Omit the last relocation from the check, repeat another, or reverse weak precedence in a temporary checker copy | Independent small fixtures or coverage checks must fail |
| Unsupported feature or truncated evidence | No pass, with the limiting feature or error identified |

Start with hand-computed examples and the existing negative controls.
Use fresh GNU or LLD links as a cross-check where semantics agree. Treat a
disagreement as something to investigate. Two tools can share a mistake.
The existing Kani checks cover the PC32/PLT32 predicate, selection among
three definitions and byte partitioning for two fields. The GC traversal
has an exhaustive native test on three nodes. Extend these checks when a
new predicate admits a small independent specification. A proof over
decoded records assumes faithful ELF decoding. Test the reader separately.
