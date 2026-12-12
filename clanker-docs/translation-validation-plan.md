# A test-time Rust validator for Bald

**Proposal.** Start with a question we can answer from the artifacts alone.
For a successful static x86-64 link, did the loader get the required input
bytes, with each relocation referring to the right definition?

A pass applies to the specified properties of one image and one invocation.
It says nothing about untested links, performance, determinism, diagnostics
or the behavior of the original program. Keep the validator outside the
linker's dependency graph. No new output format or linker flag is needed to start.

## Rust from the first milestone

Start with one workspace package, `crates/bald-validate`, inheriting the
workspace lints. Use safe Rust with `#![forbid(unsafe_code)]` in the library
and binary. Keep file I/O and diagnostics in a thin executable. The library
accepts the intended link settings, an ordered slice of input byte slices
and the output bytes. It returns a verdict with coverage and any discrepancy.
The same library runs in tests and the standalone command.

Keep ELF decoding separate from the rules for binding, placement, load
mapping and relocation fields. Evaluate the `object` crate's low-level
read-only ELF API first. Require raw names, indices, relocation types and
explicit parse errors. Check that every advertised table entry was read.
Use checked ranges and explicit integer widths throughout. Keep the rules
small enough to run directly under Kani without files or subprocesses.

Check the Cargo dependency graph in both directions. The validator must
not import Bald's linker implementation, and shipping linker binaries must
have no dependency on the validator. The existing Python scripts can
generate fixtures and compare results during development. Rust reads the
original artifacts and decides the verdict without Python. Retain existing
regressions and avoid maintaining two implementations of new rules.

## Why start here

On `95ba1e7e51` the existing [compiled chain](../scripts/verify-static-link-core.py)
passed its four combinations of input order and reserved space. In a separate
cold run with GNU as and GCC, the 33 direct objects contained 129 nonempty
allocated contributions and 160 relocations (111 PC32, 32 absolute 64-bit
and 17 PLT32). Both ordinary and stripped executables exited with status 21.
The [reference model](../scripts/static_link_spec.py) checked the ordinary
image and stopped at the missing output symbol table on the stripped one.
The [direct-call experiment](static-calls.md) handles stripped code but
requires a dedicated text load and no initialized data. Closing that gap
would test real compiler output without inventing another fixture language.
These counts describe one toolchain run. Derive them from each input set.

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

## First implementation

1. **Admit a precise link family.** Start with the existing static, little-endian
   ELF64 direct-object cases, ordinary local and default-visible strong and
   weak symbols, `_start`, RELA, and six x86-64 relocation types (`64`, `PC32`,
   `PLT32`, `32`, `32S` and `PC64`).
   Allow strip-all with section headers. Start with the four ordinary output
   sections and cold input-order placement. Preserve the existing narrower
   sectionless call check. Exclude scripts, archives, GC, folding, relaxation
   that rewrites instructions, LTO, TLS, dynamic binding and generated code.
   Have the test driver construct the known command. Do not parse the entire CLI.
2. **Inventory before looking at the result.** Enumerate allocated contributions,
   definitions, references and relocation sites from the ordered input bytes.
   Resolve ordinary names with one transparent rule per name. A unique strong
   definition wins, otherwise the first weak definition wins. Account for
   missing weak names and local references explicitly. Reject successful
   images with duplicate strong definitions or unsatisfied strong demands.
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
| Compiled chain in both orders, stripped and unstripped | Check every input field and contribution, with no symbol-table dependency for stripped code |
| Same inputs at two legal text and data bases | Accept both when free, reject either against the other's fixed-address request |
| Change a field, entry, permission, non-relocated byte or BSS boundary | Reject each for its intended reason |
| Redirect a call and edit the corresponding output symbol to agree | Reject against the input-derived winner, including byte-identical providers |
| Omit the last relocation from the check, repeat another, or reverse weak precedence in a temporary checker copy | Independent small fixtures or coverage checks must fail |
| Unsupported feature or truncated evidence | No pass, with the limiting feature or error identified |

Start with hand-computed examples and the existing negative controls.
Use fresh GNU or LLD links as a cross-check where semantics agree. Treat a
disagreement as something to investigate. Two tools can share a mistake.
Run Kani on the actual Rust checks from the first milestone. Start with
the signed PC32 range and decoded destination, weak versus strong selection
and exact coverage of a short sequence of fields. Use independent wide
arithmetic, exhaustive small cases and deliberately broken implementations
to test the assertions. A proof over decoded records assumes faithful ELF
decoding. Record that boundary and test the reader separately.

## When to add more

1. **Incremental links.** Recheck each accepted edit from the current input
   snapshots and final image. Use the existing moved-function histories.
   Exercise weak promotion, a changed caller, a moved target, refusal and retry.
   Check the actual route separately so a full fallback cannot count as a
   successful patch. Permit legal differences in addresses from a fresh link.
   Cache correctness and crash durability remain separate obligations.
2. **Placement evidence only when necessary.** If finding contributions
   would require reproducing a layout heuristic, first try existing map data.
   [Map rendering](../crates/bald-elf-map/src/lib.rs) can omit folded sections
   and summarize fragments. Missing information cannot authorize a discard.
   For genuinely ambiguous placements, trial a test-only table mapping each
   input occurrence and section index to an output range. Check coverage,
   alignment, order, ownership and contents. Mutate, omit, duplicate, swap
   and replay stale rows. If several placements satisfy the rules, claim
   only that a valid mapping exists. Do not infer internal provenance.
3. **GC before archives or folding.** Derive roots and edges independently.
   Check that the retained set contains all roots and is closed under edges.
   Also require reachability from a root for every retained section. Closure
   alone accepts a detached cycle. Reuse [the GC evidence](static-archive-gc.md).
   Defer archive extraction and folding until their policy and correctness
   claims can each be stated and tested independently.

**Stop rule.** For each extension, write down the observable property, how
to enumerate every obligation, and one wrong output that would fool a weaker
check. If checking it requires duplicating a linker search, ask what small
piece of untrusted evidence removes the search. If the rule still needs a
second implementation of a complex policy, keep it in focused differential
tests and report it as unsupported here. Do not build a generic certificate
framework, a copy of the linker CLI or a multi-format abstraction in advance.
