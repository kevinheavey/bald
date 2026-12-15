# Replaying publications from ELF and object bytes

[The raw corpus](../verification/relr_raw_corpus.py) gives
[the Lean reader](../verification/RelrRawCheck.lean) the paths to the
input objects and each candidate and reference image. The reader
discovers the anchor, slot addresses, record kinds, packing mode and
expected values. The generator also runs the unaltered x86-64 programs
on Linux. They print a PC-relative observation of the runtime anchor
and the actual words. Python checks these against the assembly recipes
independently of the Lean check. The i386 files are checked as bytes.

## Two kinds of failed link

Bald follows the [selected driver's failure policy](../crates/bald-cache-path-policy/src/lib.rs).
Each failure changes one object in a real incremental link. The cases
introduce an undefined strong symbol, duplicate definition, wrong ELF
class, incompatible TLS definition and an absolute 32-bit relocation
invalid in a PIE. A diagnostic from the intended case is required.
The entry object types its ordinary data reference to `west` as
`STT_OBJECT` so that both drivers reject a TLS definition. LLD permits
an untyped reference to bind to TLS.

* With Bald invoked as ld.lld, the output must remain byte-for-byte
  identical. Linux must still run that file and produce the last
  good values. The next edit uses the same output and cache. Lean
  compares the complete file after the refusal to the last checkpoint.
* With Bald invoked as ld.bfd, the output must disappear. Each case has
  its own directory so the verifier can check the absence at replay
  time. An existing file fails the withdrawal check. Once withdrawn,
  the old bytes cannot be reused as evidence of a successful refusal.

The generator checks which link command ran and the result on disk.
The theorem applies to the snapshots presented to the reader.
It does not verify the command invocation or filesystem implementation.

## Histories and controls

For both x86 widths, an input array takes five forms. It can hold only
constants, or a dense or sparse set of pointers at even or odd sites.
A walk exercises all 25 ordered pairs of forms, including transitions
between the same form with new addends. Unchanged users refer to moving
strong and weak definitions. After the walk the exact first two sets
of objects return. The warm link first creates RELR via a fallback,
later shrinks it to zero, then repopulates it.

Each step has four images linked with different input orders. They
include packed and plain Bald output and a separate GNU ld.bfd link.
The x86-64 publication uses a warm cache. The i386 cases use fresh links.
The five withdrawal cases add two files each.

| Local coverage | Count |
| --- | ---: |
| Published candidates and references | 242 images, 10,890 slots |
| Publication groups | 63, including 27 replacements and one fallback |
| Failed links | 5 preserved outputs and 5 withdrawals |
| [Controls](../verification/relr_raw_controls.py) including policy checks | 15 accepted and 43 rejected |

The controls distinguish a changed symbol association from a permutation
of complete symbol rows. They also pair stale objects, candidates and
references. A changed constant is accepted when both input and output
agree on it. An ignored ELF padding byte may change without affecting
the loaded words, but the same change fails a refusal check.

For both widths the generator also reassembles one static relocation
against a different symbol. Subtracting the distance between definitions
from its addend leaves its final value unchanged. The [reuse check](../verification/RelrRawReuse.lean)
accepts the old image. Adding one more byte of displacement or changing
a constant forces a new publication. A full raw audit independently
checks each decision.

[The revision test](../verification/RelrRevisionExamples.lean) consumes
eight additional fresh x86-64 images and matching object sets. Each
has six packed sites, three explicit relatives and four fixed words.
These links use `-z noseparate-code` to keep the reference files small.
The seven transitions change 1, 6, 8, 0, 2, 3 and 4 pointer recipes.
The planner takes its starting image and subsequent object bytes. The
other linked images serve as independent references for the patches.

## Reproduction

Use the [Linux prerequisites](relr-files.md#reproduction-and-evidence)
and run `scripts/check-relr-proof.sh --images`. For a separate run with
the Lean modules already compiled on `LEAN_PATH` and a local linker, use

```sh
python3 verification/relr_raw_corpus.py --linker target/debug/bald-elf
```
