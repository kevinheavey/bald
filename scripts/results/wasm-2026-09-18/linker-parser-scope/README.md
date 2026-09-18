# Linker-specific wasmparser scope estimate

Reviewed at Bald fb93af88, wasmparser fork 0.258.0.

Budget **7,000–10,000 nonblank, non-comment production Rust lines**, or roughly
**11,000–15,000 physical source lines**, for a substantially trimmed upstream
implementation retaining Bald's current Wasm capabilities. The central review
count is 7,999 code-bearing lines / 12,113 physical lines. This replaces the
previous 20–22k physical-line estimate based on whole files.

This is an engineering estimate, not a completed extraction or a proven minimum.

## Source inventory

[The inventory](inventory.json) records non-overlapping inclusive source ranges,
source hashes and both counts. Code-bearing lines exclude blank and comment-only
lines but include declarations, macro tables, attributes and brace-only lines.

| Responsibility | Physical lines | Code-bearing lines |
| --- | ---: | ---: |
| Binary reads, errors, features and section iterators | 1,998 | 1,221 |
| Instruction decoding, opcode definitions, bodies and expressions | 3,801 | 2,736 |
| Section framing and shared-library interfaces | 2,313 | 1,340 |
| Type representation and decoding | 2,266 | 1,520 |
| Recursive-type canonicalization and subtype checks | 1,735 | 1,182 |
| Total | 12,113 | 7,999 |

These slices are a review envelope, not a compilable selection. They still
include unused APIs, unsupported-proposal branches, conditional component code
and incidental test helpers. Extraction also needs new module wiring, collection
replacements and integration code. The range allows approximately 1k code lines
below the envelope for further removal and up to 2k above it for integration and
missed dependencies. That allowance is judgment, not a statistical interval.
Tests, fuzzing, fixtures and a rewrite of wasm-encoder are outside this budget.

## Consumer trace

- bald-wasm-archive/src/archive/frames.rs uses Parser/Chunk/Payload for framing
  and bounded body skipping. archive.rs only consumes custom payloads.
- bald-wasm-dso/src/dso.rs reads interface sections and raw dylink data. Bodies
  are framed and counted. It does not need their instruction validation.
- bald-wasm-parse/src/parse.rs already uses Bald's reader for linking metadata.
  Its direct wasmparser calls decode initializer instructions. Upstream linking,
  relocation, name, producer, coredump, branch-hint and dylink readers are unused
  by these consumers and excluded from this envelope.
- bald-wasm-code-relocs/src/code_relocs.rs decodes locals and operators to find
  type and segment references for transformation. It must advance correctly over
  unrelated scalar, SIMD, atomic and prefixed instructions. Their encoding
  catalogue cannot disappear along with full validation.
- bald-wasm-types/src/elements.rs decodes/reencodes supported constant
  expressions and their type/symbol operands.
- bald-wasm-types/src/types.rs owns cross-object type identity and interning.
  It calls Validator::validate_all on a synthetic type-only module to check
  modern types. The required subset checks recursive references, reference
  kinds, declared supertypes, field/function variance, finality and subtype depth.

The type-check slice includes canonicalization, relevant TypeList infrastructure
and readers/core/types/matches.rs. Counting only the validator directory would
miss that structural matching dependency. Descriptor checking is excluded:
Bald rejects descriptor types before this call. General Validator dispatch,
ModuleState expression validation, function validators, parallel body resources
and operand arity inference are excluded.

Upstream collection abstractions can use existing hashbrown/standard collections.
SnapshotList, used to share immutable types with function validators, can be
simplified; it remains counted conservatively in the review envelope.

## Integration constraints and confidence

Bald uses wasm-encoder's Reencode API for types, instructions and expressions.
Its general implementation references additional parser APIs. Simply deleting
those APIs breaks compilation even if Bald never invokes those methods.
Reaching this estimate requires narrowing that adapter or replacing Bald's few
reencoding operations. This is included in the integration allowance; an
API-compatible drop-in fork would be larger.

The installed fork still contains 40,804 physical source lines; production
compiler dependency files list source files totaling 28,660. Neither number
measures runtime-reachable lines. This audit changes no production code and
claims no speedup. A compilable extraction followed by the GC, partial-link,
DSO, malformed-input and fuzz suites is needed for a verified exact count.
