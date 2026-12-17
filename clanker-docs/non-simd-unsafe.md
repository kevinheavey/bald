# Non-SIMD unsafe Rust inventory

[The inventory](non-simd-unsafe.csv) lists 1,114 explicit `unsafe { ... }`
blocks across 247 crates and 318 files at
[`ccc1667ccd`](https://github.com/kevinheavey/bald/tree/ccc1667ccd8c32f48cf9e241a4f99825056143a3).
The review looked for safe replacements that preserve performance.

## Dividing the review

Assign agents disjoint crates or paths to avoid overlapping edits. Use
`reason` to find related work and cite row IDs when reporting findings.
For example, IDs 720–746 cover two relocation write helpers and 25 callers.
Review those together. IDs 749, 752 and 753 have additional local guards.

From the repository root, list the 22 initial candidates with their locations
and suggested changes using Python's CSV reader.

```sh
python3 - <<'PY'
import csv
with open("clanker-docs/non-simd-unsafe.csv", newline="") as inventory:
    for row in csv.DictReader(inventory):
        if row["assessment"] in {"existing-safe-api", "isolated-codegen"}:
            print(row["id"], f'{row["path"]}:{row["line"]}', row["finding"])
PY
```

IDs refer to this snapshot. Lines and byte columns start at one. Several
blocks can share a line. Use the function and path to relocate a block on
a newer revision, or run `git show ccc1667ccd:<path>` to see the original.
The function field is empty when no enclosing function was identified.

## Reading the assessments

| Assessment | Blocks | Evidence or next step |
|---|---:|---|
| `existing-safe-api` | 7 | Owned values fit an existing safe wrapper that delegates to the same implementation. |
| `isolated-codegen` | 15 | Optimized examples showed no extra work. Verify in the real caller. |
| `partial-only` | 1 | One operation can move outside a block that still needs unsafe code. |
| `correctness-review` | 1 | Check the release-mode nonzero invariant in the public safe constructor at ID 433. |
| `inspect-next` | 7 | Specific idea with no performance check yet. |
| `shared-helper-review` | 33 | Review the helper contract with its callers. |
| `measured-tradeoff` | 3 | A trial rewrite added checks or slowed the bulk hash loop. |
| `boundary` | 586 | Foreign interface or mapping with no specific change proposed. Safe wrappers may exist. |
| `unassessed` | 461 | Classified by purpose only. |

Compiler comparisons used Rust 1.100.0 on x86-64 Linux with optimization,
including reduced examples and representative layouts. No end-to-end link
benchmark or cross-target comparison was run for this inventory.

## Primary reason

Each block has one manually assigned reason, even when it does several
things. Direct calls to OS mapping functions count under `ffi`. Mapping
wrappers and views count under `mapping`.

| Reason | Blocks | Purpose |
|---|---:|---|
| `ffi` | 376 | Direct foreign calls, including calls through function pointers |
| `abi` | 135 | Handles, callbacks, foreign data and symbol conversions |
| `lifetime` | 93 | Retained borrows, recovered references and lifetime conversions |
| `parallel` | 88 | Shared buffers, output ranges and scatter operations |
| `init` | 81 | Uninitialized storage and exposing initialized values |
| `mapping` | 79 | Creating, resizing or viewing memory mappings |
| `allocator` | 74 | Allocation, alignment, arena internals and teardown |
| `bytes` | 52 | Scalar loads, stores and copies |
| `lookup` | 34 | Unchecked indexing, unwraps and prepared lookups |
| `hardware` | 23 | Prefetch, page preparation, memory advice and scalar CPU features |
| `process` | 22 | Synchronization, shared state and process lifetime |
| `text` | 18 | UTF-8 and native path encodings |
| `lengths` | 16 | Arena allocations with previously validated lengths |
| `layout` | 13 | Representation changes and atomic views |
| `invariant` | 10 | Nonzero IDs and validated ranges |

The source scan covered production Rust under `crates/` across platforms.
It counted macro bodies as written, before expansion. It excluded tests,
proofs, benchmarks, build tooling, SIMD implementations and their dispatch.
It also excluded declarations such as `unsafe fn`, `unsafe impl` and
function pointer types. Counts measure source sites, with no weighting for
frequency, risk or number of operations within a block.
