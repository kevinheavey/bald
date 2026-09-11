# Shared interning for Wasm string pools

Baseline: `1f791982`, package `target/dist/bald-wasm-shared-setup-strings`.
Updated package: `target/dist/bald-wasm-interned-strings-final`.

## Change and reuse boundary

Wasm string pooling now uses the existing collision-safe `bald-name-table`
interner with borrowed input bytes and cached hashes. Each input occurrence
records an interned ID alongside its original offset. Output-offset lookup is
a dense vector indexed by that ID.

One reversed sort key is created per distinct string, preserving Wasm's exact
descending reverse-lexical order with efficient slice comparisons. Duplicates
and offset mapping no longer allocate/hash reversed byte vectors. The old
BTreeSet plus reversed-key HashMap implementation is removed.

ELF's sharded deduplication preserves exact fragment identity and alignment;
Wasm additionally merges suffixes. This change reuses the established shared
interning engine while retaining Wasm's layout policy. ELF's resolver, dedup
loop, and offset radix are unchanged.

## Correctness

A regression compares the new pool against the previous reversed-key algorithm
across 32 input sets, checking exact output bytes and every input byte offset.
It includes duplicate strings, nested suffixes, empty strings, non-UTF-8 bytes,
end-of-section offsets, and rejected offsets past the input end. Shared
name-table tests cover collision-safe equality and table growth.

## Performance method

Correctness tests and builds complete before measurements. Seven alternating
instruction samples and seven separately timed samples use two threads, fresh
outputs, and warm inputs. Final measurements pin both binaries to CPUs 0 and 1
with `taskset -c 0,1`; an initial unpinned run had bimodal timing samples. Compilation and Node execution are outside the samples.

The standalone corpus has four objects with 2000 strings each, covering short
duplicates, long duplicates with common suffixes, and long strings unique across
objects. Both outputs use the same filename, are compared byte-for-byte, and
execute in Node with the expected result. The SDK comparisons use C++ and
exceptions, with matched bald/LLD arguments and runtime checks.

## Results

Times are medians in milliseconds, with both binaries pinned to CPUs 0 and 1.

| Fixture | Before ms | After ms | Before instructions | After instructions | Instructions saved |
| --- | ---: | ---: | ---: | ---: | ---: |
| duplicate_short | 14.49 | 13.70 | 150,553,589 | 139,285,710 | 7.5% |
| duplicate_long | 17.27 | 15.30 | 175,361,074 | 148,670,993 | 15.2% |
| unique_long | 21.77 | 18.35 | 194,124,315 | 160,327,060 | 17.4% |
| SDK cpp | 33.72 | 33.82 | 264,909,552 | 264,754,778 | 0.1% |
| SDK exceptions | 48.00 | 48.04 | 402,735,215 | 402,422,815 | 0.1% |

The string-heavy fixtures improve by 5–16% in elapsed time and 8–17% in
instructions. The ordinary SDK fixtures are essentially unchanged. This is
evidence for these string-pooling shapes, not a general linker speedup.
All standalone outputs are byte-identical to baseline and execute correctly
in Node; SDK output sizes and runtime behavior are unchanged.

Validation completed: 10 unit tests across Wasm and the shared interner, all
146 Wasm regressions, the mergeable-string/suffix test through unified bald,
all 33 SDK cases plus both signature-recovery cases, clippy, formatting,
Python syntax, and whitespace checks.

Raw data: [standalone corpus](interned-string-pools.json),
[reproduction script](interned-string-pools.py),
[SDK before](interned-string-pools-sdk-before.json),
[SDK after](interned-string-pools-sdk-after.json).
