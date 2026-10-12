# Archive source identity and script candidate indexing

The linker inferred archive membership from parentheses in display names. An ordinary object named `z.o(a)` was therefore compared as an archive/member pair; archive paths containing parentheses were split at the wrong position. Both change input order, payload bytes, and symbol addresses under filename sorting.

Explicit source provenance now survives eager, lazy, thin, whole-archive, start-lib, LTO fallback, pipelined extraction, and inherited COMMON inputs. The GNU ABI flag remains a separate boolean. Parsed object records remain 328 bytes; loaded-input records shrink from 72 to 16 bytes; member records grow from 64 to 72 bytes; LTO records remain 72 bytes.

The regression matrix contains 3,456 comparisons with GNU across ELF classes, partial/full outputs, generated inputs, alignment, sort forms, filename shapes, and input modes. The test fails on both the earlier pushed baseline and updated upstream main. Start-lib comparisons use GNU eager objects with both symbol roots required. The ELF suite passes 766 tests in 36 targets, and the saved release linker passes all 134 script-semantic tests.

Dense buckets of exact script patterns are indexed by full-name hash; short buckets use direct scans. Exact, wildcard-prefix, and unrestricted candidates are merged in script order; the full matcher remains authoritative. A separate oracle checks equivalence to a document-order scan. Empty reference sets avoid PROVIDE hash lookups, and an empty body-assignment index skips body-symbol emission.

`validation.json` records exact sources, binary hashes, checks, record sizes, and measurement scope. Compressed logs include rejected performance confirmations rather than discarding them. The final fixed run uses 192 randomized blocks, nine workloads, identical-binary controls, four pinned workers, and a 0.5% simultaneous regression bound. No unchanged-source confirmation was retried. Later upstream changes are merged and checked separately from the saved measured binaries.

The preceding six correctness fixes and their 4,400-case matrix are documented in [synthetic sorts and note groups](../synthetic-sorts-and-note-groups-2026-10-12/validation.json).

The final confirmation **passes** every candidate and identical-binary control. INFO linking improves by 23.53% and the 6,000-member sorted archive by 1.92%. The largest candidate upper regression bound is 0.4034%, below the 0.5% limit. Input hashes remain unchanged during the run.
