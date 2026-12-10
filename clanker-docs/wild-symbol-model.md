# Wild's symbol model, end to end (branch `rewrite/wild-symbol-model`, from 2026-12-10)

Earlier attempts (`middle-end-redesign.md`) moved one consumer at a time to
Wild's model while every phase still read `Global`, and judged each step
alone: each paid for both structures and was dropped. This branch is judged
only at the end, against main and Wild: byte-identical outputs, the full
test suites, alternating suite timings. Intermediate steps may be slower.

## What Wild does (source: libwild `symbol_db.rs`, `resolution.rs`, `layout.rs`)

- Every ELF symbol of every input has a dense `SymbolId` (file ranges in
  input order). Per-symbol state is three `u32` arrays: definition, file,
  flags.
- One name map holds definitions only (first in command-line order wins),
  filled per bucket in parallel. Duplicates go to an alternatives list
  resolved later, only for those names.
- Each undefined reference is one probe; it writes the definition's id and
  ORs flags (visibility, `HAS_NON_IR_REF`) into the definition's word.
- GC and layout read the per-symbol arrays per file, in file order.

## Bald on Chrome release (no ICF, i9, 2026-12-10)

- Front end: extract ~127 + resolve ~84 + gc ~14 ms against Wild's
  load 52 + resolve 30 + alternatives 14 + section resolution 35 ms.
- Resolution's name passes: 1.50M names, 4.74M occurrences in loaded files
  (2.59M definitions, 2.15M references). Numbering (closure #6) 18.5 ms and
  the precedence walk (closure #7) 16 ms, each 16 tasks wide (one per name
  shard) while 8+ workers idle; ~10% of the walk's loads miss L3, so it is
  mostly branchy work per occurrence on 64-byte `Global` records.
- Layout's per-symbol passes are about Wild's cost already (Wild's
  "Assign symbol addresses" 29 ms).

## Stages

1. Resolution in one full-width pass with cheap per-occurrence work: the
   common occurrence (a default-visibility reference, or a name's only
   plain definition) does no precedence work; rules (visibility merge, TLS,
   commons, lost COMDAT copies, UNIQUE, duplicates, positional history)
   run only for names whose occurrences need them, in (file, symbol) order
   as now. Same `Resolution` out, so consumers are untouched.
2. Records from the per-row arrays: `Global`'s hot fields split from cold
   ones; per-row definition ids where consumers can read them.
3. Consumers by phase (GC, dynamic, layout, output) onto the per-row arrays;
   remove what no longer has readers.

Each stage keeps outputs byte-identical to main.

## Log

2026-12-10, Chrome release, i9 (outputs byte-identical in every variant):
- Fused numbering into the precedence walk (one pass per shard, names
  numbered at first sight, shard tables concatenated after): walk 30-35 ms
  against 18.5 + 16 for the two passes, plus 8-10 ms to concatenate the
  shard tables (96 MB) and rebase 4.7M row slots. Resolve 92 ms against 86.
  The passes' cost is per occurrence, not per pass. Patch:
  `~/bald-patches/fused-numbering-walk.patch` (i9).
- Cycles (both core types): the walk ~200 cycles per occurrence, numbering
  ~90. The walk's annotation charges ~30% to first loads from a name's
  `Global` (56 bytes) and ~14% to the per-shard scan for undefined names.
- Prefetching each occurrence's `Global` six occurrences ahead (keyed and
  unkeyed) changed nothing (resolve 86-92 against 83-91 ms): the charged
  cycles are not memory latency a prefetch hides.

Measured alone (same day): single-threaded on one P-core the walk takes
172 ms (36 ns, ~210 instructions per occurrence at IPC ~2.3; 0.8 branch
misses, 0.18 L3 misses, 0.2 TLB walks each) and numbering 58 ms (12 ns,
~58 instructions). The walk scales: 45 ms at 4 threads, 28 at 8, 16 with
its 16 shard tasks. Its instructions spread thin: the lookahead ~20%, the
COMDAT-discard test ~8% (also run for undefined symbols, which no group
discards), first-occurrence setup ~10%, the name pointer rebuilt for every
occurrence ~3.5%, loop overhead ~25%. Skipping the discard and exclude tests
for undefined symbols and the name rebuild cut the walk's instructions 5%
and its time not measurably (15.7 vs 15.8 ms minimum, 6 runs).

So numbering already costs about Wild's whole per-row work (one hash
probe), and the walk is the extra: it must mostly disappear, as in Wild,
not get cheaper. Design (stage 1, revised): numbering keeps a small summary
per name as it visits every occurrence (definitions seen, the first one,
the first strong reference, whether every occurrence is plain: default
visibility, no TLS or variant call convention, not COMMON, UNIQUE, wrapped,
excluded or in a discarded group). A plain name's record is built from its
summary; the rule walk visits only the other names' occurrences, in
(file, symbol) order as now.

Open question before stage 2 (the hot/cold split of `Global`, ~840 sites):
what the walk's 200 cycles per occurrence are. Next: measure the walk alone
(single thread, P-core, `perf stat` branch and TLB counters, first-touch
faults on the fresh table) on a captured Chrome resolution input.
