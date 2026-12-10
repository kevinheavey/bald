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

Where the walk's 172 ms (single thread) goes, by cutting it short: iterating
the shard's occurrences over every file (lookahead, symbol load, local id,
row slot) 91 ms; first-occurrence record setup +21; every precedence rule
together +62. Skipping the rules for default-visibility NOTYPE references
alone saved 11 ms. Fused numbering and walk cost their sum single-threaded
(234 ms against 58 + 172): the passes share nothing. So most of the walk is
the sweep itself: each of 16 shards walks every file's occurrence lists and
symbol tables, where Wild reads each file once.

Name categories on Chrome (1.50M): 1.39M (93%) have one definition and no
discarded copy, 105k have a COMDAT copy discarded, ~1.5k only references,
~40 anything else (TLS, COMMON, UNIQUE, variant call convention, typed
references). Nearly all have non-default visibility (`-fvisibility=hidden`),
which merges order-independently.

Revised stage 1: a per-file pass (each file once, full width) computes each
name's state with atomics (first occurrence, first definition and count,
first strong reference, merged visibility, flags); records for the 93% are
built from that state per name; a second per-file pass gathers the other
names' occurrences per shard, in order, and only those replay the rules.
Estimated: ~8-10 ms off Chrome release's ~700 (numbering stays; the walk's
16 ms at 16 tasks becomes ~6-8 ms at full width).

Built (patch `~/bald-patches/per-file-name-states.patch`, i9): numbering,
then one pass per file at full width writing every row's final global and
each name's facts with atomics (`bald-resolve-name-state`), records built
from the facts, and the rules replayed for the rest. Outputs byte-identical
on ten workloads, but resolve 112 ms against 84: allocating the states 3 ms,
the per-file pass 9 ms (~45 ns of thread time per occurrence, no cheaper
than the walk: the random touch of each name's state is the floor in any
structure), gathering 3 ms, and per shard the records and replay 23 ms
(building a record reads its definition's symbol and file at random; the
replay covers 1.2M occurrences, a quarter, since COMDAT names occur often).

Conclusion: resolution is not where Bald loses to Wild. Like for like,
Bald's resolution (~84 ms: COMDAT dedup, phase 1, numbering, walk, finish)
matches Wild's resolve + alternatives + section resolution (~79 ms). Wild
parses every archive member while opening inputs (151 ms) and fills its map
in load (52 ms); Bald parses extracted members inside extract. Input reading
plus member selection and parsing: Bald expand + parse + extract ~281 ms
against Wild's open + load ~203 ms. The front-end gap is there.

Speculative member parsing (Wild parses every member while opening inputs;
patch `~/bald-patches/speculative-member-parse.patch`, i9): Chrome loads
23,821 of its 26,042 archive members (91%; 2,010 of 2,011 archives are
thin). Parsing every lazy member from the start of selection, instead of
when the drain schedules it: outputs identical, extract 152-158 ms against
126-132, link 730 against 706 median (12 rounds). The early parses compete
with selection's setup stages for memory bandwidth (they only looked half
idle), and the drain already schedules its root references' members when it
starts. Not adopted.

Where the remaining gap is (Chrome release, same day). Wild's own input
phase (151 ms) is 76% `osq_lock`: it maps ~43k inputs from many threads and
every `mmap` takes the process's map lock exclusively. Bald reads inputs
instead; mapping every input in Bald made expand 145 -> ~171 ms for no later
gain. 32 threads instead of Bald's default changed nothing (711-723 vs
692-729 ms). Between input reading and the write, page faults are 18.1% of
Bald's non-idle samples (zeroing 6.2%) against Wild's 10.3% (2.1%): about
5.3k of Bald's 6.8k extra samples there, ~35 ms, matching the 12-06 price of
Bald's fresh-memory excess (~40 ms over ~30 structures). The largest single
site is merge dedup's per-fragment result array (~30k faults, 4.3% of the
post-input work). Two fixes measured worse:
- populating that array ahead with `MADV_POPULATE_WRITE` in 2 MiB chunks:
  faults and CPU unchanged (allocation and zeroing are the cost, not the
  trap), wall within noise;
- dropping the array and `Grouped::meta`, dedup writing each fragment's
  `MergeFrag` into its input's table directly: +82k faults, 749 vs 710 ms
  median (patch `~/bald-patches/merge-dedup-direct-tables.patch`). Scattered
  16-byte writes from 32 shards into every input's table fault far worse
  than the sequential copy pass.

## Exact member selection without lld's serial walk (from 2026-12-10)

What the drain decides on Chrome release (its member references, counted in
the walk): 761k references find their provider already loaded, 296k
extract it, 128 find the name defined by another file first; names with
several listed providers carry 43k references and none of them were
defined elsewhere first.

Bounds proof (prototype, patch `~/bald-patches/selection-bounds-prototype.patch`):
an upper bound where every strong reference extracts its provider (lld can
only load a subset) and a lower bound through references to names no other
loaded member or input defines (those extract in every order). Equal bounds
would prove lld's set without order. Chrome: upper 23,838, lld 23,821, lower
23,447 (21 ms unoptimized, one thread). About 400 members depend on order,
so bounds alone always fall back there.

Design: process members in lld's load-time order by time buckets (Dijkstra
with max instead of +): a member's time is the earliest valid reference to
it, `max(provider position, referrer time)`. Each bucket's members expand
in parallel waves; a reference to a single-definer name proposes its
provider; one to a name with several definers checks for a definer with a
strictly earlier time (final once its bucket closed); a definer at the same
time is a tie, and the link falls back to the ordered drain, as the existing
parallel planner does. Each member is processed once, so no relaxation
rounds (the planner's 26 ms) and no global definers index (its 20 ms): the
definers needed are those of loaded members, counted per state cell.

Measured before building it: lld's load times are nearly unique per member.
Of Chrome release's 23,821 extracted members, 13,905 load at their own input
position (each a time of its own), 13,906 distinct times in all, and buckets
of 64 or more members hold only 3,237. Bucketed processing would be about as
serial as the drain, so the design was not built. What the data does show:
the order-sensitive decisions (names with another definer) are ~2% of the
references, and the rest are already cheap in the drain since the split
member walks; a parallel exact planner must still compute load times for
those decisions, which the existing relaxation does at ~70 ms on Chrome.

Open question before stage 2 (the hot/cold split of `Global`, ~840 sites):
what the walk's 200 cycles per occurrence are. Next: measure the walk alone
(single thread, P-core, `perf stat` branch and TLB counters, first-touch
faults on the fresh table) on a captured Chrome resolution input.
