# Middle-end redesign: what Wild does with less work

Status: plan, reopened 2026-12-05. The first draft (2026-11-09, Chrome and
ClickHouse) was never committed. Its two prototypes were slower and the work
stopped. Zed's debug link adds evidence, and the stages below are smaller.

## Evidence

Zed debug link on a 16-core/32-thread Ryzen 9 7950X3D, Bald `53b0fd642e`:
Bald ~956 ms, Wild 0.11 ~890 ms, Mold ~1830 ms. Wild is faster at equal
thread counts too (16 threads: 917 against 1012 ms before the GOTPCREL change;
8 threads: 1056 against 1132), so the lead is not just SMT.

Wild skips no work: every `.debug_*` section has the same size as Bald's, and
`.text` differs by 26 KB. Where its output differed, Wild did less: Bald kept
1.44M GOT slots and relative relocations for rustc's plain `GOTPCREL` calls.
`97f8a89e02` relaxes those as GNU ld and Wild do (Zed -7.3%).

At 8 threads (no SMT effects), stage times in ms:

| Work | Wild | Bald |
|---|---:|---:|
| Open inputs, read symbols | ~111 | ~136 (startup + expand) |
| Archive selection, symbol and section resolution | ~168 | ~349 (extract + resolve) |
| GC and layout | ~265 | ~316 |
| Write | ~497 | ~411 |

Bald CPU in extraction and resolution on Zed is ~5.2 s against at most ~1.3 s
for Wild:

- 0.93 s: the resolution shard tables (`bald-resolve-shards`), which intern
  every loaded global again.
- 0.77 s: the archive name table (`bald-resolve-lazy-table`), built over the
  same names first.
- 0.65 s relocation decoding, 0.49 s GC precomputation, 0.43 s section
  classification. All of these run for every loaded member before GC.

Wild hashes each defined name once into one table. Undefined symbols look
names up there. Wild reads raw relocations only when its GC walk reaches a
section, and sets GOT, PLT and dynamic-relocation demand in that walk.

## Constraints

- Output stays deterministic at every thread count. Behaviour stays LLD's or
  GNU ld's for the driver (see output-order-policy.md).
- Each stage ships on its own. It needs byte-identical README outputs,
  unless the stage changes layout on purpose, plus the full suite and paired
  timings on Zed and at least Chrome release, Chrome debug and ClickHouse.
- A stage that measures as noise is dropped, not stacked.

## Stages

### A. Resolve archive members through the archive table

Every loaded member's symbols already carry an `EntryRef` into the archive
name table (`ResolvedMembers`, computed in parallel). Resolution can map each
archive-table ordinal to its global ID in a dense array instead of hashing and
probing the name into a shard table again. Names the table lacks (eager
objects' own names, undefined-only names) keep the shard path.

Go/no-go first: measure what share of `resolve_mid_exclusions` is the probe,
as opposed to writing `Global` records and applying precedence. Global-ID
order must stay first-occurrence order within each shard, because output
order depends on it.

Result (2026-12-05): no-go. On Zed, `resolve_mid_exclusions` is ~500 ms of
CPU in total, 342 ms of it the loop's own code. The hash probe is ~25% of that
(~84 ms), and rebuilding names from the string table another ~21%. Even
removing both is ~100 ms of CPU: ~6 ms of wall time at 16 threads, ~25 ms at
4, before the cost of the extra archive-table lookup per symbol.

### B. Decode relocations on demand

Keep relocations in their input form until GC reaches a section. Then decode
them, reuse the decoded form in the layout scan, and skip unreached sections
entirely. The 2026-11-09 lazy-GC prototype was byte-identical but doubled GC
time (64 to 122 ms): its per-relocation target resolution lost to
precompute's dense target table. A retry has to keep a dense per-file target
table and decode in the GC worker that first reaches each section.

Measured 2026-12-05 on Zed: loaded members carry 32.3M relocations, and only
2.95M (9%) are in sections GC discards. Debug-section relocations are already
left until write. "Decoding" is in fact `bald-input-relocations` mapping
tables and validating symbol indices for allocated sections. Laziness alone
saves at most that 9%, so B is folded into C.

### C. One read of each allocated relocation before write

Bald reads each allocated relocation three times before write:

- validation at extraction: 0.65 s of CPU on Zed;
- GC precomputation of dense per-file targets: 0.49 s;
- the layout demand scan for GOT, PLT and dynamic relocations
  (`bald-reloc-scan-*`): ~0.35 s.

Wild reads them once, in its GC walk. The layout scan needs resolution
results (preemptibility, global flags), so it cannot simply move to
extraction. Instead, the extraction pass would emit one compact record per
allocated relocation: type class, dense target, offset. GC and the layout
scan would then read that record instead of the input tables. Go/no-go: build
the record in the existing validation pass, port the layout scan's x86-64
path to read it, and measure. Upper bound on Zed is ~0.6-0.8 s of CPU, about
40-50 ms of wall time at 16 threads.

Result (2026-12-05): no-go before building. Split by pass on Zed (CPU):
validation 376 ms, GC precompute 573 ms, GC mark 389 ms, layout scan 648 ms,
almost all user time (file-page faults ~90 ms in total). The cost is
per-relocation logic: classification, instruction checks and GOT bookkeeping,
which need resolution results and stay in any fused design. GC mark and the
layout scan both already run after resolution, so fusion saves only the second
read of live relocations and per-section setup: ~0.2 s of CPU, ~12 ms at 16
threads. Wild's equivalent pass ("merge strings and traverse reference graph",
~96 ms at ~30 threads) spends comparable CPU.

Measured afterwards (pass run twice, paired wall-time delta, Zed): layout
scan +80 ms at 16 threads and +47 ms at 4; GC precompute +48 ms at 16 (its
pipelining is already worth ~42 ms). In place, the scan runs ~35-45 ms at
full width with no serial tail. So fusion's ceiling is the scan's whole cost,
~40-50 ms, and it saves only part of that. A real prototype also has to move
global-flag computation, and the output-section facts the scan needs, ahead
of GC, and restore GOT order after GC's nondeterministic traversal: well over
a week before a first measurement.

The same scan costs ~3x the CPU at 16 threads (~648 ms) as at 4 (~190 ms).
Bald's passes inflate under high thread counts (fresh-memory faults, lock
and cache contention). That, rather than pass count, looks like the
structural difference from Wild, which scales to all 32 threads.

A cheaper variant of stage A was also examined. It would record each
definition's archive-table entry during the build to skip its later lookup.
It fails because entries carry provider flags (multi, duplicate) that change
as later members insert, so the recorded copies would need a fix-up pass that
costs about as much as the lookups. Only a unified table, which reads flags
from the table, avoids that: ~0.3-0.4 s of CPU on Zed (~20-25 ms at 16
threads, ~75-100 ms at 4).

## Diagnosis: memory traffic, not work (2026-12-05)

Whole Zed links with `--no-fork`, hardware counters:

| | Instructions | User cycles | IPC | DRAM fills | L2-miss fills | Peak RSS |
|---|---:|---:|---:|---:|---:|---:|
| Bald, 4 threads | 32.4 G | 23.5 G | 1.37 | 13.5 GB | 56 GB | |
| Wild, 4 threads | 30.5 G | 24.3 G | 1.25 | 10.0 GB | 39 GB | |
| Bald, 16 threads | 32.9 G | 57 G | 0.58 | 17.5 GB | 61 GB | 8.35 GB |
| Wild, 16 threads | 30.7 G | 37 G | 0.82 | 11.9 GB | 41 GB | 6.32 GB |

Bald executes no more instructions than Wild. Its IPC collapses at 16 threads
in every function, simple input-streaming routines (`memchr`, `strlen`)
included, which points to saturated memory bandwidth. Bald moves ~50% more
data through the caches and DRAM. The largest single DRAM consumer is the
kernel zeroing fresh anonymous pages (`clear_page_erms`, 1.9 GB, 11%). Bald's
peak RSS is ~2 GB above Wild's, with 37% more minor faults.

Pinning shows the same thing. At 8 threads on the 96 MB V-cache chiplet, Wild
leads by 11%. Wild's best placement (16 threads on that chiplet with SMT
siblings, 848 ms) makes Bald slower than spreading across both chiplets.

So the lever is bytes: how much fresh memory Bald allocates and how long it
lives. Fusing passes or shaving per-item work does not move it. Next step: a
census of Bald's anonymous memory by structure and lifetime on Zed. Then
shrink or recycle the largest transient structures between phases, and
measure DRAM fills and 16-thread wall time.

## Memory census (2026-12-05)

Fresh pages on Zed at 16 threads, from `kmem:mm_page_alloc` with call stacks
(tools: /root/scratch/rustlinks/tools/census2.py):

| | Anonymous | Page cache (mostly the output) |
|---|---:|---:|
| Bald | 3.25 GB | 1.35 GB |
| Wild | 0.52 GB (+0.46 GB uncategorized) | 1.39 GB |

Bald's anonymous memory is spread flat over about 30 structures, none above
7%. Largest, in GB: write jobs 0.22, archive summaries (`scan_member_impl`)
0.22, GC precompute 0.19, local symbol tables 0.18, address assignment 0.18
(+0.09 fast global records), resolution shards 0.17 (+0.07 phase 1, +0.09
merge), archive name table 0.17 (+0.13 provider metadata, +0.06 providers),
section packing 0.11 (+0.08 bins), `.eh_frame` records 0.09, relocation
tables 0.08, code fill 0.08.

Every structure lives until the link ends, because arenas never free. About
1.4 GB belongs to extraction, resolution and GC and is dead before layout. A
similar ~1.2 GB is then freshly allocated by layout and write. Two directions
follow:

1. Recycling: let layout and write reuse memory that front-end structures no
   longer need. This saves about a third of the fresh pages (kernel zeroing,
   faults). It needs those structures to stop borrowing for the whole link.
2. Diet: give the largest structures Wild-like compact forms (dense IDs,
   no copies of input data). This is per structure, and each is worth a few
   percent of the total.

Cost check: an experimental build that touched N MB of extra fresh memory
in parallel at the start of layout (written once, sequentially: the
cheapest pattern) made Zed slower by +33 ms for 512 MB and +52 ms for 1 GB
at default threads, and +52 ms for 1 GB at 4 threads. Fresh memory costs
at least ~50 ms per GB, ~5% of the link. Bald's ~2.3-2.7 GB excess over Wild
alone accounts for ~115-135 ms, more than the whole Zed gap (~70 ms).
Recycling the ~1.2 GB that layout and write allocate after the front end's
data is dead should be worth ~60 ms (~6%) or more.

### Recycling, step 1: magazine blocks across threads

Faults by address and phase (perf `exceptions:page_fault_user` against the
process's mappings) split layout's and write's ~1.4 GB of fresh anonymous
memory into ~0.47 GB of magazine heap, ~0.53 GB of arena blocks and ~0.42 GB
of large glibc blocks. Counting magazine free lists showed the heap problem
directly. At the end of GC, 866 MB of the 1032 MB carved was idle in free
lists: resolution's 252 MB of 16 MiB blocks, extraction's 138 MB of 4 MiB
blocks, and many smaller ones. Yet layout carved 285 MB fresh and write 193
MB, partly in the same 32 MiB class that sat idle on other threads, because
free lists were per thread.

On Linux, classes of 2 MiB and more now share mutex-protected lists (Windows
already shared from 32 KiB). A miss splits the smallest idle larger block,
and a thread's next 2 MiB carve chunk comes from those lists before the
region grows. Carving on Zed fell from 1.47 to 0.98 GB. Paired timings: Zed
-12 to -15 ms (-1.5%), Chrome release -0.9%, Chrome debug -0.7%, ClickHouse,
Godot and Clang -0.5 to -1%; small links and Bevy are neutral.

What is still fresh after GC: the 32 MiB class (~135 MB; idle 16 MiB blocks
cannot be joined into it) and the arena blocks (~0.55 GB), which must be
zeroed and are never freed.

### Recycling, step 2: arena blocks from idle heap blocks (rejected)

Arena blocks were taken from the shared idle lists before mapping new ones,
zeroed in 2 MiB steps ahead of use and given back on teardown. Zed got
slower: +9 ms (+1.1%) at default threads twice, neutral at 4 threads. Page
faults rose by ~22k and DRAM fills slightly. The idle pool is not spare.
After step 1 the heap reuses it for layout and write, so arenas taking it
only force the heap onto fresh pages, and the arena's memset is extra work.
The remaining fresh memory has to shrink at its source (the "diet"
direction), not be shuffled between allocators.

### Diet (2026-12-05)

After step 1, Zed's fresh anonymous memory is 2.69 GB (it was 3.25 GB).
Attributing it to source lines (the inline chain of the faulting address;
/root/scratch/rustlinks/tools/censuslines.py) shows two kinds of site.

Redundant copies, removed:
- `26064c5509`: LLD mode copied every global's layout record into symbol
  order before compacting them (~100 MB). Compaction now reads through the
  order. Zed -0.7%.
- `ebf40d87ae`: GC expanded each file's flat FDE stream into 24-byte tuples
  (~47 MB). It now reads the stream in place. Zed -0.5%.

Dense per-item tables, where a cut needs a format change:
- `LazySym` archive summaries: 155 + 76 MB.
- Symbol values: 8 bytes per input symbol, 100 MB.
- Section classes: 8 bytes per input section, 110 MB.
- Shard globals plus their merged copy: 106 + 91 MB.
- Archive name table: 67 + 67 MB.
- Write jobs: 114 MB.
- Compacted global symbols: 140 MB.

Merging shard globals into one table copies ~100 MB. A non-contiguous global
table would avoid it, but every user of `resolution.globals` indexes it as
one slice. Each remaining item is worth ~0.3-0.7% on Zed.

## Front-end gap to Wild, re-measured (2026-12-05, late)

The scorecard compares fresh outputs, where Bald trails Wild by ~4% on Zed
(929 vs 893 ms). Rebuilds usually overwrite the previous binary, and there
the gap is 19% (835 vs 701 ms). Both linkers reuse the old output's inode,
but overwriting makes the write cheap and exposes the front end. Per phase,
overwriting, in ms:

| Work | Wild | Bald |
|---|---:|---:|
| Open inputs, read symbols | ~80 | ~95 (expand) |
| Archive selection, symbol resolution | ~54 | ~170 (extract) |
| Section resolution | ~57 | ~77 (resolve) |
| GC and layout | ~163 | ~225 |
| Write | ~323 | ~240 |

Instructions (user, G) in extract + resolve: Bald 10.9, Wild 4.4 (resolve
plus sections). Bald's write executes fewer than Wild's, so whole-link
counts looked equal earlier. Wild also runs every phase on all 32 hardware
threads (~110 G cycles/s against Bald's ~70). Bald gains nothing past 16:
at 31 threads expand, resolve and GC take the same time on twice the CPU,
and extract, layout and write get slower, even with output prefaulting off.
DRAM fill bandwidth stays at 12-21 GB/s in every phase, so the limit is
miss latency and shared-core contention, not bandwidth.

Inside extract (Zed, 16 threads), from 100 to 285 ms:

- 110-150: archive table build.
- 150-170: member resolution.
- 170-285: member parsing (1.67 CPU-s) and the order-free drain on its own
  8-thread pool (0.5 CPU-s after `57e2c414af`), sharing 16 cores.

Of 2.24M strong references in loaded members, 133 are on names with several
providers and 506 depend on shared-library events; the rest are
order-independent. `57e2c414af` resolves each member's references once and
takes definers from the table build (-1.1%).

Tried and dropped as noise:
- Splitting large members in metadata counting and member resolution.
- Longer section-name prefetch.
- Conditional `fetch_min` in the drain.

The section-name first touch in `scan_sections` is the hottest parse line
(~60 ns per name, 1.1 GB of names in Zed's members). Doubling the
classification passes costs only ~7 ms.

### Fresh-output gap closed to noise (2026-12-05, night)

The scorecard links to a fresh output, where Zed trailed Wild by ~2.4%.
`ba2158d6e5` leaves GC links' allocated relocation-table proof to the GC
precompute, which walks those tables anyway (one cold read of 32M
relocations fewer; zed-debug 1.010x). The harness now has Zed at 924-926 ms
against Wild's 918-921 ms, inside run-to-run noise. Bevy dylib stays ahead
(1445 vs 1514 ms), and so do the small links.

Measured and dropped:

| Change | Result |
|---|---|
| Skip parse-time section placement hints | +15 ms on Zed |
| Output prefault workers 2, 6 or 8 instead of 4 | 4 is best |
| Resolve archive members on demand | +8.5 ms |
| Prefetch upcoming relocation sites in the layout scan | 0 |
| Planning pool of 4, 12 or 16 threads instead of 8 | 4 is worse; 12 and 16 are neutral |
| Doubling the layout `.eh_frame` parse | 0, so sharing GC's parse would not pay |
| 128 MiB magazine limit | Zed -1%, Chrome release -1.6%, Bevy dylib +2% |

A batch of serial-stretch fixes was measured as one change and dropped:
skipping `alloc_zeroed`'s memset for fresh magazine carves, zeroing GC's
target cache in parallel, allocating extracted members' object copies in
per-worker arenas instead of the shared retained list, and splitting the
drain's raise loop into symbol ranges. Zed 0.997x, Bevy 1.000x, and small
links up to 6% slower (shared-dso 0.936x). Wild's own harness median moves
by ~2% between sessions (898-921 ms), so single changes below 1% cannot be
told apart there.

The doubled layout relocation scan costs +26 ms, so the scan is worth
~25-35 ms. It cannot move into GC mark: it needs final global flags,
output-section facts and `.eh_frame` liveness, and GC mark reads only
compact edges.

### Layout relocation scan, examined (2026-12-06)

On Zed the x86-64 scan visits 10.25M allocated relocations:

| Type | Count |
|---|---:|
| `R_X86_64_GOTPCREL` (rustc's `-Z plt=no` calls and loads) | 5.58M |
| `PC32` | 2.04M |
| `PLT32` | 2.01M |
| `R_X86_64_64` | 0.62M |
| TLS and `REX_GOTPCRELX` | a few thousand |

Its 0.65 CPU-s split into ~0.29 s of per-relocation logic (relocation
reads, global-flag lookups, GOT bookkeeping) and 0.19 s classifying
GOTPCREL forms from cold instruction bytes. Running the scan twice costs
+26 ms. The parts that could go:

- Assume every `-4`-addend GOTPCREL relaxes and let write check it. This
  is unsound: some Zed sites need slots, and debug sections' GOT
  references fail without them.
- Classify forms in the GC precompute (input-only facts) and record the
  exceptions. Adding those byte reads to the precompute costs ~+6 ms, so
  the net gain is a few ms.
- Fuse the scan into GC. It needs final global flags and output-section
  facts, so the flag lookups and code-byte reads stay. The ceiling is the
  cold relocation read, ~10 ms less the compact record's fresh memory.

The scan is not a lever worth a rework.

## Plan: one relocation traversal for GC and layout demand (2026-12-06)

### What Wild does, from its source

Studied in /home/user/reference/wild/libwild/src.

**Symbol database.**
- Every archive member is parsed up front, but only by `sh_type`: no
  section names, no relocations.
- Only defined globals are named and hashed, once each (foldhash), into
  one hash map per thread. A second definition of a name goes into an
  `alternative_definitions` list.
- Every symbol gets 12 bytes in dense arrays indexed by a global
  `SymbolId`: definition, file and a 4-byte flags word.
- An undefined reference is hashed and looked up once, and only in
  members that load.
- The member that loads is the first definer in command-line order; there
  is no order proof. Bald must keep LLD's behaviour (its drain proof
  stays).

**Layout.**
- `traverse_reference_graph` is one work-stealing walk over groups of
  files. A newly reached section's raw relocations are read once
  (`load_object_section_relocations`).
- Per relocation, the walk:
  - maps the symbol through a dense array;
  - reads its flags;
  - decides GOTPCREL relaxation from the instruction bytes there and
    then;
  - ORs liveness and GOT/PLT/dynamic-relocation demand into the symbol's
    flags word with one atomic `fetch_or`.
- A first reference queues the symbol's section, so there is no edge
  precompute and no later rescan.
- GOT and PLT are sized afterwards by a linear walk over the flags in
  `SymbolId` order. That is deterministic regardless of traversal order.

### What Bald does instead

Bald reads each allocated relocation cold twice before write:
1. the GC precompute (edges, 4 bytes per edge, ~86 MB on Zed);
2. the layout scan (raw relocations again, plus instruction bytes).

GC mark only walks the edges. Costs on Zed:

| Step | Cost |
|---|---|
| Precompute | ~0.27 CPU-s, in the parse pipeline |
| GC phase | ~50 ms |
| Layout scan | ~25-35 ms (doubling: +26 ms) |

### Target

GC mark walks live sections' raw relocations once and records demand in
the same walk, as Wild does. The edge precompute and the layout rescan go.
Expected ~25-40 ms on Zed (3-4%), and less fresh memory (edges, FDE
tables).

### Stages, each with byte-identical outputs and paired timings

1. **Flags before GC.** Compute global flags, preemptibility and exports
   right after resolution. Prove, in a checking build, that they equal
   layout's for every global referenced from a live allocated section on
   Zed, Bevy and the README suite. GC-time changes (dropped definitions,
   start/stop rebinding, export checks) should only touch globals no live
   relocation references.
2. **Per-section demand slots.** The scan's per-section results
   (`Demands`) go into slots keyed by section and are concatenated in
   section order, the order the layout scan's `finish()` sees today. A
   checking build compares them with the existing scan.
3. **Mark over raw relocations.** GC expansion reads a section's raw
   relocations through a dense per-file target table (kept from today's
   precompute) and runs the arch scan for allocated live sections in the
   same loop.
4. **Remove the edge precompute** for links whose GC runs uncached.
   Warm relinks that hit the relink cache keep cached edges.
5. **Fall back** to the separate scan where the fused walk lacks facts:
   - `.eh_frame` liveness;
   - link-wide rescans (x86 TLS merge, shared IFUNC);
   - far-GOT relayout;
   - linker scripts that change output-section alloc flags.

### Stage 1 results (2026-12-06)

- **Overlap.** Running GC after resolution instead of overlapped with its
  finish costs nothing on Zed (-2 ms, noise; outputs identical). A
  traversal that needs final resolution loses nothing.
- **Changes after resolution.** A checking build snapshotted every
  global's definition, rank, type, visibility and TLS bits right after
  resolution and diffed them at the layout scan. 0 globals changed, and
  so 0 scanned relocations reach a changed global, on:
  - Zed and Bevy dylib;
  - Chrome, ClickHouse, Godot, Firefox, Blender, Clang, LibreOffice
    merged, PyTorch and TensorFlow release (all `--gc-sections`).

  So the scan's inputs can be computed before GC for these links. A link
  where the snapshot differs falls back to today's path.
- **Per-relocation costs today**, from the Zed profiles:

  | Pass | CPU |
  |---|---|
  | Precompute | ~27 ns per allocated relocation (0.27 s) |
  | Mark | ~16 ns per edge (0.16 s), plus target tables (0.1 s) |
  | Layout scan | ~65 ns per relocation (0.65 s) |

  A fused walk keeps the scan's work, plus a target lookup through
  `file_globals` and a dense per-global section array, and drops the
  precompute and edge reads. Estimate: ~0.3 CPU-s less, ~20 ms at 16
  threads, plus the edge and FDE memory (~130 MB fresh).

### Fresh-memory diet, priced (2026-12-06)

Landed:
- `10190b36b1`: section names and symbol strings are touched once in
  member parsing; symbol-order temporaries are 4-byte.
- `3381a971df`: archive summary kinds live in `GsymMeta` flag bits, so
  extraction's hot loops skip the `LazySym` rows. Zed: -2.3% user cycles,
  -1.9% DRAM fills.

Writing a second copy of every member's `LazySym` summary (106 MB fresh,
in the DRAM-bound expand phase) costs only +2.4 ms on Zed (+0.26%, noise)
and 9k page faults. Removing the array itself, a ~900-site refactor, is
worth about that much. Measured this way, fresh memory costs ~20-25 ms per
GB, half the earlier estimate from touching memory at layout start.
Bald's whole fresh-memory excess over Wild (~1.7 GB) is then worth ~40 ms,
spread over ~30 structures. Most cannot be shrunk without changing core
types, so the diet cannot produce a clear margin.

Bald already executes fewer cycles than Wild: on Zed, Wild spends ~31G
kernel cycles faulting inputs and ~31G faulting the output (Bald: 6.7G
and 3.5G), and more user cycles. Wild draws even by running 32 hardware
threads, where Bald's latency-bound loops already use what 16 cores
offer.

### Thread scaling against Wild (2026-12-06)

Zed, fresh outputs, ms:

| Threads | 4 | 8 | 16 | 32 |
|---|---:|---:|---:|---:|
| Wild | 1687 | 1064 | 921 | 899 |
| Bald | 1435 | 1004 | 913 | 903 |

Bald is more efficient per thread, and both flatten at the same ~900 ms
floor. Per phase, Bald gains only 1.04-1.18x from 8 to 16 threads while
its CPU use doubles.

Placement (16 threads, `taskset`):

| Placement | Wild | Bald |
|---|---:|---:|
| Default | 907 | 905 |
| Physical cores 0-15 | 926 | 944 |
| V-cache chiplet with SMT siblings | **838** | 967 |
| The other chiplet with SMT siblings | 909 | 1061 |

Wild's best placement keeps every thread on one 96 MB L3. Bald loses
there: under a restricted mask its host policies stop pre-faulting arena
blocks on spare siblings (extract faults 224k -> 323k).

Pinning only Bald's worker pool to that chiplet (helpers free) is worse
still: 1061 ms with SMT siblings, 1212 ms with two workers per core.
Turning off all software prefetching changes neither (1077 vs 1081 ms
pinned), nor the 31-thread results (front end 640 vs 643 ms). So Bald's
loss when threads share cores is not its prefetching.

### Where the time goes at equal width (2026-12-06)

The placement loss is not a placement problem. Forcing the full-affinity
helper policies under the pinned mask changed nothing (972 vs 968 ms).
Pinned, Bald and Wild spend the same user time (8.1 vs 8.3 s), and Bald's
extra kernel time is output pre-population faulting on the workers' own
cores plus ~350k more faults, roughly its ~1.5 GB of extra fresh memory.
Wild's anonymous memory is ~1.0 GB against Bald's 2.5 GB (`kmem` census).

Wild's own `--time` output shows that the two linkers split the work very
differently (default threads, ms):

| | Wild | Bald |
|---|---:|---:|
| Up to the end of layout | ~355 | ~600 |
| Write (Wild: + build ID + unmap) | ~560 | ~285 |

Bald's write is fast because it pre-populates the output during the front
end. Turned off (experiment), the front end gets 67 ms faster and the
write 178 ms slower, so pre-population pays. Wider write pools (24, 32)
and lazily measured `.text.*` section names were noise.

At 16 threads with no helpers, per phase (`perf stat -I 5`, summed over
each phase's window; G cycles or instructions, GB of cache-line fills):

| Phase (Bald / Wild) | User instructions | User cycles | All fills | DRAM fills | Kernel cycles |
|---|---:|---:|---:|---:|---:|
| expand / open + load | 2.5 / 2.2 | 5.5 / 3.3 | 7.1 / 4.2 | 2.1 / 1.4 | 4.4 / 2.4 |
| extract + resolve / resolve + sections | **10.5 / 4.3** | **17.2 / 7.5** | **21.6 / 6.2** | 5.3 / 2.3 | **9.5 / 0.7** |
| GC + layout / layout | 8.9 / 8.9 | 13.6 / 12.1 | 12.2 / 9.2 | 3.8 / 2.7 | 3.6 / 1.9 |
| write / write | 9.1 / 15.3 | 14.6 / 12.7 | 12.5 / 20.5 | 4.7 / 5.1 | 6.7 / 20.9 |

Whole link: the same user instructions (30.9 vs 30.6 G) but 49.6 against
35.6 G user cycles (IPC 0.62 vs 0.86), 16.7 against 12.5 GB from DRAM.
The gap is memory traffic, and nearly all of it is in extraction and
resolution: 2.4x Wild's instructions, 3.5x its cache fills. In wall time
that stretch is 228 ms against Wild's 124 (no helpers).

Fill samples there (`ls_any_fills_from_sys.all`): the symbol pipeline is
about 6.8 GB, more than Wild's whole resolve + sections. In order:
`resolve_mid_exclusions` (re-interning every loaded global into shard
tables, ~1.9 GB), `MemberResolver` (~1.6 GB), archive table
`build_table` (~1.3 GB), `select_live_inputs` (~0.8 GB),
`DefinitionRoutes` and lookahead (~0.7 GB), resolution phase 1 (~0.3 GB).
Member parsing (names, headers, hints, classification) is ~3 GB, and GC
precompute ~1.1 GB.

By IBS op samples (instructions), extraction and resolution split
differently: per-section passes 36% (classify prepass 9%, `scan_sections`
9%, `classify_range` 8%, `object_parse_impl` 6%, section hints 5%), GC
precompute 15%, resolution shards 12%. Zed's inputs hold 6.5M sections
(3.8M `PROGBITS`, 2.6M relocation sections), so the section passes cost
~570 ops per section against Wild's ~450 for its whole sections phase.
Inside each pass the ops spread over contract lookups, output-name
interning and name compares; trimming them is worth a few ms.

Measured and dropped (Zed, paired runs of 5):

| Change | Result |
|---|---|
| Full-affinity helper policies under a pinned mask | 972 -> 968 ms |
| `.text.*`-style section names left unmeasured, hints from the prefix | noise (strlen moves, no stall saved) |
| Same without prefix hints | resolve +34 ms (the prepass reads names) |
| Write pool of 24 or 32 workers | noise |
| 64 resolution shards instead of 16 (finer stealing) | resolve +20 ms, extract -8 ms |

Wild builds one name map in its load phase and gives every symbol its ID
there. Bald builds the archive name table, resolves loaded members against
it, and then interns the same names again into resolution shards. The
duplicated table and its second lookup pass are the clearest structural
target.

### One symbol table, step 1: archive-table keys in resolution (dropped, 2026-12-06)

Extraction resolves every lazy member's global rows to archive-table
entries. This step published those rows in link storage (keyed by the
member's global-metadata slice, which a parsed member reuses verbatim) and
let the resolution shards take a name's global from a dense array indexed
by table key, probing the shard map only on a key's first occurrence.
Output stayed byte-identical.

On Zed, 2.23M of 4.48M global occurrences took the array (each name occurs
about twice), 2.17M were first occurrences, 84k had no key. Resolve still
got slower: +9 ms against a control built from the same base, and +8 to
+12 ms with the key cells prefetched 12 occurrences ahead. The shard walk
already prefetches its map probes and names (`Lookahead`), so a skipped
probe saves little, while keeping the rows for the link stops ~61 MB from
being recycled (+20-25k faults in resolve) and adds a key read per
occurrence. Patch: /root/scratch/name-keys-stage1.patch.

This confirms stage A's no-go from the other side: the shard walk's cost
is its per-symbol record work, not finding names. A unified table pays
only if it also removes that work (one record per name built during
extraction, no second walk over every loaded global), which is Wild's
model rather than a lookup shortcut.

### Stacking small steps (2026-12-06)

Landed: `6a91151721` takes GC's global target cache (17.5 MB on Zed) from
virgin arena pages. Since shared large-block recycling, a large zeroed Vec
can come from a recycled block that the allocator clears serially; this
one was a ~5 ms single-threaded stretch at GC start. Zed GC 57 -> 52.6 ms,
whole link -4.4 ms median over 25 pairs. A memset shim
(/root/scratch/rustlinks/shim/memlog.so, logs callers of large memsets)
found four more such sites of 2-9 MB (`diagnose_undefined`,
`relocation_globals`, GOT address offsets, `build_jobs`), each under 1 ms.

Measured and dropped (Zed, paired or 2x6 phase runs):

| Change | Result |
|---|---|
| Section headers prefetched 40 ahead in `scan_sections` | noise (+3 ms, sd 17) |
| 64 archive-table shards instead of 32 at 16 threads | extract +3 to +9 ms |
| Parallel DSO seed probes from 4096 names (was 16384) | noise |
| 32 resolution shards | noise |
| Output preparation deferred to the end of GC (4, 8, 12 workers) | front end -58 ms, layout +32, write +76: +39 ms net |
| Parallel `gc_relocation_candidates` (a 5 ms serial window) | noise: not on the critical path |

Preparation costs each phase it overlaps about 0.17 ms of worker time per
ms, wherever it runs, so moving it does not help; the write must then fault
what is left, which costs more. Its kernel time is page-cache lock
contention (17% of its samples) and ext4's per-page bookkeeping.

### One symbol table, go/no-go by doubling (2026-12-06, late)

Before building a Wild-style single symbol table, each stage it would fold
away was run twice in an experiment build (the first result discarded),
in paired fresh-output runs on the 7950X3D, with links placed on one L3
domain:

| Stage run twice | rustc-driver (99 ms) | synthetic archive-scan (28 ms) |
|---|---:|---:|
| Resolution shard walk (`resolve_mid_exclusions`) | +1.2 ms | +1.4 ms |
| Archive table build (`build_lazy_table_query_for_driver`) | +1.6 ms | +0.8 ms |
| Member row resolution (`resolve_eagerly`) | +0.6 ms (CI crosses 0) | +0.5 ms |

A repeat runs straight after the first, on warm caches, so it prices each
stage's own work and not the cold re-reads a single pass would also save:
it is a lower bound, not a ceiling. The stages' own wall times, timed in
the link (medians):

| Link | Archive table | Member rows | Shard walk | Sum | Share |
|---|---:|---:|---:|---:|---:|
| synthetic archive-scan | 1.0 | 0.7 | 1.4 | 3.2 ms | ~11% |
| synthetic sections | 0.7 | 1.0 | 1.2 | 2.9 ms | ~18% |
| rustc-driver | 1.5 | 1.0 | 3.1 | 5.6 ms | ~6% |
| Zed debug | 32 | 14 | 34 | 80 ms | ~10% |

A single table still reads every symbol once and applies the resolution
rules per occurrence; about half of these windows is a realistic saving
(~40 ms on Zed). It stays a candidate, measured against Zed and the
synthetic links, but must remove per-occurrence record work (the key-
sharing step above did not).

The front-end gap to Wild on rustc-driver (46 vs 28 ms) is instead spread
over cold-memory reads in many passes: member parse (~9.5 ms against
Wild's ~5 ms section resolution), the member scan, start-up and the
hand-offs between phases.

### Definition rows from the build (dropped, 2026-12-06)

Member row resolution probes the archive table for every row, including
the definitions the build has just inserted. The build recorded each
definition row's slot (a zeroed u32 per row, written by the row's shard)
and the final ordinal of every slot; the resolver then read those for
definition rows and probed only references. Against a control from the
same base: synthetic archive-scan +1.5 ms (+5%), sections +0.5 ms, Zed and
rustc-driver within noise. Recording rows costs more than the probes it
saves. Patch: /root/scratch/recorded-def-rows.patch.

## Plan: keyed resolution (2026-12-06, landed)

### Why

Bald names every global three times before layout: the archive table
(extraction) inserts every archive definition; member row resolution looks
up every archive member's rows; resolution re-interns every loaded global
occurrence into 16 hash shards, then copies the shards' records into one
array and renumbers everything. Timed in the link (ms):

| Stage | Zed | rustc-driver | synth archive-scan | synth sections |
|---|---:|---:|---:|---:|
| archive table | 32.5 | 1.5 | 1.0 | 0.7 |
| member rows | 13.8 | 1.1 | 0.7 | 1.0 |
| phase 1 (occurrence sort; overlapped) | 7.8 | 0.5 | 0.3 | 0.2 |
| shard walk | 33.6 | 3.3 | 1.4 | 1.1 |
| merge (copy 56 B records, rebase maps and ids) | 23.8 | 1.5 | 0.4 | 0.6 |
| total | ~112 | ~8 | ~3.8 | ~3.6 |

Wild gives every symbol one id at load, inserts only definitions into its
name map once, resolves references by lookup and runs its precedence
rules only for names with several definitions.

### Target

One deterministic **link name table**: keys are a pure function of the
inputs (not of thread count). Every loaded global occurrence gets its key
during extraction (definitions as they are inserted, references by the
lookups extraction already makes), names no definition provides are
inserted in a deterministic batch, and resolution then runs keyed:

- no hash probes or name inserts in the resolution walk;
- final GlobalIds keep today's numbering (hash shard, then first loaded
  occurrence in file order within the shard), so outputs stay
  byte-identical through every stage: per-shard loaded-name counts are
  known before the walk, so `Global` records are written in their final
  slots and `file_globals` gets final ids directly; the merge's copy and
  rebasing disappear;
- the table, with a key -> GlobalId array, is the by-name index that
  replaces `Resolution.shards` (`lookup_idx`, `intern_extra`,
  `intern_alias`, version-node reset).

Estimate: Zed ~112 -> ~75 ms (merge ~-20, walk ~-10, member rows ~-5);
the synthetic archive links ~-1 ms each. Individual stages may be neutral
or slower alone; they are judged together.

### Stages (branch rewrite/keyed-resolution)

1. Deterministic table keys: the archive table's keys stop depending on
   the thread count (fixed shard count for keys, per-shard order by input
   position).
2. Row keys survive extraction: definition rows keep the key the build
   gave them, reference rows the key their lookup found; direct objects'
   globals get keys from the seeding lookups. Keys live with the link.
3. Missing names: every loaded occurrence whose name has no key gets one,
   in a deterministic batch after extraction.
4. Keyed walk: resolution reads keys instead of probing shard maps,
   counts loaded names per shard first, writes `Global`s and `file_globals`
   in their final places; `merge_mid` keeps only the small lists.
5. By-name index: `Resolution` lookups go through the table; shard maps
   are no longer built.

### Survey: what a single table must serve (2026-12-06)

Two code surveys mapped the name structures before the rewrite.

Resolution side (before the rewrite):

- `GlobalId` order was hash shard, then first occurrence in file order
  within the shard, then late additions. GNU `.symtab` follows it, and so
  do non-LLD `.dynsym` exports (`scan_exports` walks globals by index).
  `undefined`, `defsym_aliases`, `script_symbols` and `absolute_assigned`
  must stay sorted by id.
- `Resolution.shards` was the only by-name index after resolution:
  - `lookup_idx`: 83 calls in 39 files;
  - `lookup` and its wrappers: about 60 calls;
  - raw `lookup_gidx`: 34 calls in 9 files;
  - `lookup_hashed` reuses parse-time `GsymMeta` (symbol insertion, DSO
    types).
- Names are added after resolution:
  - `intern_extra`, about 21 sites: defsym, `-u`, PROVIDE, version nodes,
    wrap;
  - `intern_alias`, in symver: several names for one global;
  - `layout-dyn-version-nodes` pops its appended globals and removes their
    entries again.
- Between `resolve_mid` and `resolve_finish`:
  - `gc_early` needs per-(file, symbol) definitions and final-id-compatible
    numbering;
  - `script-rejected` and `eh_frame_hdr` look names up;
  - `saw_common` gates the GC overlap.
- `file_globals` has about 280 readers in 87 crates, mostly relocation and
  output. Its writers are symver alias folding, LLD wrap redirection and
  synthetic COMMON files.

Extraction side:

- The archive table holds only lazy members' definitions (plus `foo` /
  `foo@V` aliases for `foo@@V`). Objects, DSOs and undefined names are
  only probed against it.
- Its keys were computation-local:
  - they depended on the worker count, through the table's shard count;
  - they depended on the definition filter;
  - the table was rebuilt on every `select_live_inputs` run (expression
    pass, gc-backrefs replay, LTO rescans) and dropped with it.
- The only identity shared with resolution is `GsymMeta {h, c}`: `h`
  routes, `c` confirms. A member's metadata rows are 1:1 with its ELF
  globals. That fails for LTO summaries, and for LLD `@@` reference
  rewrites, which force a rehash.

How the landed design meets these constraints (see Result):

| Constraint | How it is met |
|---|---|
| Keys depend on the worker count | The table now has a fixed 16 shards. |
| The definition filter makes table membership vary by run | Links with a filtered table never number by key. |
| Only the final selection's table is valid | Only it is published (`bald-resolve-name-keys`); provisional runs keep theirs private. |
| Rows exist only for members | Object occurrences probe the table. Above 1/8 of occurrences that costs more than keys save, so those links use first-occurrence numbering. |
| `--wrap` and alias spellings | Rows are not published under `--wrap`. Alias keys past the partition are treated as unkeyed. |
| The by-name API | It stays as it was, behind `NameIndex`: keyed names via the table, all others plus late additions via shard maps. Version-node removal goes through `NameIndex::remove_mapped`. |
| `gc_early` | Its numbering became the final `GlobalId`s directly. |

The stage-5 goal of building no shard maps at all is not reachable while
unkeyed names exist. Bulk by-name lookups (version checks on shared
outputs) are also about 4x slower through the archive table than through
a map.

### Out of scope for now

- Per-symbol summary shrinking (`LazySym` and `GsymMeta`): measured at ~0.5%
  on the 4-thread headline, ~0 at 32 threads.
- Huge-page budget changes: neutral on longer runs.
- Write phase: Bald is already faster than Wild.

### Result (landed 2026-12-07)

What shipped differs from the plan in where the time went:

- **Restructured walk (all links).** Resolution numbers each shard's
  names first, then applies the rules to `Global`s in their final places
  and writes final `GlobalId`s per (file, symbol). `merge_mid` only joins
  small lists: no record copy, no id rebase. A small link (at most 64K
  globals) still copies its records once, into a fresh array: later
  stages read them faster from there (rust-release layout -0.9 ms).
- **Key numbering (some executables).** Extraction keeps its final table
  and the member rows (`bald-resolve-name-keys`). Phase 1 gives every
  occurrence its key and marks the keys that occur. A shard numbers its
  table range by key (word bases plus popcount), so only the unkeyed
  names need the ordered numbering walk. Lookups by name probe the table
  (`NameIndex`), and the shard maps hold only the unkeyed names. Measured
  against first-occurrence numbering on the same walk: archive-scan
  -0.6 ms, Zed and the debug shape level, rustc-driver +1.6 ms (a
  shared library: its export lookups go through the larger table, about
  4x a map probe). So keys apply only to executables whose occurrences
  nearly all carry a member row (at most 1/8 without). They never apply
  to a table that filters definitions, whose membership depends on a
  per-link random hash.
- **`.symtab` in global order** under the LLD personality too (Zed
  -6 ms: layout's record compaction no longer gathers by first mention).
- **Determinism fixes found on the way:** the table's shard count is now
  fixed (16), not a function of the worker count, and the table filter's
  randomness rules out key numbering (see above).

Measured against main ad8ea4f0ea (scorecard-dev, 10 rounds, default
threads, `--equivalent`; paired `ab.py` where the scorecard was noisy).
Link time saved, so higher is better: rust-release 5%, w8-gc 3%,
w6-nogc 2%, rustc-driver 1.5%, w10-rust-dbg 1%, Zed 1.2-1.5%,
bevy-dylib 1.1%, synthetic resolve-heavy 7%, version-classify 3.6%. No
row is slower: the other rows are level within run-to-run noise (paired
re-runs of the scorecard's apparent losses on archive-01,
custom-sections and archive-25 showed no difference).

Not done, and why: retiring the shard maps outright (unkeyed names still
need them) and a deterministic definition filter (the route hash reads
three words: too many collisions to filter with).

## Plan: one-pass front end (2026-12-07; stage 1 landed, stage 2 dropped)

### Evidence

Bald's front end trails Wild's on every large link while its write phase
leads: front end plus layout, Bald / Wild, Zed 566 / 354 ms, Bevy dylib
827 / 581, rustc-driver 67 / 52, w8-gc 28 / 20. Targeted fixes to single
passes measured as noise (see `wild-gap` notes): the cost is the number of
passes over the same input metadata. Per member, Bald runs a summary scan
(expand), an archive name table build, member row resolution, an
extraction drain or order-free plan, a full parse (section headers, names,
symbols, relocations, classification, hints) and a second interning of
every loaded global into resolution shards. Each is memory-latency bound and
re-reads what an earlier pass read.

Wild (libwild, mapped 2026-12-07) parses every member as zero-copy views,
walks each symbol table once, hashes each global *definition* name once into
per-group, per-shard lists, builds one map per shard in group order, and runs
member selection and undefined-symbol resolution as one work-stealing graph
walk that hashes undefined names only in files that load.

### Prototype (`crates/bald-frontend-proto`, branch proto/front-end)

The Wild model for member selection alone: map inputs, split archives, parse
ELF views, read symbols into a per-shard name map, select members by graph
walk. A name no object defines loads its first defining member in
command-line order.

| Link | Prototype (open to member selection) | Members vs Bald `--why-extract` |
|---|---:|---|
| synthetic front-load | 8.3-9.3 ms | identical (2850) |
| Zed debug | 95-103 ms (read symbols 40, walk 22) | identical but one (a libc member reached through shared-library inputs the prototype ignores) |

Bald's corresponding work on Zed is expand (79 ms) plus archive table
(30), member rows (13) and drain, and on front-load ~20 ms; Wild's open,
read and resolve-symbols phases are ~130 ms on Zed, ~13 ms on front-load.

### Stages

Each stage is a fast path with a proof of equivalence, falling back to the
current pipeline where it cannot decide (as order-free extraction does),
and a verification mode that runs both and compares.

1. Member selection from one symbol read. For LLD-personality ELF links
   without LTO members, `--wrap`, `--whole-archive` mixes or script-defined
   symbols, replace the member summary scan, archive name table, member
   rows and drain with the symbol read, name map and walk. Shared libraries
   and the order-sensitive cases (several providers of a name, definitions
   that tie with a reference's read point) go through the same rules as the
   order-free planner, or fall back. Loaded members still parse as today,
   taking their global metadata (route and confirm hashes) from the symbol
   read. Gate: identical member sets and outputs; front-load, Zed and the
   scorecard faster.
   Result (2026-12-07, `bald-resolve-extract-onepass`): member selection
   from one map of archive definitions, built in one parallel pass over the
   member summaries, and the planner's relaxation run only over members that
   load. Eligible: lld driver, no script expressions, LTO, `--wrap`,
   versioned archive names, COMDAT-upgradeable COMMONs, or shared-library
   references to archive names; it falls back to the engine otherwise
   (rustc-driver's libLLVM references some). It covers Zed, Bevy, Mold and
   every synthetic shape. `BALD_INTERNAL_VERIFY_ONEPASS=1` runs both and
   compares: no difference on the scorecard, the synthetic shapes or the
   ELF suite. Members load in (time, input position) order on every
   eligible link, as the order-free planner already did on large ones
   (output-order-policy requirement 1); one test that pinned lld's
   depth-first winner between two weak definitions now accepts either.
   Paired wall time against main: front-scan -15%, front-load -11%,
   archive-scan -10%, debug -8%, Zed -2.2%, Bevy -1.4%. Front-load and
   front-scan now beat Wild. Member parses start when a member is first
   proposed, overlapping the plan: noise on Zed and front-load, but w8-gc
   -3% and w6-nogc -2.5%, where parsing outweighs the plan. Links that must
   fall back check shared-library references while the summaries are read,
   before building the map (rustc-driver had paid +3% for a discarded map).
   Scorecard (10 rounds, `--equivalent`): every row level or faster (musl,
   archive-01/25/100 +4 to +7%, w6/w8/w10-rust-dbg +2 to +3%, Zed +1.7%);
   six rows differ from main only in member order, with identical loaded
   members by `--why-extract`. On Zed the extract
   stage is now ~43 ms of selection plus ~70 ms of member parsing, and
   resolve ~100 ms (phase 1 ~11, numbering and rules ~50, GC setup ~12,
   finish beside the GC drain ~23).
2. Resolution from the name map: the map's entries are the link's names, so
   resolution numbers globals by entry and applies precedence per name from
   its definition list instead of walking every occurrence through shard
   maps.
   Result (2026-12-07, dropped; patch `mapped-resolution-stage2.patch` in
   the scratch area): the map published with dense keys (bucket base plus
   place), one file-parallel pass probing each loaded row's key and merging
   per-name facts with atomic minimums and ors (first strong reference,
   first undefined declaration and its type, strictest visibility, the
   definition, the name), globals of order-free names built in key order,
   and the shard walk run over the rest only (several definitions, COMMON,
   UNIQUE, TLS, discarded or excluded copies, a reference and the
   definition in one file, unkeyed names). On Zed 98% of the 4.48M rows
   take the keyed path, yet resolve stays level (108-114 against 115 ms)
   and uses as much CPU: the pass probes one 2.2M-name map and touches one
   32-byte state per row at random (~32 ms with phase 1's neighbours), and
   most loaded files have discarded COMDAT copies (8,916 of 14,540), which
   must be found again after deduplication. The shard walk is cache-local
   (each worker's shard map and global region stay in cache) and the keyed
   pass is not; the 2026-12-06 aggregate-resolution attempt measured the
   same. Bald already uses about a third less CPU than Wild on Zed (11.3
   against 17.0 CPU-s); Wild's wall-time lead there comes from running on
   ~24 hardware threads, and Bald's phases do not scale past ~16 (memory
   bound), so passes that trade locality for fewer reads do not pay on this
   host.
3. Section resolution in one pass per loaded object (scan, classification,
   hints and name lengths fused, each name read once).

## Plan: zero-copy ingest (2026-12-07, started)

### Evidence

The `stage-*` synthetic links (`scripts/bench-synth.py`, swept over
`--scales 1,4,16`) put Bald behind Wild pinned to the same cache domain only
in member selection and loading, and more so with size: stage-select -15%,
stage-select-wide -19% at 16x (before the shard-map presizing and the 32 MiB
prefetch gate, which recovered 2-4 points). On stage-select-wide at 16x Bald
uses 252 CPU-ms to Wild's 228 but takes 26.4K page faults to Wild's 15.8K and
spends 9.5% of its CPU zeroing fresh pages to Wild's 2.1%: about 100 MB of
fresh memory for 70 MB of inputs. Bald's pool stays ~12 workers busy and
gains nothing from 16; Wild scales to 16. Wild reads symbols in place with a
few bytes of state per symbol; Bald writes a table per symbol row at several
stages, each into fresh memory:

| Stage | Per row | Faults (select-wide 16x) |
|---|---|---:|
| archive member scan (`LazySym` + `GsymMeta`) | 48 B, every member's every global | 4,490 |
| resolution walk (globals, slots) | 56 B per name, 4 B per row | 2,661 |
| phase 1 occurrences | 24 B | 2,345 |
| bin packing, symbol tables, code fill, relocation parse | various | ~4,200 |

Rejected on the way (measured): shard-major occurrence layout (numbering
-15%, walk level, the copy costs more); helper-thread pool spawning; wider
pools; keyed (mapped) resolution (see stage 2 above).

### Steps

Each step removes a per-row table from the path one-pass links take, keeps
the old engine's view through an accessor that builds the table on demand,
and is judged on the stage shapes at 1x/4x/16x, then the scorecard.

1. `LazySym` rows built lazily: the scan writes only `GsymMeta` (kind and
   name length included) and a per-member `LazyRowSource` (global records,
   string table); `LazyRows` builds the rows on first use. One-pass
   selection reads only metadata, so its links never build them.
   Result (2026-12-07): stage-scan -4.6%, stage-select-wide -4.0%,
   stage-select -2.2%, stage-resolve -1.1% at 16x, level at 1x; zed-debug
   -0.8% (paired); the tiny archive rows level once each member's source
   went into the arena with its metadata in one allocation (a retained,
   registered source per member cost archive-25 +3.6%). `merge_riscv_eflags`
   and the incremental slot rules moved out of `bald-input-types`
   (`bald-riscv-eflags`, `bald-incremental-slots`) to keep it at 1,000 lines.
2. Phase-1 occurrences without a copy of the name identity: numbering and
   the walk read `GsymMeta` through the file and row they already have.
   Result (2026-12-07): done differently. Occurrences are 16 bytes again
   (24 since keyed numbering): an archive-name key goes to the global slot
   phase 1 now allocates, flagged in the name length's top bit, and
   numbering stores the shard-local number over the confirm hash, which
   the walk no longer needs. Writing local numbers to the slots instead
   made Zed +1.3% and Bevy +0.8%: neighbouring rows belong to different
   shards, so sixteen workers wrote the same cache lines. stage-resolve
   -3.4% at 16x; Zed, Bevy, w6-nogc, w8-gc, mold-debug level (paired).
   Also landed beside it: one-pass references as 8-byte tagged entry
   pointers (32 before; front-load -1.3%, 16x selection -1.4..-1.7%).
3. Member parse reusing the scan's validated views (section headers, symbol
   tables) instead of re-reading and re-allocating them.
4. Globals and slots sized and placed once (no growth), reusing memory freed
   by earlier stages.

## Plan: one pass per definition, Wild's model (2026-12-07)

### Evidence

Ladder links (`scripts/bench-ladder.py`) isolate the cost. With 4000 loaded
and 4000 unused archive members, going from 64 to 128 functions per member
(64 to 128 sections and definitions each, all but one garbage):

| | Read symbols | Select and resolve |
|---|---:|---:|
| Bald | +3.7 ms (scan) | +11.7 ms (extract, resolve) |
| Wild | +5.5 ms (load) | +0 ms (resolve symbols) |

Wild's per-definition work happens once, in load: each defined name goes
into its name map, and each symbol gets dense 12-byte records indexed by its
position. Resolution then handles only loaded references. Bald runs three
more per-definition passes after the member scan:

| Pass | Cost at 128 functions per member |
|---|---:|
| One-pass selection's archive name map (all members' definitions) | ~3.7 ms (doubling) |
| Resolution numbering (loaded definitions interned again) | ~3 ms (timed) |
| Resolution walk (a 64-byte `Global` per name, per-occurrence rules) | ~2.5 ms (timed) |

Section parsing is not the lever: a second, warm parse costs +1.6 ms, so
parsing members while the scan has their data hot could save at most
~1.4 ms, and Bald's parse costs about what Wild's section resolution does
per section (~300 against ~440 cycles).

Tried and dropped on the way (2026-12-07): one-pass map as resolution's key
table (branch `redesign/onepass-keys`; recording row keys cost selection
more than resolution saved), dense map layout, section facts (branch
`redesign/section-facts`), per-global dropped bitmap for layout.

### Target

Every definition is named once. One deterministic name table, built from
all inputs' definition rows in input order, serves selection, resolution's
numbering and later by-name lookups. Resolution writes records only for
names loaded files use, and applies precedence rules only where a name has
several definitions or special flags.

### Stages

Each stage ships alone, judged on the ladder (`dead`, `sections` at 64 and
128 functions per member), `stage-gc`, `stage-select` and the real rows
(Zed, rustc-driver, Bevy, rust-release, w10, archive-25); outputs stay
byte-identical unless a stage says otherwise.

1. **Link name table.** Scatter every input's definition rows by
   resolution shard (as resolution's phase 1 does) right after the member
   scan, and number each shard's names in input order. Its per-name records
   carry what selection needs: first definer, other definers, earliest
   object and shared-library definitions, hidden-reference flag. One-pass
   selection uses it instead of its own map; its strong-reference lookups
   probe it.
2. **Resolution on table ids.** Loaded definition rows already carry ids
   from stage 1, and reference rows get them from selection's lookups or
   one probe. Numbering stops hashing: a pass over loaded occurrences in
   file order per shard, testing a first-seen bit per id, gives today's
   GlobalIds (first loaded occurrence within each shard). So outputs stay
   byte-identical.
3. **Single-definition fast path in the walk.** A name with one definition
   and no special flags gets its `Global` record from the definition alone,
   with no per-occurrence precedence work; references only record their
   strong-reference and type facts.
4. **Record diet.** Narrow what the walk writes per name (split cold
   `Global` fields), guided by the remaining profile.

Gate for continuing after stages 1-2: the ladder's 128-function `dead`
link and `stage-gc` must improve by at least the map build's cost, and no
real row may regress.

### Stages 1-2 results (2026-12-08): dropped

Built on branch `rewrite/one-pass-definitions`. A crate
`bald-resolve-link-names` scatters every input's global rows into
occurrences and numbers each name once per hash bucket in input order, with
the per-name facts one-pass selection needs. Selection reads it instead of
its own map. Resolution adopts the numbered occurrences through a
`KeyTable` trait (`adopted_key`, `key_in_shard`) and numbers by key.
Outputs stayed byte-identical and the one-pass check passed throughout.

Against the base, the definition-heavy links improved: `stage-gc` x16
-5 to -6 ms (-6%), the ladder's 128-function `dead` link -2 ms. Every
variant lost elsewhere:

| Variant | Zed | Bevy | Small archive links | `stage-select` x4 |
|---|---:|---:|---:|---:|
| Per-input occurrences, all rows numbered | -0.3% (noise, 15 pairs) | -0.4% (noise) | +0.1 to +0.2 ms | +9% |
| Definitions only, objects by lookup | +1.1% | +1.9% | +0.1 ms | +1 ms |
| Shard-major occurrences | +1.3 to +2.0% | +1.6% | +0.2 to +0.3 ms | worse |

On reference-heavy links (`stage-select` x16, three rows per definition)
selection paid ~4.6 ms more: counting and scattering every row (1.5 ms,
cold metadata), numbering (1.9 ms against the old map's 0.7), a slower
wave phase (+1 ms) and publishing occurrences (0.7 ms). Resolution gave
back only ~0.5 ms there, since references still need a probe per
occurrence.

Lessons:
- A shared table helps only where definitions dominate occurrences. Real
  Rust links are not that shape: their gain stayed inside the noise.
- Moving occurrence building from resolution (where phase 1 overlaps COMDAT
  dedup) into selection puts it on the critical path.
- Table sizing matters: half-sized tables rehash on unique-definition
  archives (numbering 5.95 ms instead of ~1.5); per-input atomic counters
  contended badly.
- Early "-1.8% on Zed" readings from 9 pairs were noise; Zed needs 15+
  pairs, or more, to resolve 1%.

## Plan: Wild's symbol model, from the consumers in (2026-12-08)

`stage-gc` x16 (16000 members of 64 functions, most dead): Wild executes
2.08G user instructions, Bald 3.80G. Bald's resolve phase alone is ~1.0G with
no Wild counterpart; layout's per-global passes add ~0.46G of cycles
(address records 205M, global flags 81M, object symbol tables and
`discarded_global` 175M). Inside the resolution walk, writing and reading
64-byte `Global` records is ~30% and numbering's hashing ~15%.

Wild, from its source: every symbol has a position-based id and 12 bytes in
dense arrays (file, canonical definition, flags). Resolution only fills
canonical ids for undefined references and names with several definitions.
Layout assigns addresses per file, in order: each file's section addresses
go into a local array, and a symbol that GC did not reach or that is not
canonical costs one flag check.

Bald's `Global` and `file_globals` have ~280 readers, so the model changes
from the consumers inward, each stage shipping alone (judged on `stage-gc`,
the ladder's dense rungs and the real rows with 15+ pairs):

1. Per-file symbol values: resolution marks each name's winning section
   definition in a per-file bitmap; layout computes values per file in
   symbol order from a local section-address array, writing only live
   winners. The global-order pass keeps only non-section definitions.
2. Global flags and the object symbol tables from the same per-file pass.
3. The walk applies precedence rules only to names with several
   definitions; a single definition fills its record directly.
4. A compact per-name record, cold fields in side tables.

### Stage 1 result (2026-12-08): per-file symbol values slower

The global-order value pass costs 5.1 ms on `stage-gc` x16 (0.34 ms at x4: 15x
for 4x the work, cache misses). Resolving section-defined globals per file in
symbol order (Wild's order), with a first pass over the 64-byte records to
mark each global's defining row and resolve the others, made layout slower:
+1.6 ms, and +2.5 ms with the deferred records prefetched; stage-select +0.7,
stage-resolve +0.2. The first pass over the record array, and scattered
bitmap and `file_globals` reads to find each defining row, cost more than
the prefetched single pass saves. Wild's per-file order is cheap because
its per-symbol arrays are already in file order and it has no per-name
record array to visit. Transplanted one consumer at a time, each piece of
the model pays for the `Global` array it does not remove.

## Rewrite: Wild's symbol model wholesale (branch `rewrite/symbol-model`, 2026-12-08)

Lands only when it beats main overall (dense synthetic shapes and the real
rows, 15+ pairs); intermediate branch states may be slower but stay correct.

### Surface (consumer survey)

139 ELF crates read or write resolution output: ~935 sites name `globals`,
~248 `file_globals`, ~203 by-name lookups; ~330 lines mutate records (~217
inside the 17 `bald-resolve-*` crates, the rest post-resolution fix-ups in
scripts, symver, COMMON, dynamic and GC start/stop). `Global` is 56 bytes.
No cache persists a `GlobalId`; the relink and incremental paths do not read
`Resolution`. Hot fields: `def` (per relocation in GC, relocation scan and
apply), `value`, and visibility/strong/tls/lost_copy for global flags.
`global_flags` (one byte per global, `bald-reloc`) is already a Wild-style
flags word. Order dependencies: GNU `.symtab` and `-r` globals in GlobalId
order; sorted id lists (`undefined`/`undefined_tail`, `defsym_aliases`, the
`*_assigned` lists, `script_symbols`, version-node bases); version strings in
first-global order; later interns assumed to get larger ids.

### Target model

- `SymbolId`: a global row of an input, `base[file] + row`; synthetic inputs
  (COMMON storage, linker objects) appended.
- Name map: definitions only, sharded by name hash, populated per shard in
  input order; a name's first definition is its key, others go to an
  alternatives list (Wild's `alternative_definitions`).
- `canonical: Vec<SymbolId>`: per symbol, its name's winning definition (or
  the name's first occurrence when nothing defines it). References resolve by
  one lookup, only in loaded inputs.
- Per-symbol flags word (GC liveness, GOT/PLT/dynamic demand, value
  classification), per-symbol value only for canonical live symbols.
- Per-name state only where a name needs it: several definitions, COMMON,
  TLS/visibility conflicts, scripts, `--defsym`, versions, dynamic imports.

### Milestones

1. Go/no-go prototype: a standalone resolver (new crate) computing ids, the
   definition map and `canonical` on real links' loaded inputs, timed beside
   today's resolution (phase 1, numbering, walk) with its result discarded.
   Continue only if it is several times cheaper than that pipeline on
   `stage-gc` and Zed.
2. The precedence rules (binding, COMMON, unique, visibility, TLS, lost
   COMDAT copies) on the new model; a checking build compares every
   symbol's canonical definition with today's `def` on the README suite,
   Zed and the synthetic shapes.
3. Consumers by phase: relocation scan and apply, GC, layout, dynamic,
   output, then post-resolution fix-ups and diagnostics; `Global` and
   `file_globals` removed last.

### Milestone 1 result (2026-12-08): go

`bald-resolve-symbol-db` builds per-file symbol id bases, a definitions-only
name map (64 hash buckets, filled in input order, repeats recorded as
alternatives) and `canonical` for every undefined row. Timed beside today's
resolution on the same loaded inputs (medians of 9-11 cold links, CCD0, result
discarded; timers were a local patch, not committed):

| Link             | prototype | phase 1 | numbering + walk | old / new |
|------------------|----------:|--------:|-----------------:|----------:|
| stage-gc x16     |   10.0 ms |  8.2 ms |          25.5 ms |     3.4x  |
| dead-4000-f128   |    3.4 ms |  1.2 ms |           8.0 ms |     2.7x  |
| stage-select x16 |    2.4 ms |  1.4 ms |           4.3 ms |     2.4x  |
| Zed debug        |   24.5 ms |  9.0 ms |          44.9 ms |     2.2x  |

The prototype is unoptimised and has no precedence rules yet (alternatives:
0 on the synthetic links, 20,523 on Zed). Context: on stage-gc x16 Bald takes
95.9 ms against pinned Wild's 62.0 ms; Wild's `--time` there shows 16-19 ms
loading the symbol DB (including reading symbols) and 7 ms resolving. On Zed,
Wild spends about 130 ms in the same two stages, so Bald's resolution already
beats Wild's there. The rewrite targets the dense synthetic shapes, where about
20 ms of the 34 ms stage-gc gap lies in resolution. The 12 B-per-symbol
downstream model (layout, address assignment) is the rest.

### Milestone 2 result (2026-12-08): canonical definitions agree everywhere

Definitions in discarded COMDAT groups and (outside `-r`) in `SHF_EXCLUDE`
sections are dropped before the name map, as the walk ignores them; a name
left with one definition resolves to it; a name with several replays
`bald_resolve_binding::select` (plus the walk's COMMON branch) over them in
input order. Zed's names with alternatives fall from 20,523 to 55.
`BALD_INTERNAL_VERIFY_SYMBOL_DB=1` builds the db beside `resolve_mid` and
panics if any named global row's canonical definition (section definition,
COMMON or undefined) differs from today's `def`. It agrees on every row of
the full `bald` test suite (6,967 pass; the one failure,
`large_rustc_outputs_left_in_place_take_null_links_and_patches`, fails
without the check too), all 18 scorecard workloads and all 21 README links.
Not yet covered: `--wrap` links (the check skips them) and the per-name
state the walk also merges (visibility, TLS bits, lost copies, strong
references, COMMON size and alignment, UNIQUE history, duplicate errors).

### Milestone 3 step 1 (2026-12-08): the db builds `ResolveMid`, slower

`bald-resolve-db-mid` produces today's `ResolveMid` (Globals, `file_globals`,
shard maps, errors, history, undefined and TLS lists) from the symbol db, so
consumers can move one by one. Names are numbered by shard: defined names in
first-definition order, then undefined names. A name with one plain
definition takes it, and its references fold order-free facts (first strong
reference, first reference type, GNU's first typed one, strictest
visibility) into per-name atomics. Flagged names (several definitions,
COMMON, UNIQUE, TLS, variant calling conventions, discarded or excluded
copies, no definition) replay a port of the walk over their own occurrences.
`BALD_INTERNAL_DB_MID=verify` runs both and compares every row's record and
the aggregates by name; `=1` takes the db path alone (outputs differ only in
`.symtab` order). Off by default.

Timing (11 pairs, CCD0): stage-gc x16 +6..+10 ms, stage-resolve x16 +4 ms,
dead-4000-f128 +4 ms, Zed debug +43 ms. Stage timers on Zed: definition
scatter 17 ms, tables 13, row pass 25, undefined 3, replay 1, Global records
31, rest 4 (93 ms against today's phase 1 + walk at ~54 ms). Running the db
front inside the COMDAT/GC-precompute join instead made stage-gc worse
(+16 ms): it only contends for memory there.

What this says about the rewrite's payoff: milestone 1's prototype skipped
work a complete resolver needs (per-row ids for definitions, flags, facts,
discarded copies). Re-timed with discarded copies dropped it takes ~31 ms on
Zed, and the complete front ~58 ms, against ~54 ms for today's phase 1 and
walk. The cost is memory traffic over every row (three passes over symbols
and metadata, a hash probe per row), which any design pays; per-occurrence
precedence was never the expensive part. Records (`Global`, 56 B per name)
cost another ~31 ms on Zed and ~13 ms on stage-gc and go away only when
their consumers do.

### Where the walk stands, and the migration plan (2026-12-08, late)

After step 3 (three columns, b0325e9eea) the branch beats main on Zed by
13 ms and matches it on dead-4000 and stage-gc; stage-resolve x16 is
+0.5..0.7 ms. None of the scorecard shapes uses keyed numbering (names are
numbered by first occurrence), so the walk's first touches are sequential;
its remaining cost is a repeat occurrence reading two lines (definition,
state) instead of one record.

The db path (`BALD_INTERNAL_DB_MID=1`), measured against the walk's mid
stage plus phase 1's share of the critical path:

| Link          | db mid | walk |
|---------------|-------:|-----:|
| Zed debug     |    112 |  ~49 |
| stage-gc x16  |   32.5 | ~18.6 |
| stage-resolve |   14.7 |  ~7.5 |
| dead-4000     |   11.0 |   ~7 |

Zed's db stages: definition scatter 13, tables 11, row pass 29, undefined 3,
records 32, serial undefined scan 4, `from_records` copy 18. Building 56-byte
records for every name, then copying them, is half of it; the other half is
the front (56 ms), which alone exceeds the walk's budget.

Plan, each stage measured on the scorecard shapes and Zed before the next:

- S1. Compact records behind the `GlobalTable` views: a plain name (one
  section definition, order-free reference facts) is a defining `SymbolId`
  and a flags word; `def()` decodes it. Every other name keeps full state
  in cold storage, reached through the same accessors (a write promotes a
  plain name). Built straight into the table, in parallel, no copy.
- S2. A fast db front: one pass over rows for definitions and facts, the
  name map built per shard in input order, references resolved by one
  probe; target at most the walk's phase 1 + mid on every shape. Then the
  db is the only path: phase 1, numbering and the walk go.
- S3. Downstream per-symbol arrays (values per defining symbol in file
  order, global flags, object symbol tables), then `file_globals` behind an
  accessor and computed from `canonical`.

S2 result (2026-12-08): the db front cannot beat the walk. Records written
in place (no `from_records` copy, undefined list from the replay) took the
db mid stage on Zed from 112 to 92 ms, stage-gc 32.5 to 23.5. A front that
routes every row to its shard and resolves each shard's rows with that
shard's table cache-resident (Zed 88 ms) is the walk's own structure: a hash
per row plus a scattered per-name update per row, which any design that
outputs per-row name ids and merged per-name state pays. The walk does both
in one ordered pass. So the walk stays as the front, and the migration's
payoff is downstream (S3): layout's per-global passes, which Wild does per
file over dense per-symbol data.

### S3 re-scoped (2026-12-08): the prize is in resolve, at the end state

stage-gc x16 phases (`--stats`, branch): extract 26.6 ms, resolve 24.6,
layout 16.1, expand 12.3. Layout's per-global passes (GC targets 28 M
cycles, object symbol tables 22, address records 19, dead-globals bits 18,
global flags 10) are 1-2 ms of wall time. Wild resolves stage-gc in ~7 ms.

What any design pays is a dense name index: numbering every name needs a
hash per row, and per-name records need a write per name. Wild has neither:
a defined row is its own id, only references and repeated definitions are
resolved, and consumers read per-symbol arrays. The milestone 1 prototype
(definitions map + references resolved, no records, no per-row ids for
definitions) is that floor: ~10 ms on stage-gc and ~31 ms on Zed against
~19 and ~49 for phase 1 + walk. So the migration's prize, if consumers on
per-symbol data cost what they do now, is about 8 ms on stage-gc and 18 ms
on Zed, and it arrives only when `GlobalId` and `file_globals` are gone:

1. `SymbolId` (base[file] + row; synthetic inputs appended) and
   `canonical: [SymbolId]` per row, derived at the end of resolution
   (transitional, extra cost), plus per-symbol columns that mirror the
   per-name ones a consumer reads.
2. Consumers move from `file_globals` + `GlobalId` to `canonical` + per-symbol
   data, hottest first: relocation scan and apply, GC, layout values and
   flags, symbol tables, dynamic, then the long tail (fix-ups, scripts,
   diagnostics).
3. Resolution produces `canonical` directly (definitions map, references
   resolved, replay for flagged names) and the walk, `Global` and
   `file_globals` go.

## Wild's model, read from its source (2026-12-08, late): the migration's stages

Read in `wild/libwild/src` (resolution.rs `resolve_symbols_and_select_archive_entries`,
`process_object`, `resolve_sections_for_object`; layout.rs `handle_section_load_request`,
`load_section`; elf.rs `process_relocation`, `classify_symbol_relocation`):

- One resolution: every definition goes into the map once; one parallel traversal resolves
  undefined symbols (`definitions_out[i] = map lookup`) and requests archive members as it goes.
  A defined symbol is its own id. No dense name numbering, no per-name merged record.
- Sections are classified once per loaded object (`resolve_section`: name, alignment, a rule
  lookup) into `SectionSlot`s; relocations are parsed then.
- GC is the layout traversal: loading a section walks its relocations once, and per relocation
  resolves `symbol_db.definition(local_symbol_id)` (one array read), requests the target
  section's load, and accounts GOT/PLT/dynamic needs (Bald's relocation scan) in the same pass.
  Only reached sections' relocations are read. Debug relocations are left to write time.
- Dead symbols cost a flag check in layout's per-file, per-symbol passes.

Bald resolves twice (extraction's onepass map, then phase 1 + numbering + walk), precomputes GC
edges and referenced-global bits for every section, resolves every referenced global's target
before marking (`gc_early`), and needs dead-globals bits so layout's per-global passes can skip
dead definitions. Measured: reusing extraction keys for numbering is slower (key order scatters
the walk); a db front with today's per-name records is at parity. The gap is the data model.

Stages (each measured on stage-gc, dead-4000, stage-resolve, stage-select and Zed; outputs
byte-identical):

1. Lazy GC traversal: the per-file precompute keeps only the cheap per-section facts (pins,
   collectable bits, `.eh_frame` FDE skeleton, personalities); a section's relocation edges are
   read when the drain first marks it, globals resolved through resolution's output
   (`file_globals` + `def_sections`) with a per-global target cache. Deferred relocation checks
   move with them (only reached sections' tables are read). Dead-globals bits come from the
   definitions' sections after marking. The relink cache's precomputed edges: keep for cached
   inputs or drop.
2. Relocation scan fused into the traversal (Wild's `process_relocation`).
3. Per-file, per-symbol layout values and flags; then retire per-name records and the walk.

Stage 1 bound (measured 2026-12-08): GC's scan with no ordinary-section edges at all (wrong
output, timing only) saves extract 1.2 ms, resolve 1.6 ms and gc 0.4 ms on stage-gc x16, but
layout gets 3.7 ms slower because the dead-globals bits switch off (their gate counts referenced
globals) and layout's per-global passes then read every record. So lazy GC is worth at most
~3 ms there, and only if dead-globals bits still come cheaply (from definitions' sections after
marking). Eager consumers to replace (map of 2026-12-08): the target table (gc-mark prepare_gc),
StartStop::referrers (scans every section's edges), the script alias-edge rewrite (re-expands
live sections), FDE arming and GNU frame roots (need `.eh_frame` relocations regardless), the
rank-total heuristics (gc_looks_up_many, the dead_globals gate), deferred relocation checks
(every alloc table is checked today; LLD checks only scanned sections), the input-cache blob
(edges cached per file, codec version 6), and elf-gc-backrefs' proof (full-file edges).

## Route 2: resolution in selection, plain names without records (2026-12-09)

Measured on stage-gc x16 (keyed path, 91dc22c003): before layout Bald matches or beats Wild
everywhere except the stretch after extraction (~17.5 ms; Wild has none): per-name records
10.5 (zeroed per-key state 2.7, per-row fold 2.9, records 3.9, per-row ids 0.7), `gc_early`
3.8 (Wild's layout traversal, equivalent), COMDAT dedup + GC precompute 1.5, member reorder
0.75, link options 0.6. Wild resolves undefined symbols inside selection and keeps no
per-name record. Skipping every reference fact alone saves nothing: the per-row pass, the
per-key state and the records remain.

Target, behind the `GlobalTable` views (consumers unchanged):

- A plain name (one live regular section definition, not COMMON/TLS/UNIQUE/variant, not
  dropped, no hidden or protected reference, no reference fact any consumer needs) is its
  definition's symbol: the table stores that `InputSymbolId` per key, filled while selection
  builds its map; name, rank and visibility decode from the symbol on read; a write promotes
  the name to a full record.
- Global ids follow the map's keys, so selection's per-row keys are the per-row ids.
- Every other name (unkeyed, several or special definitions, special references) replays
  into a full record as today.

Steps, each measured on stage-gc, dead-4000, stage-select, stage-resolve and Zed:

1. Audit: which reference facts a plain defined name's consumers read (strong reference,
   unresolved type, the plain-reference TLS bit, Demand history).
2. Compact plain tier in `bald-global-table` (definition symbol + value; full records apart).
3. Selection fills the plain tier and the per-row ids; the per-key state and the per-row
   fold go (special rows flag their name during selection).
4. The small serial items after extraction (member reorder copies, link options).

### Route 2 results (2026-12-09)

Done on the branch, each verified (`BALD_INTERNAL_DB_MID=verify`, whole suite: no differences):

- Audit: under lld's rules a plain defined name's consumers read no reference fact except
  `force_names` (`-u`); those names replay. References only mark their name and fold
  visibility (ac72361388). Zed keyed resolution 51 -> 34 ms.
- 32-bit published row keys; members' definition keys laid out per group by ordinal, so a
  loaded member reads them in row order (the bucket-list reads missed); the db path only when
  selection published keys (865328ea6e).
- Fold prefetches the per-key cell of a row 16 ahead (Zed fold -1.2 ms).
- Compact plain tier in `bald-global-table` (definition + 4-byte plain word, state and name
  decoded from the defining symbol, promotion on write): records -1 ms, but layout's
  per-global passes paid it back (stage-gc +0.76, dead-4000 +0.44 end to end). Reverted.
- Neutral, not kept: GC `def_sections` from the fold; a dense key -> global array for the
  per-row pass; moving members' key filling out of selection's rounds.

Against main (`BALD_INTERNAL_DB_MID=1`, 31 rounds; Zed 25): stage-gc -1.1 ms, Zed -4.5,
stage-select +0.6, stage-resolve +0.9, dead-4000 +0.8..+2.5. Extract stays ~+2.5 ms over main
(publishing a key per row), resolve ~-4 ms. Every design pays one random access per row
somewhere; the remaining gap to Wild before layout (~12 ms on stage-gc) is not in this stretch.

## Consumer migration: where stage-gc x16 stands (2026-12-09)

Phase map, stage-gc x16 (11 runs, medians, ms). Wild's `--time` stretch that matches Bald's
extract + resolve + gc is symbol-map population 5.8 + resolve symbols 7.75 + resolve sections
15.85 = 29.4; its open + read symbols (15.1) matches Bald's startup + expand (14.1), and its
layout (10.4, graph traversal 2.8 included) Bald's gc + layout.

| stretch | main | branch (keyed) | Wild |
|---|---|---|---|
| extract | 27.1 | 29.2 (per-row keys published) | 29.4 (map + resolve + sections) |
| resolve: before `resolution::run` | 4.8 | 3.1 | - |
| resolve: phase 1 + walk / keyed mid | 13.3 | 8.7 | - |
| resolve: `gc_early` | 2.7 | 4.5 -> 3.5 (below) | - |
| layout | 12.1 | 14.7 -> 13.5 (below) | 10.4 |

Keyed mid on this shape: zeroed per-key cells 2.0 (page faults on 16 MB; huge-page advice
and arena zero pages measured: no gain, and arena pages are worse, the fold 2.4 -> 6.8 ms),
per-row fold 2.4, records 2.0, unkeyed names 0.8, per-row ids 0.8.

Tried and dropped on main (outputs identical):

- Lazy GC targets on the early path (tables left zeroed, the drain resolves a target on first
  read through `mid` and the walk's sections, the drain before `finish`): stage-gc -0.26,
  dead-4000 +0.26, stage-select +0.20 in the resolve arm; x16: stage-gc -0.6, select +1.2.
  The eager fill is parallel and prefetched; the drain's first reads are dependent misses,
  and the drain no longer overlaps `finish`, which consumes `mid`.
- Per-global target prefill (one sequential sweep over globals, then one L3 read per
  referenced symbol): sweep 0.75 + fill 1.3 = the old fill. The fill's cost is walking the
  referenced bits and writing the tables, not chasing definitions.

Landed on the branch: the keyed fold records each plain name's section from its one
definition's row while its symbol is at hand, so `def_sections` covers plain names (it was
empty on the keyed path, so GC read every target's defining symbol and layout lost the
dead-globals bits from definitions' sections). stage-gc x16 -1.9 ms (resolve -1.0, layout
-1.0), others neutral, outputs identical.
## Plan: plain names without records (2026-12-09, track 1)

Why the earlier routes moved cost instead of removing it: about 1,100 sites read per-name
records and 269 read per-row global ids, so every resolver had to number every row (definitions
included) and write a record per name. On stage-gc that is ~17 ms of resolution against Wild's ~7:
Wild resolves only undefined rows (one map probe each); a defined row is its own id.

Target, keeping the consumer API:

- A plain name (one live section definition, nothing that needs per-name state) has a tagged
  `GlobalId`: top bit set, low 31 bits the defining row's link-wide global-row index
  (`base[file] + row`). `file_globals` rows hold it, so references resolve straight to the
  definition and definitions need no numbering.
- `GlobalTable` views decode a tagged id from the defining symbol (name, section definition,
  binding, visibility); values of plain names live in a per-global-row column.
- Every other name keeps a dense id and a record, as today.

Feasibility facts (main 0a3f5650d5): 27 mutation sites (`at_mut`/`get_mut`); ~40 ELF sites
iterate all globals; the rest are views. Plain names must never be written except their value:
names the options touch (exports, versions, scripts, `--defsym`, `-u`, wraps, excluded libs)
are classified named up front.

Milestones (each measured on stage-gc, dead-4000, stage-select, stage-resolve, w8-gc, Zed):

1. Tagged ids in the table and views; iteration sites visit plain definitions; a checking mode
   compares every view against today's records.
2. Producer: definitions map over objects and members (the onepass map plus object definitions),
   references resolved by one probe, flagged names replayed into records; plain names never
   numbered.
3. Layout's per-global passes iterate plain definitions per file (Wild's per-file symbol pass).

Correction (same day): tagged ids do not work as written. Per-global side arrays (global flags,
dynamic-symbol maps, GOT maps, version ids, dead bits) are indexed by `GlobalId::index()`, so
ids must stay dense. The usable form is the keyed resolver's: plain names take dense ids from the
selection map's keys, with no per-row hashing of definitions. What that resolver still pays per
row (a fold into per-key cells) or per name (records) moves between stages rather than vanishing
as long as consumers read records; see "Route 2 results".

## Rewrite: Wild's model without per-name records (branch `rewrite/wild-model`, 2026-12-09)

Why (measured on stage-gc x16, clean memory, main 8b99d26902): everything both linkers do
costs Bald 37.8 ms against Wild's 46.6 (open, read, select, classify sections); Bald then
spends 21 ms in a resolve stage Wild does not have, and layout + write are level. The keyed
route (`rewrite/symbol-model-2`) shrank that stage but, made correct, came out level with main:
publishing keys and numbering like the walk cost what the keyed fold saved. What remains in it
(keyed path, stage-gc x16): per-key cells 2.0, per-row fold 2.4, per-name records 2.0, unkeyed
names 0.8, per-row ids 0.8, numbering 2; before it COMDAT dedup + GC precompute + member
reorder + options 4.8; after it `gc_early` 2.7. Wild pays for its counterpart of the per-row
ids (`definitions_out[i]`) and of the map; it has no records, no numbering, no per-key cells
apart from its map, and no GC precompute (its traversal is layout's).

Target:

- A symbol is a link-wide row (file base + index; `Rows` in the keyed resolver). Resolution's
  output is `definitions[row]` = the row of the symbol it resolves to (a definer is its own),
  or a marker for undefined, dynamic, absolute or linker-defined targets, filled while
  selection builds its map (first definition wins; precedence ties replay as today).
- No `GlobalId` numbering and no per-name `Global` record for plain names: a name's identity is
  its canonical row. Per-name state that some names need (COMMON size, TLS, versions, merged
  visibility, strong reference for `-u`, dynamic binding) lives in a side table keyed by
  canonical row, for those names only.
- Per-global arrays become per-canonical-row (sparse over rows, or dense by rank of canonical
  rows where a pass iterates names).
- GC traverses from reached sections through `definitions` (Wild's layout traversal), no
  precomputed target tables.
- Output symbol order follows canonical rows (deterministic, input order), not shard-first-
  occurrence numbering. Byte identity with main is lost on symbol order only; every step is
  checked by an output comparison that ignores symbol order (step 0) plus the suite.

Steps (each: correctness against main by the order-insensitive comparison and the suite under
a switch; timing on stage-gc x16, stage-gc, stage-select-x16, dead-4000, rustc-driver, Zed):

0. `scripts/elf-same.py A B`: equal ELF outputs up to symbol order (sections byte-equal where
   no symbol index lands; symbol sets equal by name/value/size/type/bind/visibility/section;
   relocations equal by offset/type/symbol name/addend; hash sections rebuilt and compared).
1. Canonical-row numbering behind a switch: global ids by canonical row order, so the walk's
   shard numbering goes; measure what dropping it alone buys (keyed: ~2 ms).
2. `definitions[row]` from selection for plain names; per-row ids read from it (the keyed
   fold's per-key cells and the records for plain names go).
3. Consumers off records, hottest first: GC (traversal through definitions, no `gc_early`),
   relocation scan, layout values and global flags, symbol tables, dynamic symbols, versions.
4. Drop the global table and numbering for links whose names are all plain; replay keeps the
   rest. Land when it beats main on the scorecard and the dense shapes.
### After rebasing onto main (2026-12-09, `rewrite/symbol-model-2`)

Against main d380bf4caa (15 rounds, `BALD_INTERNAL_DB_MID=1`): stage-gc x16 -1.5 ms, stage-gc -0.2,
stage-select +0.1, dead-4000 +0.6. Per phase on stage-gc x16: extract +2.3, resolve -5.4,
layout +1.0, write +0.4.

- Layout +1.0: `collect_global_records`' per-global pass costs 36 Mcycles against main's 19,
  and page zeroing in layout rises 24 -> 47 Mcycles. Not the compact tier: writing full
  records instead (an env-switched experiment) makes stage-gc x16 ~10 ms slower and
  dead-4000 +0.75.
- Extract +2.3 (77 Mcycles): the map build writing each listed definition's local index back
  (+31), members' per-row words (+20), objects' per-row words (+19).

Step 3 as scoped (the selection map's entry as the name's definition cell): the map holds
archive-defined names only, and members' definitions never probe their entries when
publishing (they take per-group words), so only references' fold work merges into an
existing probe. Per name after selection: loaded definers come from `definers` and member
times; objects' definitions need a count per entry (objects probe entries already); special
kinds need a bit per listed definition; a COMDAT-dropped definition is known only after
selection, so the one chosen definition per name needs a symbol read then (the fold reads
it in row order today). Bound: the per-key cells (2.0 ms, page faults) and the definition
rows' fold (most of 2.4 ms) on stage-gc x16, minus a random symbol read per plain name.

### Regression pass (2026-12-09, late)

- Layout +1.0 on stage-gc x16: the extra page zeroing is layout's first writes of plain
  globals' values (`write_plain` leaves the value column untouched). Prefaulting the columns
  at allocation moves it into resolve at a loss (+1.6 / -0.25); a separate 8-byte value
  column (name start moved into the core) gains nothing. Not fixed.
- Extract: the map build reads groups' lists in place (no serial regroup) and words gather
  in parallel (stage-gc x16 extract -0.7); published words go through an Fx map
  (0.13 -> 0.07 ms on dead-4000). Writing definition words from the map build directly
  was worse (+0.9: buckets write neighbouring ordinals of one group's array).

Against main d380bf4caa (21 rounds; Zed and rustc-driver 15): stage-gc x16 -1.5, stage-gc
-0.3, stage-select +0.0, stage-resolve +0.05, dead-4000 +0.4, Zed -7 (IQR wide),
rustc-driver +0.7 (IQR -0.2..+1.9). Outputs identical.

### Keyed numbering made correct (2026-12-09, night)

Keyed resolution numbered globals in map-key order; the walk numbers them by name shard, then
first occurrence. Output symbol tables follow global numbering, so keyed links differed from
main's in `.symtab`/`.strtab` order on 11 of 18 scorecard links, and cached relinks (which
reuse their archive selection and take the walk) differed from scratch links: seven relink and
warm/cold tests failed under `BALD_INTERNAL_DB_MID=1`. Earlier "outputs identical" checks had
compared the branch with itself. Fixed (2455545971, ff2a1e6b0c): the walk's numbering, and the
keyed path only when every input's row keys are published (no symbol-db fallback, which
numbered differently again). Keyed outputs are now byte-identical to main's on all 18
scorecard links and 5 shapes; the suite under the keyed path fails nothing the default path
does not.

Cost of the correct numbering, and where the branch stands against main d380bf4caa (clean
memory; 21 rounds, real links 15): stage-gc -0.5, stage-gc x16 +0.4..+0.8, dead-4000 +0.4,
Zed +7 (IQR +3..+19), rustc-driver +1.5, bevy +0.7 (noise). Prefetching the first-row cells in
the numbering pass made it worse. With map-key numbering gone, the keyed path no longer beats
main on real links.

Step 1 measured, then deferred (2026-12-09): with global ids in selection's map-key order
(the keyed resolver before 2455545971), all 18 scorecard links and the synthetic shapes are
equal to main's up to symbol order (`scripts/elf-same.py`; 8 byte-identical): numbering
reaches the output only through symbol-table order. Dropping the walk-matching numbering
(~2 ms on stage-gc x16) needs the walk to number the same way, or symbol tables to be written
in an order of their own; the latter is step 3's per-file symbol emission (Wild writes each
file's symbols from its own rows), which removes numbering altogether. So numbering stays as
is until then; next is GC's traversal through definitions (step 3's first consumer), which
needs step 2's `definitions[row]`.

### GC through definitions: design (2026-12-09)

Today (map from the code): `bald-gc-pre` turns every allocated section's relocations into
compact edges (local section ids, or global symbols renumbered to dense ranks with
`referenced`/`rank` bitmaps), plus pins, collectable bits and the `.eh_frame` FDE skeleton;
`gc_early` then resolves every referenced global into per-file target tables before the
drain. On stage-gc x16 (85% of sections die) that is the precompute inside resolve's first
4.8 ms, `gc_early` 2.7 ms, and edge building for sections that die.

Needs for every section, and what they become:
- `__start_`/`__stop_` referrers scan all sections of files that reference a marker: those
  files' edges only, built on demand.
- The FDE skeleton (`.eh_frame` only) and pins/collectable (headers and names): kept.
- The backrefs proof calls `precompute` on single objects: unchanged.
- The script alias rewrite re-expands live sections: reads their relocations again.
- Deferred relocation-table checks: the relocation scan, ICF and COMMON collection read only
  live sections' tables; each table is checked when the drain first reads it, and options
  with other readers (why-live, -r) keep the full check.
- The relink cache stores edges per file; relinks do not read them. A link with cached
  edges keeps today's engine.

Lazy drain: marking a section reads its relocations (`relas_for`); a local symbol gives its
section, a global goes through the resolution (row -> global -> definition, the walk's
`def_sections` first) with a per-global target cache; group rings and FDE arming as today;
dead-globals bits from `def_sections` (`recorded_dead_globals`). First gate: lld personality,
not `-r`, no cached edges, no start/stop referrers, no script alias edges.

### GC through definitions, step 1 result (2026-12-10): off by default

Implemented (37c3ff9a27): a lazy precompute (pins, collectable bits, `.eh_frame` skeleton; no
ordinary edges), a mark that reads a reached section's relocations through the final
resolution, table checks as the walk reads them, lazy `__start_`/`__stop_` referrers. Outputs
byte-identical to main; suite clean. Measured against main (clean memory, 15 rounds):
stage-gc x16 -2.2 ms on the keyed path (+2.8 on the walk path, whose mark lost its overlap
with resolution's tail), stage-gc -0.6, dead-4000 +0.5, stage-select +0.2, but Zed +46..54
(GC 8 -> 89 ms: 5.8 G cycles walking every live section's relocations on the critical path,
resolving each global edge through the resolution, where the eager precompute walks them
beside the parse, deduplicated, and resolves each referenced global once per file),
rustc-driver +1.4..2.3, mold +3..6, w8-gc +0.6..1.2. Liveness is not known before the mark,
and every cheap predictor (pipelined parse, archive bytes) holds for Zed too, so the policy is
off; the code stays for a per-file hybrid (eager edges where the parse computes them, lazy
targets) or for Wild's fused layout traversal.

Per-key cells, measured (2026-12-10, clean memory): the selection map's keys are nearly all used
(Zed 2,174,045 of 2,197,630; bevy 993,621 of 994,863; stage-gc x16 all 1,024,000), so
compacting the key space saves nothing. Cells on the arena's fresh pages (no up-front zeroing,
faults in the fold) lost again: stage-gc x16 +2.3 ms, dead-4000 +0.6, Zed and rustc-driver
level. Their cost is touching per-name memory at all; only a model without per-name cells
(each row's definition decided where selection already holds the name) removes it.

## Big-bang plan (2026-12-10, user chose the full rewrite; lands only when it beats main overall)

Why big-bang: the per-name costs depend on one another (cells and the per-row fold exist to find
each name's definition and first occurrence; first occurrence exists for numbering; numbering
sets symbol-table order, which the walk path must match or cached relinks differ from scratch
links; records exist because consumers read them). Removed one at a time, each moved its cost
or broke relink/scratch equality (keyed branch, lazy GC, numbering experiments above).

Model (lld personality, one-pass-selected links first; every other link keeps today's path):

- Rows: link-wide symbol rows (file base + global index), as `Rows` in the keyed resolver.
- `definition: Vec<u32>` per row, the row it resolves to, written where selection already
  holds the name (map entry or object probe), plus markers: undefined, dynamic, absolute,
  linker-defined, COMMON.
- A name's identity is its canonical row: its definition's row, else its first reference's.
  `GlobalId` becomes the canonical row (sparse over rows; no numbering pass). Per-global arrays
  become per-row or per-canonical-rank (one popcount table over a canonical-row bitmap).
- Per-name state only for names that need it (COMMON size, TLS, versions, merged visibility,
  `-u` strong reference, dynamic binding, duplicates): a side table keyed by canonical row,
  filled by today's replay for flagged names.
- Values per canonical row (layout writes them), flags per canonical row (`global_flags`
  already is one byte per global).
- Symbol tables: written in canonical-row order (input order of definitions), the same on the
  walk path, which numbers by canonical row too (so relinks equal scratch links); outputs then
  differ from main in symbol order only, checked with `scripts/elf-same.py`.

Order of work (each stage compiles and passes the suite on its own; speed only counts at the
end, but every stage is timed so regressions are seen):

A. A view API over resolution output (definition, value, flags, name, visibility, state by
   `GlobalId`; iteration over globals) that consumers use instead of `Global` records and
   `file_globals`; backed by today's tables. Migrate consumers crate by crate (the ~280 sites
   / 87 crates of the survey), hottest first: relocation scan and global flags, layout values
   and symbol records, dynamic symbols and versions, GC, ICF, scripts, output.
B. Canonical-row ids on both paths (walk and keyed) behind the view; symbol tables in
   canonical-row order; numbering passes deleted.
C. Definitions from selection: onepass writes `definition[row]` for keyed names (objects at
   their probe, members from their definers once selection settles); the per-key cells and the
   per-row fold go; flagged names still replay.
D. Records only for flagged names; plain names served from rows by the view.
E. Re-measure; then GC's fused traversal (lazy targets per file) on top of `definition`.

### Stage B done in its cheap form (a0a5cc89b7, 2026-12-10)

Keyed links number globals by selection's map keys (free); links one-pass selection takes up
always select afresh (a replayed archive closure publishes no keys and would take the walk), and
keyless-heavy links (more than one row in eight) take the walk, decided from the inputs. Outputs
equal main's up to symbol order; relink/scratch tests pass. Against main (clean memory, 15
rounds, keyed path): stage-gc x16 -1.7, stage-gc -0.35, Zed -4.8 (IQR -9.9..+2.4), stage-select
+0.1, dead-4000 +0.6, rustc-driver +0.9, mold +3.1 (IQR -0.8..+5.0). Walk-path links carry the
branch's overhead: mold resolve +1.4 ms (the global table's columns and `def_sections`), to be
removed before landing.

### Stage C design (2026-12-10): definitions decided in selection

What the keyed fold produces per key, and where it comes from instead:

| fold output | from selection |
|---|---|
| seen (key occurs in a live row) | object probe (every object row probes its entry); a loaded member's reference rows (`refs_of` probes); a loaded definer (definers list + load times) |
| definition count, the single definition's row | object probe counts object definitions and keeps the (input, row) of one; members: loaded definers (one definition row per member and name), the row found from the member's listed ordinal |
| reference visibility (strength max) | object probe (symbol at hand); member reference rows through `GsymMeta::REFERENCE_VISIBILITY`/`LOCAL_REFERENCE` where recorded, else the row |
| special row (COMMON, TLS, UNIQUE, variant, dropped/excluded, `-u`, long name) | checked at record time for the one chosen definition (its symbol, the COMDAT masks); several definitions replay as today |
| weak/visibility bits and name length of the definition | read at record time from the chosen definition (symbol, `GsymMeta.len`) |

Selection then writes one per-key summary sequentially per bucket (keys are bucket-contiguous)
instead of the fold's random per-row cell updates; the zeroed per-key cell arrays go. Unkeyed
names keep their shard fold. Bound: stage-gc x16 alloc 2.0 + fold 2.4 ms, Zed 5.9 + 9.1 ms,
minus the per-bucket summary pass and the record-time reads of chosen definitions.

### Stage C result (2026-12-10): C1 landed, C2/C3 dropped

C1 (e79e225fa4; main dc4ebe0e83): the one-pass map's hash table holds 4-byte indices into a
per-bucket entry vector (key order). Keyed branch: stage-gc x16 -1.8 ms, dead-4000 -0.3, Zed
-16; on main: stage-gc x16 -1.3, others level.

C2/C3 (patch `/root/scratch/stage-c2c3.patch`): entries carried a summary (seen, definitions
counted at object probes and from loaded definers, one definition's place, reference
visibilities, a replay bit), checked equal to the fold's on the scorecard (Zed: 2,169,811 plain
names either way, 56 more left to the record-time check), and the keyed resolver dropped its
cells and fold for a key-order pass deciding plain names from summaries and the chosen
definitions' symbols. Outputs byte-identical, but slower: stage-gc x16 +7 ms over C1 even
with bulk summaries and prefetching (extract +2.5: summary updates and the settle pass; resolve
+4.4: two key-order passes over ~64-byte entries and a cold read of each chosen definition),
Zed +16. The fold reads each row's symbol in file order and touches a 16-byte cell; any design
that decides per name from per-row data pays a cold read per name instead.

## Coordinated rewrite (2026-12-10, user's choice after the cache-efficiency round)

Target (stage-gc x16, keyed path): resolve 15.5 ms -> ~7 ms; everything else already beats Wild
by ~8 ms. The four cuts are built together and judged only combined (each alone moved its cost or
lost; see above). Outputs: equal to main's up to symbol order (`scripts/elf-same.py`); suite
clean under `BALD_INTERNAL_DB_MID=1`; real links (Zed, rustc-driver, mold, bevy) must not lose.

1. Pre-resolve stretch 3.1 -> ~1 ms: member extraction order without cloning each object
   (`/root/scratch/extraction-cell.patch`), COMDAT selection and the GC precompute fused per
   file (one walk of each file's groups and sections), link options built during extraction.
2. GC target preparation ~3 -> ~0.5 ms: targets per referenced row read from the keyed
   resolver's per-row ids and `def_sections` (plain names' sections, recorded) in the same
   per-file pass that writes the ids; no separate `gc_early` fill.
3. Per-name cells and fold 4.4 -> ~1 ms: definitions chosen in selection's map entries for
   archive names (stage C2 summaries), the chosen definitions' checks done per file in row
   order (not per key), cells only for flagged names.
4. Records 2 -> ~0.5 ms: plain names need no record write at all (the compact tier's
   definition column written by the per-file pass of cut 2); records only for flagged names.

Order: 2 and 4 share the per-file pass; 3 feeds it; 1 is independent. Measure after each lands
on the branch, but decide only on the combination.

### Coordinated rewrite: cut 2 landed, and where the Wild gap sits (2026-12-10)

Cut 2 (f5b4e1b780): the keyed per-row pass writes GC's target word for each referenced row of a
plain name; `gc_early` resolves only the rest. Byte-identical; stage-gc x16 -0.8 ms, stage-select
x16 -0.6, dead-4000 -0.3. prepare_gc's fill fell from 5.7 to ~0 Mcycles but the per-row pass
grew 3.2 (the extra `sections[key]` read; prefetching it was neutral).

Whole-run timelines (perf, 2 ms buckets, stage-gc x16): Bald's member scan runs 4-16 ms on 16
threads, selection 16-24, object parse + GC precompute 24-44 (`scan_sections`, `object_parse_impl`,
`strlen` of section names: ~150 cycles per section over 2.14 M sections), prepare / resolve 44-58,
GC through write 58-78. Wild loads and builds its symbol db 4-26 ms, then does all section work
(`resolve_sections`, ~345 Mcycles) and layout 30-66. Bald's back half is ~16 ms faster; its front
end through resolution is ~28 ms slower.

Ruled out on this host:
- Width: the post-expansion pool is 12 workers (`widths.wide`, also for an explicit
  `--threads=16`, via `explicit_wide_route`). 16 workers measured +2.4 ms on stage-gc x16, +1.3
  on stage-select x16. Per-thread sample rates match Wild's; the gap is work, not parallelism
  (SMT-weighted, Bald does ~26% more core work, matching 77 vs 61 ms).
- Page faults: Bald 74 k vs Wild 71 k. Bald zeroes ~2.3x the anonymous memory (clear_page 7.8% of
  cycles vs 3.5%); Wild loses 13.6% to mmap-lock spinning instead. Pre-sizing one-pass selection's
  per-bucket lists (the largest realloc-copy source) was neutral.
- `read_hpet` is 2.2% of Bald's cycles (20x Wild's) because this host's clocksource is HPET; it
  costs little on a TSC host.

So the remaining resolve cuts (1, 3, 4) are bounded at ~6 ms together; closing the rest needs
section work moved off the front end, which the lazy-GC measurement above shows costs Zed
unless the per-section walk itself is fused with layout (Wild's model).

### Phase-for-phase against Wild (2026-12-10, stage-gc x16)

Wild's `--time` (12 or 16 threads alike, ~61 ms): open 5.6, read symbols 9.3, populate symbol
map 4.9, resolve symbols 6.8, section resolution 15.1, layout 11.0 (GC traversal 2.9, symbol
addresses 5.4), write 3.0. Bald (`--stats`, keyed path, ~76 ms): startup 1.7 + expand 13.6
(= Wild's open + read symbols), extract 26.8 (selection ~8 = Wild's map + resolve 11.7; parse
and GC precompute ~19 vs Wild's section resolution 15.1), then a resolve phase of 16.5 ms that
Wild has no counterpart for, gc 1.2 + layout 12.6 (Wild 11.0), write 3.4. Inside resolve:
~3.6 ms before resolution (member reorder, COMDAT, GC precompute, options), 11.4 ms resolve arm
(keyed resolution ~7.5 with layout's classify prepass ~3 sharing the cores), gc_early 1.1.

So the gap is the resolve phase itself: selection already decides every archive name's
definer, and resolution then folds every row again, numbers globals by compacting keys, and
writes records. Landed meanwhile: one-pass selection parses members four per task, fetching the
next member's headers (main e7e79b02d7; stage-select x16 -1.6 ms, Zed -13 ms). Measured and
dropped: the same look-ahead in the archive member scan (expand unchanged), 16 workers.

### Keyed resolution after the per-row summary (2026-12-10)

Stage markers on stage-gc x16 (ac062c6ec6): fold 2.6 ms, per-key pass (records + per-key
summary) 2.7, per-row pass 1.2 (from 4.4 before the summary), unkeyed 0.4, replay 0.2; the 2.7 ms
"alloc" window is mostly layout's classify prepass sharing the cores. Resolution's own work is
~7 ms, against Wild's 6.8 ms "resolve symbols". Measured and dropped:
- Cut 4 alone (records at definition rows): +0.3 ms; superseded by the summary pass.
- `seen` in the definition cell's spare byte: neutral.
- Write prefetch (`prefetchw`) for the fold's cells: neutral.
- Selection marking a name's only definition (word bit 0) so the fold stores without an atomic:
  the `lock cmpxchg` hotspot disappears but the stall moves to the next load; neutral. The fold
  is bound by its scattered cell lines, not the lock.
- Parallel merge of the per-file GC precompute pieces (`precompute_pipelined`): neutral.
Before resolution: COMDAT and the GC merge 1.36 ms at under half the cores' cycles, link options
0.64 ms.

### Cut 3, Wild's first-definition design (2026-12-10): no gain, dropped

Wild settles a name with no alternative definitions when it builds the symbol db (the first
definition, input order) and re-resolves only names with alternatives after loading and COMDAT
(`resolve_alternative_symbol_definitions`, 0.01 ms on stage-gc x16). The Bald equivalent built:
selection publishes a byte per key (one loaded member alone defines the name, once, and no object;
plus the visibilities its references carry, folded into the map entry the reference lookup
already holds), and the keyed fold skips those names' reference rows in plain members. Outputs
byte-identical; stage-gc x16 +2.6 ms, stage-select x16 0, dead-4000 0. Cause: stage-gc x16's
members have no undefined globals at all (64 definitions each, references are section-local), so
every fold row is a definition, which both designs pay; the per-row byte lookup only added work.
A first version that seeded cells from selection's recorded definition rows was worse (+6.7 ms:
a scattered store per definition row in selection, a scattered cold symbol read per name in the
resolver, where the fold reads symbols in file order).

So on these shapes the keyed fold is per-definition work at about Wild's cost; the remaining gap
is not in resolution's per-name passes.

### Both sides against Wild (2026-12-10, stage-gc x16 unless noted)

Symbol side: one-pass selection before its fixpoint scope takes ~6.3 ms (definition lists 1.8,
map build 3.5 of which over a third is the kernel zeroing the map's fresh entries, 40 bytes a
name; definition words 0.8; object scan 1.1, refs 0.3), against Wild's 4.9 ms "populate symbol
map". The fixpoint scope (17.6 ms) is the member parse and GC precompute it spawns. Shrinking an
entry to 32 bytes is worth ~0.2 ms; not pursued.

Section side: lazy GC (37c3ff9a27) re-measured with a per-file memo of each file's resolved
global targets (the eager precompute's dedupe). Outputs byte-identical. Zed +39 ms (was +46..54):
extract -14, resolve -38, gc 6 -> 105 ms (lazy walk 5.8 G cycles against the eager precompute's
2.4 G: the walk reads 2.8 M of Zed's 6.3 M sections' relocations in reach order, with 168 k page
faults the eager parse would have taken while streaming each file). stage-gc x16 -0.9 ms (the
memo costs it ~1.3 ms): its live graph is one section in every one of the 16,001 files, a single
chain the mark walks serially, so each step's latency (a cold relocation read) is the cost; the
eager precompute makes each step a table lookup. Per-file precompute on first reach would do all
of x16's work (every file is reached). Policy stays off. Wild avoids the trade by reading each
live relocation once for both GC and the relocation scan; that fusion is the remaining route.

### Layout and setup against Wild (2026-12-10, stage-gc x16)

Layout after GC (markers): bin_core with scan_prepare 7.6 ms, binscan 1.1, base 0.5, address
assignment 3.7 (Wild's "assign symbol addresses" 5.4). perf's default sample-rate cap
(`perf_event_max_sample_rate` 16000, 25% CPU) throttled earlier timelines into alternating empty
0.5 ms windows; with the cap raised the bin_core window is fully busy: relocation global flags
~2.2 ms, classification and chunking ~2.75 ms, merge scan and bin core ~1.5 ms.

- Landed (main 2d5b5b8a8c): `build_global_flags` reads no symbol for a GC-swept global
  (stage-gc x16 -1.1 ms).
- Measured and dropped: deferring the classify prepass to after GC when --gc-sections is on
  (stage-gc x16 +2.5 ms, Zed +34 ms: the prepass does work the post-GC path does less well); a
  parallel take-and-merge of the pipelined GC precompute pieces (+0.7 ms).
- Branch: the GC pipeline holds compact per-file records (`FilePre`) assembled once, instead of a
  `GcPre` per file merged serially (stage-gc x16 0, dead-4000 -0.47 ms).

Setup before resolution: COMDAT and the keyed `ready` check 0.6 ms beside the pipelined GC
precompute 1.35 ms (taking the pieces 0.3, the per-file pass 0.75 with little CPU, assembly 0.2),
then link options 0.6 ms. The vendored rayon's idle wait reads the clock twice per wait; on this
host's HPET clocksource each read is a slow syscall, which inflates these short, mostly idle
windows.

### Small items, round 2 (2026-12-10)

Landed on main (2336d65182): merge-string validation scans the one-byte section classes rather
than every 64-byte header; the GC pipeline's per-file records (`FilePre`) are read in place from
their slots (the old take-and-collect wrote fresh vectors whose first touches faulted in 2 MB huge
pages on the critical path). Main: stage-gc x16 -0.4 ms, dead-4000 -0.4; keyed branch -1.6 and
-0.8, Zed -6 (noisy).

Looked at and left:
- `pack_file`'s look-ahead prefetch on mostly-dead files: neutral when disabled; the cost is
  streaming the 4-byte active-section words.
- `Chunks::push`: its cost is first-touch faults on each file's ~800-byte inline chunk array.
- `build_object_symbols` reads every global's symbol type (25% of its time on one `and`): a
  swept global's flags still carry TLS, which debug-section relocations against dead globals read,
  and the type can come from an undefined reference, so the read stays.
- The keyed `ready` check counts every row word serially, but beside the longer GC arm.

### Small items, round 3 (2026-12-10, on main)

Main now matches the keyed branch on stage-gc x16 (75.8 vs 76.3 ms) and beats it on dead-4000
(10.8 vs 11.9), so small items go to main directly. Landed: the archive member scan builds its two
section-name searchers once (main 13b0ea5be4; -0.2..-0.4 ms, near noise).

Measured and dropped: skipping `alloc_zeroed`'s memset for carves from a fresh bump chunk (neutral;
the memset faults come from realloc growth of one-pass selection's lists, not zeroed allocations).

Inherent, left: the member scan's first read of every section header (137 MB, cold; it needs
them all for the symbol table, group and LTO checks) and parse's `strlen` of section names (cold
shstrtab, ~60 cycles a call; lengths could come from the member scan's pass over the same table,
but only through new plumbing from scan to parse). Main's whole-run top on stage-gc x16 (Mcycles):
walk resolver 347, member scan 311, page clearing 249, section scan 230, `strlen` 128, parse 114,
the member scan's searches 99, `read_hpet` 95, GC file precompute 95, `build_object_symbols` 94.

### Small items, round 4 (2026-12-10, on main)

- Landed (c0614839d6): re-place patches take edits that take a protected export's address; a full
  link binds protected exports locally since e2dbb06b28, and the refusal now applies only to an
  image whose link still left those addresses to the loader.
- Dropped: section-name lengths from one memchr pass over each object's name table instead of a
  `strlen` per section (byte-identical; Zed +8.7 ms, stage-gc x16 +0.4).
- Host: GNU 2.44 references, LLVM 22 and the ppc64be musl sysroot are configured as
  scripts/setup.sh does; the full `bald` suite passes with no skips.

### GC on main, the overlap-preserving lazy targets (2026-12-10): no gain, dropped

Instruction and cycle accounting against Wild at 12 threads (stage-gc x16): Bald executes 4.0 G
instructions to Wild's 2.6 G at the same IPC; in cycles the gap is symbols +514 M, GC +344 M,
kernel +272 M, strlen/memcpy +128 M, section classification +28 M. Main's GC there: `file_pre`
113 M, `prepare_gc`'s target fill 92 M, parse-time relocation handling 86 M, dead-globals bits
30 M, the mark itself ~3 M.

- Lazy GC (the branch's 37c3ff9a27, ported): CPU on x16 unchanged (its own per-section passes
  replace the relocation edges), Zed +27 ms (the eager precompute ran on cores the parse left
  idle). Not landed.
- Relocation tables listed by the section scan, so the relocation parse reads only their
  headers: no change in its cycles (the cost is the per-table work). Dropped.
- Lazy targets that keep the mark beside `finish` (copies of the rows and one word per global's
  section definition, resolved on first read): GC cycles 133 -> 83 M on x16, but the early stage
  fell 0.5 ms while the drain beside `finish` grew 0.55 ms: the x16 mark is one chain of 16,000
  sections, and each step's first resolution adds dependent reads to its latency. Zed +12.7 ms,
  stage-select x16 +0.7. Dropped (kept in /root/scratch/gc-lazy-targets-overlap.rs).

So the eager GC is at its floor on these links: its precompute either overlaps idle cores (Zed)
or, on x16, sits off the chain whose latency bounds the mark. Wild's traversal pays the same
chain (2.9 ms).

### Resolution walk and fresh memory on main (2026-12-10): no gain, dropped

Main's walk on stage-gc x16 is 16 shards on 12 workers: a round of 12, then 4 (shard ~4 ms
when 12 run at once, ~2.2-3.3 ms when 4 do: the walk is bound by memory traffic, not by
scheduling). Its occurrences are 1.008 M first definitions of fresh names, 16 k later
definitions and 16 k references (no weak or non-default-visibility references). Tried, outputs
unchanged, none kept:

- Each shard's walk split into three parts by shard-local number, each part rescanning the
  shard's occurrences: x16 +1.25 ms, select x16 +1.8 (the walk's cycles +36%).
- Four extra OS threads taking the round's last four shards (16 walks at once on CCD0's 16
  CPUs): x16 -0.4 (noise), select +0.6, dead-4000 +0.4.
- Lookahead off: x16 +4 ms (it pays for its ~14% of the walk's cycles).
- Undefined globals from a list of the walk's referenced-first globals instead of a scan of
  all of them: level everywhere.
- Kernel zeroing: `clear_page` is ~250 M cycles against Wild's ~50 M; Bald takes ~700 MB of
  fresh pages per link against Wild's ~480 MB, half of the zeroing in the 72 huge pages of
  mimalloc's advised arena. Without huge pages (`MIMALLOC_ALLOW_THP=0`) x16 is +3.0 ms,
  dead-4000 +0.4: the TLB gain outweighs the zeroing. A smaller footprint is the lever, not
  the page size.

Found on the way and fixed on main (ad67069612): back-to-back links sized their pools from the
previous link's teardown (x16 alternated 12 and 4 workers, 78 and 140 ms).

### Fresh-memory footprint, first cuts (2026-12-10, on main)

With huge pages off (each fault one 4 KiB page), stage-gc x16 faults 444 MB against Wild's ~280.
By innermost Bald frame: resolution's walk and numbering 89 MB (the 56-byte `Global` per name is
most of it), one-pass selection 75, section classification's per-section classes 34, output
preparation 32, member scan 25, relocation parse 23, phase-1 occurrences 22, archive parse 21,
object parse ~30 (per-section class, hint and size arrays), GC precompute 17. x16 has 2.1 M
sections and 1.06 M symbols, so each per-section byte costs ~2 MB and each per-symbol byte ~1 MB.
Landed:

- No output preparation before GC for reservations up to 256 MiB (10dba8c746): x16 -3.5 ms; the
  quarter prepared early bought nothing on Rust release or w8-gc.
- One-pass selection's per-group bucket lists counted, then placed (25f3afad2e): x16 -1.2 ms.

Against Wild (12 threads) after both: x16 72.4 vs 61.0 ms, select x16 38.5 vs 35.6, dead-4000
10.9 vs 12.1. The rest of the footprint is the per-record layout itself (per-name `Global`s,
per-section arrays in four crates), which only the record redesign shrinks.

### Where x16's gap to Wild sits in time (2026-12-10, main d95fdf248b)

Phase marks (timer phases plus resolution marks, a perf run at one sample per 100 k cycles)
against Wild's `--time` (12 threads):

| Work | Bald (ms) | Wild (ms) |
|---|---:|---|
| startup, through the pool | 3.3 | 0.5 (pool; exec not shown) |
| member symbol scan (expand) | 12 | 9.5 read symbols (+7.3 opening inputs) |
| selection's name map | 5 | 4.5 populate symbol map |
| member section parse and GC precompute | 17 | 14.7 section resolution |
| resolution (classify prepass beside it) | 15.8 | part of 7.0 resolve symbols |
| GC, layout, write | 15.4 | 14.3 |

Inside resolution: the classify prepass holds 10-12 workers for the first ~3 ms, numbering and
phase 1 follow, then ~1 ms of `clear_page` (the fresh global table), the walk (~4 ms on 12
workers, then ~1.5 ms on 4: 16 shards), another fault burst, and gc_early (~2 ms). Swapping
the join so the resolve arm gets the workers first: x16 +0.02, select -0.31, dead-4000 +0.04
(noise). The window is nearly full, so ordering cannot win much; only less work can.

`Global` without its address (d95fdf248b, 48 bytes): Zed debug -7.3 ms, x16 level. Padding it
to 72 bytes had cost x16 1.6 ms; the cost is not linear in the size.
