# Design proposal: replaying PE archive selection from recorded facts

Status: stages 1 and 2 are implemented, in a narrower form than proposed,
with index hints for recorded names in place of stage 3; see "As built" at
the end.

## Problem

An edit that changes an object's external declarations (adding an
`#include` that adds calls) makes a PE `/INCREMENTAL` patch select archive
members again. Today that is a full load: every archive is indexed and every
member the walk reaches is parsed into a `CoffObject`, after which the patch
is retried with the new selection (`bald_pe_driver::link_inner`,
`request.retry_archive_selection`). On the Debug Clang 22.1.8 replay (Ryzen
7700X, 8 cores) after 4c79042a76:

| Part of an `#include` relink | Time |
|---|---:|
| First patch attempt, declined (`ArchiveSelectionChanged`) | ~100 ms |
| Full load: init 40-70, archive index ~75, extraction ~270 | ~490 ms |
| Retried patch | ~700 ms |
| Total | ~1.3 s |

The load is CPU-bound, not latency-bound: parsing every selected member in
one parallel batch up front made extraction slower (335 vs 270 ms). Its 2.5
CPU-s are member parsing (`CoffObject::parse_impl`, 1.1 s), name lookups
(`PlannedSymbols::new`, 0.6 s), page faults (0.5 s) and the serial walk
(~0.03 s of logic). The replay's libraries hold 2,501 members with 29.5 M
symbol records, of which 3.8 M (12.9%) are external; their names total
512 MB.

## Goal

Recompute the selection a full load would make, exactly, without parsing
unchanged members or hashing their names. Target: the re-selection load from
~490 ms to ~150 ms, so the Clang `#include` relink from ~1.3 s to ~0.95 s.
Fresh and `/INCREMENTAL:NO` links are unchanged.

## What a retry needs from the load

`try_selected` consumes only `Selected` (bald-pe-incr-selection): the
selected objects' names in load order, digests for objects from changed
files, the short imports' fields, and the archives' bytes. The parsed
objects are dropped unless the retried patch fails, in which case the full
link continues from `loaded` and needs real objects.

## Design

### 1. Recorded facts (written by every PE link that records patch state)

Per archive, keyed by the archive's file identity (path, size, mtime, change
stamp, as the cache's notes already trust):

- for each member the walk can load: its offset, kind (COFF, import, thin),
  and its walk facts, the `queue::Parsed` contents in archive-relative form:
  defined, weak and undefined external names in symbol order, the default
  libraries its directives name, its `/ALTERNATENAME` pairs, and flags for
  everything the load loop reads from an object (exports, entry, subsystem,
  `/INCLUDE`, other directives, `main`-family definitions, machine, sections
  that make it order-dependent);
- names are not copied: each is a reference to its bytes in the unchanged
  archive file, plus a resolution hint: the (archive, symbol-index position)
  that defines it in this link, when one does.

Only archives whose identity changed are written again, so an edit rewrites
one library's record (a few MB), not the 3.4 GB corpus's (~30 MB in all).

### 2. Replay (a retry only, lld-link mode only)

1. Index archives as today (`pe-archive-index`, ~75 ms; a later stage can
   reuse recorded index IDs too).
2. For each member in an archive whose identity matches its record, build
   its `Parsed` from the facts: a resolved name takes the ID of its
   (archive, position) from the index's `index_ids`, an array lookup; only
   names no index defines are hashed and interned. Members of changed
   archives, and changed objects, are parsed as today.
3. Run the unchanged `queue::walk_with_optional` once, with the previous
   link's final library list, the recorded entry and the recorded stage-two
   roots: each extraction round replays the walk from scratch, so the last
   round's inputs decide the selection.
4. Build `Selected` from the walk's order, the short imports it loaded and
   the archives' bytes, and retry the patch.

### 3. Eligibility: fall back to today's full load unless all hold

- lld-link mode, x64 or ARM64, no LTO input, no `--wrap`, `/WRAP`,
  `/FORCE`-style or auto-import machinery, no thin archive in the walk;
- every archive the walk reaches has a matching record, or its members are
  parsed;
- the default libraries the selected objects name equal the previous link's
  list (a new or vanished request changes the round structure);
- no selected object, new or old, has export, entry, subsystem, `/INCLUDE`,
  `/ALTERNATENAME` or other directives the extraction loop acts on beyond the
  walk, unless its facts are unchanged from the previous link and it was
  selected then too;
- entry inference's inputs are unchanged: the eager objects' `main`-family
  definitions and the stage-one libraries;
- no member drops out whose facts named a library or a directive above.

Each check is cheap and conservative: a refusal costs today's full load.

### 4. Verification

- A test-only mode (`BALD_INTERNAL_TEST_PE_REPLAY_CHECK`) runs both the replay
  and the full load on every retry and fails if their `Selected` differ.
- The replay harness and `pe_relink_fuzz`/`incremental_pe` run with the check
  on; `fuzz-archive-members-pe.py` gains relink cases.
- Audit before stage 2: nothing in extraction may depend on the numeric
  order of name IDs, since replay interns in another order than a full load.

## Stages

1. Record facts at the end of each recording link; measure the write cost
   (it must stay well under the 60-ms gain it buys per relink) and size.
2. Replay with every eligibility check, the verification mode, and the
   fallback; ship behind the check until the replay harness and fuzzers agree.
3. Reuse recorded index IDs for unchanged archives, if `pe-archive-index`
   still matters.

## Risks

- Exactness: the walk is unchanged, but its inputs come from facts. A fact
  the record misses silently changes selection; the verification mode and
  fuzzers are the guard, and every unsure case falls back.
- Write cost: recording runs before process exit on Windows. It must be
  incremental per archive.
- Scope: several sessions of work in the most compatibility-sensitive code.

## As built

Replay does not build `queue::Parsed` or run a separate walk. The ordinary
extraction walk runs unchanged; only how it reads a member changes:

- `bald-pe-selection-facts` records, per archive, each parsed member's
  `SymbolPlan` (`bald-pe-symbol-plan`): its names in interning order as
  references into the member's bytes (or inline bytes for names built from
  directives), their defined flags, its weak aliases' names, and the
  alternate-name and export flags. Records live in `<cache>.pe-selection/`,
  keyed by the archive's path and identity.
- On a retry (`request.retry_archive_selection`) in plain lld-link mode, a
  member with a record is read with `CoffObject::parse_light` (no symbol
  table) and its summary is built from the plan. It interns its names at the
  point a parsed member would, in the same order, so name IDs equal a full
  load's and the order-of-IDs audit was not needed. GNU mode, LTO, member
  rewriting, thin and lazy-object members parse as before.
- Recorded members join the speculative parallel waves: the light parse,
  the record decode and the name lookups run there; interning stays serial.
  Done serially instead, replay made extraction slower (~700 ms vs ~270 ms).
- Light objects are parsed in full where symbols are needed: duplicate
  suspects, and every light object when the retried patch declines and the
  full link continues.
- `BALD_INTERNAL_TEST_PE_REPLAY_CHECK=1` parses each replayed member too and
  fails the link if its plan differs from the recorded one.

Debug Clang 22.1.8 `#include` replay (`bench-incremental-windows.py --kinds
print --steps 3 --edits-per-file 3`), same machine: extraction ~270 →
~205 ms; relinks 1.49/1.28/1.27 → 1.37/1.20/1.19 s, all patched. Check mode
found no mismatch.

A profile of that replay put 55% of extraction's CPU in
`PlannedSymbols::from_plan`: hashing ~3.5 M recorded names and probing the
name table, about 150 ns each, mostly cache misses on the table and the
names' bytes. Index hints remove most of it. Each recorded name that an
archive's symbol index also holds carries a hint: an archive in the
record's table (path and identity) and the position of the entry in its
index. Hints come from the link's `definers`/`definer_ranks` and the
member's summary, so recording hashes nothing. A replay resolves the table
to this link's slots, keeping only archives whose path and identity match.
A hinted name then takes `index_ids[position]` and is neither hashed nor
read; check mode also compares each hinted entry's name with the member's.
The index is interned before extraction, so the ID equals the one a lookup
would find. Extraction ~207 → ~146 ms; relinks ~1.20 → ~1.13 s.

The light parse then took a third of extraction's CPU: each replayed
member's section headers (tens of thousands in a Debug object) read,
checked and copied, faulting in their pages, only to find its `.drectve`
section. Records (`BPESEL03`) now hold that section's index, offset and
size, or that a member has none or several; a member with one or none is
built by `CoffObject::parse_replayed` from its file header and that section
alone, and has no sections until it is parsed in full. Before the patch
nothing reads a replayed member's sections (suspects, LTO and the full link
after a declined patch parse it in full first); check mode compares its
machine and directives with a full parse. Extraction ~150 → ~97 ms;
`#include` relinks ~0.70 → ~0.64 s.
