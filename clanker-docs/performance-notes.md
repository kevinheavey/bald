# Performance notes

Rejected or bounded experiments, kept so they are not retried blindly. The
numbers are historical; measurement rules are in
[BENCHMARKS.md](BENCHMARKS.md).

## Choose COMDAT groups by input file (2027-01-02)

Yauld records the winning COMDAT with a flag on the signature in
`Resolve.cpp`. Auld also marks the signature in `InputFiles.cpp`. Bald
walked the files once per name shard. A worker then read a small part
of each file and returned to the next file in load order.

Give each group an ordinal in load order and each signature an entry
in one concurrent table. A worker walks all the groups in its file.
An earlier group can replace a later winner. The worker that replaces
it marks the old group as discarded. Build the per-file discard masks
after the last claim. The first occurrence still wins regardless of
worker arrival order.

The table uses the same shard, confirmation hash and length as the
sharded walk. Keep the existing walk for small file sets, excessive
probe chains and fields that do not fit. On fallback, no discard mask
has been published. Delaying the existing per-file sort until this
fallback did not improve the Chromium results.

In alternating warm eight-thread links on a Ryzen 9 7950X3D, this change
alone against `125f46aadc` saved 8.4 ms of resolution on x86-64 Chromium
and 7.6 ms on Arm64 in three and four clean pairs respectively. The
paired median change in output-ready time was −6.6 ms and +0.2 ms.
Peak RSS fell by about 25 and 59 MiB. The runs used small pages and
no build ID.

The final build was also tested against
`5b5cbab806`, which includes the short CREL tables. In six pairs per target, resolution saved 2.1 ms on
x86-64 and 6.0 ms on Arm64 while peak RSS fell by 24 and 65 MiB.
Output-ready times were mixed at +5.7 ms and −6.8 ms respectively.
Input expansion varied by over 100 ms before reaching this code.
These timings are paired medians and include the slow expansions.

## Store short CREL tables together (2027-01-02)

Yauld's `Binding.cpp` counts surviving relocations and decodes them
into one array per file. Auld's `RelocsCrel` can iterate the input bytes
directly. Bald reads relocation graphs before it knows which sections
survive. Even when every relocation fits in eight bytes, each decoded
table used a separate allocation and a full slice descriptor.

When there are fewer than 2²⁴ input sections, each ordinary table number
fits in the low 24 bits of a section slot. A nonzero high byte can hold
the row count of a short table, leaving its starting row in the low bits.
Collect those decoded rows in one array per input file. Copy just the
used rows into link storage. Retaining spare capacity was expensive on
Chromium.

Only use this for ordinary explicit-addend CREL tables on sections
that contribute graph edges. Keep the existing decoder for wide fields,
long tables, ordered inputs, implicit addends and full arrays. If decoding
the short form fails, leave the count and prefix unchanged and let the
existing reader diagnose the input. Editing a table expands the descriptors.

Against `a212052174` the median paired change in output-ready time
was −13.9 ms on Arm64 Chromium and −0.3 ms on x86-64 Chromium, in
five and four pairs respectively. Peak RSS fell by about 5 and 14 MiB.
Godot and Clang changed by less than 2 ms. These are warm eight-thread
links on a Ryzen 9 7950X3D with small pages and no build ID.

## Padding executable sections after folding (2027-01-02)

Yauld assigns adjacent input sections to output ranges of about 2 MiB.
Forcing Bald's existing ordered jobs on these links added about 5 ms
to the x86-64 Chromium writer and 11 ms to Godot's. Constructing the
full list of jobs is substantial work.

On fresh links with folded aliases, collect the gaps and extent of each
file while copying. Both operations need the same placements and the
same test for a folded alias. Publish a file's gaps only after visiting
every placement. The existing fill pass still deals with out-of-order
sections, veneers and linker-owned bytes. Keep the two walks separate
for relaxation, cached plans and incremental slots. Without folding,
the combined walk cost 13 ms on Godot in an earlier trial.

An initial version saved a median 5.9 ms in the writer and 7.4 ms
overall in ten paired x86-64 Chromium links against `a212052174`.
Six Arm64 Chromium pairs saved 1.0 and 3.3 ms. Five Godot pairs and
four Clang pairs gave +2.0 and +0.5 ms overall.

After moving the collection into the code fill crate, three clean
pairs on each Chromium input saved 8.4 ms (x86-64) and 5.4 ms
(Arm64) in the writer. Excluded one pair on each input with competing
work on sibling threads. The whole links were 13.9 and 27.7 ms
faster, but layout alone varied by over 16 ms on Arm64. Godot and
Clang changed by −2.4 and +0.6 ms overall. These are warm eight-thread
links on a Ryzen 9 7950X3D with small pages and no build ID.

## Collecting local symbols without copying them twice (2027-01-02)

Auld and Yauld can read local symbols from the input again at write time.
Yauld also remembers name lengths. For an ordinary x86-64 or AArch64 link
in LLD mode, Bald now keeps the input index, output section and name
length in eight bytes per emitted local. The writer has the original
symbol, its name and the resolved value available. The selector still
does the TLS checks. Changed sizes, extended output indexes, IFUNC
rewrites and callers needing origin arrays use the full records.

A first version kept larger rows. It saved little time. With eight-byte
rows, staging the names separately still cost another traversal of the
input symbols. Write the names with their symbols when there is no build
ID to hash. Keep the staged path for a large string table with a digest.

In three x86-64 and four AArch64 Chromium pairs against `b85e2c9aaf`,
the median time spent writing fell by 5 and 6 ms. Peak RSS fell by 34
and 127 MiB. These were warm eight-thread links on a Ryzen 9 7950X3D,
using small pages and no build ID. Whole-link times moved by more than
the writer alone on x86-64. The short run gives a better estimate of
the change in memory use than of its effect on total elapsed time.

## Which lazy names a version script can ask for (2026-12-31)

A version script can require an exact name to be defined even when
the only definition is in an archive member the link never extracts.
In LLD mode, keep the possible lengths of each exact global name and
its two versioned spellings. A collision modulo 64 costs a full name
check. A deferred member already has the lengths in its metadata,
so a miss can also save building the symbol rows.

Keep default versions separately. For instance, a request for `foo`
can succeed with only `foo@@LONG_VERSION_NAME` in the archive. A
wildcard script needs no literal list but still needs these aliases.
Use the full list for exact local and C++ patterns, IR, scripts
extended by an exports section, and scripts with `PROVIDE` queries.
For `PROVIDE` alone, filter by the names already collected.

The length filter handles up to 64 patterns and 16 distinct length
buckets. On one Linux x86-64 host, the LLD links of FFmpeg and
ffprobe with a global wildcard used 2.0% and 2.4% fewer instructions.
An archive with 512 members and eight absent requests used 13.9%
fewer. Checking the request type for every name could add 2% on
same-length inputs. Choose the scan once per batch of members.

## Default versions in archives (2026-12-31)

An archive member defining `f@@V` can satisfy a reference to
`f`. GNU mode also records `f@V`. An independent definition
of `f` in the same member changes when that alias can block a
lookup. Undefined references do not count as definitions.

Bald used to keep a set of every defined name in each such member
until it had processed the entire archive. The versions are already
sorted by member. For up to four versions, scan that member's symbols
for the plain spellings. Above four, keep a set just for that member.
Reuse the full name's hashes from its symbol row, and reuse storage
for the single-at aliases in GNU mode. The search for a double at
sign still accepts an earlier single one in the base.

These are specialized cases. Of 177 installed archives sampled on
one Linux host, only `libbsd.a` had a default version. In generated
GNU links, a member with one default version and 32,768 short names
took 11.93 ms with one worker, down from 12.82 ms. An archive of
256 unneeded members, each with one default among 256 names, took
5.85 ms with six workers, down from 8.39 ms. Each comparison used
120 pairs across ten executable copies. The combined changes
improved 23 of 52 cases with no confirmed loss. The direct scans
alone improved 13 over using one set per member throughout.

## Skip unrequested Mach-O library exports on fresh links (2026-12-31)

[Lingua asks its libraries for the exports a link needs](https://github.com/autobutler-org/lingua/blob/860d6e76bb99c24d952ac60da1cfba68cdd5cb43/src/build/link/macho.rs#L492-L513).
Once Bald has interned the object symbols, command-line roots and
synthetic names, it can look up an export before allocating an ID
or recording a provider. Always consider the Objective-C dispatcher
that a selector stub can call. With at most 1,024 interned names,
a 64-bit mask of lengths can also reject impossible matches.

Use this for at least 128 exports when all possible imports are
known. Keep the full set for incremental links, where an edit
may introduce a new reference. Weak library diagnostics, aliases,
late references and export patterns can also need unseen names.

On Linux, two Rust clients at two optimization levels linked
against the Rust standard library for arm64 and x86-64 macOS.
The eight builds in four link modes used 8 to 25 percent fewer
instructions. With a small optimized x86-64 client a fresh link
went from 4.57 million instructions to 3.47 million.

## Filter large Mach-O text stubs by the names the link needs (2026-12-31)

[Lingua asks its libraries for the exports a link needs](https://github.com/autobutler-org/lingua/blob/860d6e76bb99c24d952ac60da1cfba68cdd5cb43/src/build/link/macho.rs#L492-L513).
Bald already trims text stubs. It used to build a table of every
export even when a small object needed only one of them.

With at least 512 offered names, collect the requests if there are
at most 4,096 input symbols and roots, together no more than a quarter
of the offers. Keep the original algorithm for aliases of earlier
stubs and for patterns. A section definition can cancel a request
in either input order. A selector stub still needs its dispatcher.
Filter in the order of the library, counting only the surviving
exports from its own prefix.

On Linux, a fresh arm64 link of one request against a generated
131,072-name text stub took 14.46 ms with one worker, down from
20.88 ms. Across two targets and one and six workers, 24 of 52
comparisons showed an improvement and none showed a slowdown.
The largest stubs are stress cases.

## Finding and recording wrapper bindings (2026-12-31)

The archive scan looks for a short list of wrapped names among
millions of globals. A long name used to disable the length
filter for the whole list. Fold lengths modulo 64 and use ten
more bits from the sample recorded at parse time. A miss in
either filter rules out a match. On a hit, check the exact length
and sample before reading the spelling.

The sample omits parts of long names. Thousands can agree on it.
Sort stably by length, sample and spelling so the first entry for a
duplicate still wins. Check the first candidate directly. For a
long tail use a lower bound to find the first equal spelling.
Bound the linear scan to a short tail.

With many wrapped names a file usually mentions only a few of
them. The late scan allocated and cleared a table for all names,
then walked every slot again to save those few. Keep the table in
the parallel job. Record each slot on its first mention and take
its final binding when the file is done. Taking the binding clears
the slot for the next file. Combine the records in input order.

When an object can define default versions, the name to look up
can be just the part before `@@`. Trying every wrapped prefix
against every global took longer than the actual lookup for large
lists. For up to four names keep the prefix test. With more names
and at most four distinct lengths, try the possible ends. A name
either ends there or has a default version there. Check the full
spelling and definition as before. Use the measured global length
when available. Simply dropping the prefix test cost 7 to 12% on
several inputs with long mangled names.

Multiple `-u __real_foo` requests can ask the same question about
the binding of `foo`. Scan the files once for the requested wrapped
originals. Walk the command line again to emit roots in order and
keep duplicates. Reuse a membership set for large lists of forced
names during the late scan.

Checking every wrapped symbol up front increased the instruction
count by 36% on a shared library with a single repeated request.
Restrict the scan to the intersection. With that restriction the
instruction count was within 0.1% of the original on this input.

On Linux x86-64 an archive with 128,475 LLVM symbol spellings
and ten wrapped names took 54.6 ms with one worker, down from
61.0 ms. With 1,024 selected archive members and 16,384 wrapped
names the median fell from 38.1 to 19.5 ms. A case with 4,096
real aliases went from 275.3 to 61.0 ms. A versioned archive with
256 wrappers went from 119.5 to 92.4 ms. Each used 120 paired
links across ten copies per build. Application links with ten
allocation wrappers gave no clear change.

In a second run with 4,096 forced names outside the wrap list,
using just the filters and slot reuse cost about 3%. The six-worker
median went from 66.4 to 12.2 ms with the full change.

## Check shared-library imports against nearby providers (2026-12-30)

Some links spent more time indexing the exports of every shared
library than it would take to find a definition for each import.
Try the direct dependencies for up to one import per three export
keys. Sample every 251st strong import across the libraries to
estimate the cost. A search that finds most names in the first
few libraries can look as far as the 64th. In each chunk, move
a successful provider halfway to the front for the next search.

The sample only decides whether to try. Check every strong import
and keep the limit on searches across all libraries. A missing
name, a stale hash table or an exhausted budget can still require
the usual index, with first definitions in the original order.

In the new range above one import per four keys, require a direct
answer to every sampled import, including versioned ones. Accepting
misses here made some links pay both for a long search and for an
index. Tests with versioned imports showed 16% more instructions
when a required version was available only indirectly.

Compared with the larger initial index reservation, the GNU-style
link of OpenCV's video capture example used 4.6% fewer instructions
with one worker on Linux x86-64. Surf used 2.5% fewer with one
worker and 5.1% fewer with two.

## Reserve more space for distinct shared definitions in small pools (2026-12-30)

When enough lookups justify building a first-definition index, each
run builds its own table. A single worker was growing and rehashing
that table several times during a link with many shared libraries.
With one run, reserve up to 65,536 keys. With two, reserve up to 32,768
each. Larger pools keep the existing cap of 16,384 per run.

A library's export count can overstate how many new names it adds.
Space up to 32 sample points across all exports in the run. Take two
keys from each library that reaches a point and has at least two keys.
Keep the smaller cap if more than a quarter of the sampled keys repeat.
The estimate affects allocation only. Insertion still visits every key
in library order.

Sampling the first 32 libraries cost about 5% on a group with repeated
exports at the end. Skipping small libraries missed cases with hundreds
of them. Allowing up to half of the sample to repeat caused 6% more
minor page faults in a two-worker link. The stricter threshold
removed the slowdown in both library orders.

On Linux x86-64, whole-link user instructions fell by 3.8% with
one worker and 2.7% with two for Surf. A link with 240 libraries
of 250 distinct names each and 96 clients with 128 imports each
took 6.8% fewer instructions with one worker. Median elapsed time
fell from 19.4 to 17.7 ms in 200 pairs across ten executable copies.

## Size the wide fragment index from the last start (2026-12-30)

The wide index of merged strings recorded each 64-byte bucket as
the fragments arrived. A guess of one bucket per string often left
unused space. Long strings made the buffer grow repeatedly.

Fill the fragment starts first. The last start gives the exact
number of buckets to keep, even for a very long final string.
Allocate one extra slot for a start that rounds up past that range.
In a second pass write each fragment number at the next boundary,
including the start itself if aligned. Several starts can write
the same slot. The last one wins. Fill any gaps with the previous
fragment number. Keep building the compact index in one pass.

On Linux x86-64, a GCC debug build of FeatherPad took 2.1% fewer
user instructions to link. The Clang build took 1.3% fewer. A
debug build of cargo-nextest took 0.8% fewer. These are counts
for the whole GNU-style link with one worker.

## Skip target probes on raw library inputs (2026-12-30)

A binary payload can itself be an ELF object, archive, or linker
script. Its header says nothing about the target of this link.
For a raw search use the same directories, including target defaults,
and a separate set of hits. The first file wins regardless of its
contents. Avoid reading and parsing it to determine compatibility.

Directly named payloads also stay out of target inference. Honor
GNU input removal and remapping there. When a positional script
changes which files are raw, reconsider searches against the revised
input modes. Keep the spelling used for generated symbols separate
from the path used for reading a reproduction archive.

When a binary input comes from a command-line library search, a
reproduction must retain the selected path. Repeating the search
under the archive directory changes the names of the generated
symbols. Record these selections only for ELF reproductions. GNU
remaps the library request and LLD remaps the selected file. Keep
option operands intact, quote literal pattern characters and ensure
the archived copy wins over the original remaps on replay.

With 1,024 binary inputs found by name on Linux x86-64, whole-link
user instructions fell by 58% for text and 60% for opaque data. The
large case spends much of its time in the kernel. Twelve ordinary
application links stayed within 0.2% on this measure.

## Refresh the x86-64 Linux code layout (2026-12-30)

The shared order still matched 2,767 names in the release link of
`bald` and 2,701 in `bald-elf` at c84d58a134. Several thousand other
functions used during a link were spread through the executable. Even
a link of one small object faulted in hundreds of pages of code.

Use `scripts/symbol-order.py` on both release binaries. Keep the first
spelling of each key in the order sampled from `bald` (five runs),
then append the keys found only by `bald-elf` (three runs). Compare
keys as `scripts/link-ordered.sh` does, ignoring crate hashes, Rust
back-references and ThinLTO suffixes. This adds 70 keys to the 4,493
from the first build. Both executables still use one order file.

In a local comparison using the same final-link inputs on each side,
the one-object link went from 2.09 to 1.58 ms for `bald` and from
1.92 to 1.41 ms for `bald-elf`. Minor faults per process went from
427 to 295 and 392 to 262 respectively. These were fresh one-worker
links without the fork, incremental layout or shared cache. Appending
missing keys to the previous order also helped, but retained many
names that neither build sampled.

## Remember where each new group name first appeared (2026-12-30)

While following references through a GNU archive group, each shard
gets its names in file and symbol order. Give it a separate flag for
each occurrence, next to the original batch. The shard marks the
first occurrence of each new name. Reading those flags in order
preserves the original lookup hashes, even when several occurrences
have the same name. This saves sorting and copying the new rows.
Small batches and single-worker links can follow each new name
directly as they read the references.

In a Linux x86-64 run with six workers, linking 128 archive members
with 2,048 distinct references each took 88.8 ms at the median,
down from 94.4 ms. With section collection it took 88.4 ms, down
from 94.5 ms. Repeating the same 2,048 names per member saved little
sorting and took up to 0.7% more user instructions at that size.

## GDB name grouping in large batches (2026-12-30)

When grouping names for `--gdb-index`, Bald split the batches into
256 tables using the top byte of the hash. On 64-bit hosts this left
every name in a table with the same seven-bit hashbrown tag. Select
the table from the middle of the hash instead. Keep the low bits for
the bucket, the top seven for the tag and the full spelling for the
final comparison. The table number stays private to this operation.

With GCC debug objects containing 2,048 distinct types per unit, a
fresh GNU link of 128 units used 10.1% fewer user instructions on
Linux x86-64. Over 102 pairs with one worker, elapsed time fell 4.3%.
Reversing the units gave a 4.5% saving. There was no clear elapsed
change with six workers or when the units shared the same names.
Debug builds of cargo-machete and resvg with the option used 1.1%
fewer instructions in GNU mode.

## Keep the lookup tag intact for archive groups (2026-12-30)

The GNU group tracker split names across 64 tables using six bits
that hashbrown also uses in its seven-bit control byte on 64-bit
hosts. Within one table only one tag bit could vary. Pick the table
from the middle of the hash so the low bits still choose a bucket
and all seven high bits can reject unrelated names. The numbers in
these tables are private to the tracker. Input order and full name
comparisons still decide which names are new.

On Linux x86-64, user instructions for a fresh one-worker GNU link
fell by 1.8% for a release build of cargo-nextest and 1.2% for debug
builds of cargo-machete and resvg. For a group with 65,536 references,
the reduction was 6.2% with the defining archive first and 7.3% with
it last. Linking the same objects without the group changed by less
than 0.2%.

## Filter unused exports when copying DT_NEEDED entries (2026-12-30)

Before following a parent's dependencies under
`--copy-dt-needed-entries`, GNU linking checks which parents
survived `--as-needed`. Building a second table of every exported
name can cost more than selecting the archive members.

The input list for this check is fixed. For large, sparsely queried
libraries, give the existing group scan the original roots and its
own name filter. Its estimate counts symbols in objects and dormant
members too. Counting just library references made links with large
unused archives slower. The filter includes all potential queries
and keeps the full table when it cannot bound them. Drop this scan
before adding dependencies that can bring new references.

On Linux x86-64, a generated parent with 131,072 unused exports
took 36% fewer user instructions whether kept or dropped. Median time
with the parent kept fell from 16.4 to 9.6 ms on one worker. With it
dropped, six workers took 7.1 ms, down from 15.0 ms. Across nine
applications with copying enabled, instruction savings reached 4.6%
for Tesseract. Twelve links without copying stayed within 0.2%.
These local measurements used fresh release links with no fork or
link cache, 44 timing rounds and three or four instruction samples.

## Borrow the directory lists for indirect libraries (2026-12-30)

Searching for a DT_NEEDED entry may visit the same directories twice.
Keep the lists separate from the mutable probes so each pass can borrow
them. Reuse a path buffer and leave known results in place. Only a
deferred library needs to come out of the table on the second pass.

The queue visits all of a parent's entries together. Join its runpath
once. When --as-needed can discard a parent, share results only across
parents with both the same origin directory and the same runpath.

In fresh GNU links on Linux x86-64, whole-link user instructions fell by
4.0% for FFmpeg, 4.2% for ffprobe, 3.7% for an OpenCV video capture
program and 3.5% for Surf. Git and the LLD controls changed by less
than 0.1%.

## Reserve a prefix while section GC is still counting (2026-12-30)

On Linux a zero preparation limit already keeps the workers from
faulting pages before a live size estimate arrives. Reserving every
block of the file can still take longer than the rest of the link.
For a fresh, disk-backed reservation of 32 to 256 MiB held this way,
start with 16 MiB. A larger final image gets its full reservation
when the linker grows the file. Keep the existing rules for sparse
files, reused outputs and files prepared without a hold.

For a 128 MiB input with all its large sections discarded, a fresh
full link on ext4 took a median 3.8 ms instead of 16.4 ms with one
worker and 3.9 ms instead of 18.2 ms with six. With 32 MiB retained,
the one-worker medians were 27.3 and 35.0 ms. Results with all
128 MiB retained were inconclusive. The 16 MiB prefix gave up
little on small images and left more room for moderate ones than
the 4 and 8 MiB alternatives.

## Reuse the GNU library reference check (2026-12-30)

Checking a retained library for a TLS mismatch already visits every
binding that can trigger the hidden symbol diagnostic. Remember whether
any strong, unversioned reference bound to a hidden or internal symbol.
Unless a version script or library exclusion needs its own check, this
can save a second search for every reference. Keep reporting missing
command-line libraries before any visibility error. For at least 1,024
references against at most 1,024 globals, batch the first lookups too.

On Linux x86-64, whole-link user instructions fell by 5.6% for the
OpenCV video capture probe, 4.4% for Surf, 3.6% for FFmpeg and 3.8%
for ffprobe. Over 12 builds with six workers the OpenCV link took 2.4%
less time. Only that timing cleared the 1% margin after correction
across the 36 comparisons. Neither the single-worker nor six-worker
runs found a slowdown that cleared the same test.

## Index repeated dependency lookups on long GNU command lines (2026-12-30)

When many shared libraries also name each other, even checking the
name first leaves one walk of the command line per dependency.
After 16 distinct searches with at least 32 libraries, look up the
raw SONAME or input name in a table. Count indirect searches too.
A retained library under either spelling wins. Otherwise try the
first matching input that was set aside. For copying, remember
the first occurrence of each input by address. Equal spellings
alone cannot tell us which occurrence the caller retained.

On Linux x86-64, a parent with 1,024 small dependencies on the
command line used 22% fewer instructions in the whole one-thread
link, 37% fewer with `--copy-dt-needed-entries` and 58% fewer
with copying and `--as-needed`. A parent that only indirectly reached the
same dependency list also saved 58% with both options. Nine
application links stayed within 0.4% in both copying modes.

## Release an oversized output without leaving its name behind (2026-12-30)

When section GC leaves a tiny image, the linker can start again with
an empty working file and release the old mapping in parallel. Leaving
the unlink to that thread made disk usage depend on whether it got to
run before exit. Create the new file exclusively and rename it over
the prepared file. Track the new inode for rollback. The thread can
still release the old file and mapping off the critical path.

On Linux x86-64 at `24f2797ab6`, a fresh full link with a 128 MiB
discarded section left a 64 MiB file after 22 of 48 runs in GNU and
LLD modes with one and six workers (`--no-fork --gc-sections`). The
same runs after the change left none. Across 192 links per build,
including smaller estimates, all paired images matched and ran.

## Sweep a shared link cache once (2026-12-30)

Two concurrent links on a Linux build host were still walking the same
user cache after 159 seconds. Both had the same hourly stamp open.
Checking its age before opening it left time for both to decide to sweep.

Keep the single metadata lookup on a recent stamp. Claim a stale one
without waiting and check its age again while holding the lock. During
the size walk, notice any retained output copy. A missing executable
cannot affect eviction until the whole entry is old enough to expire or
a retained copy is old enough to drop. Skip reading the output path
until then. Skip the age sort when all the entries fit.

On ext4, delaying the stamp open on six links made all six walk a
384-entry cache. With the lock, one walked it. For entries two hours
old with missing outputs and no retained copies at the top level, the
walk made 397 opens inside entries, down from 1,165. The other five
links made none. This is background work on links that fork.

## Keep GNU input remaps out of indirect dependency searches (2026-12-30)

GNU ld applies `--remap-inputs` to an input statement. When the
selected shared library names another library in DT_NEEDED, ld
tries the paths on disk. A matching rule for an early candidate
must neither redirect the search past a wrong provider nor turn a
missing candidate into a hit. This holds with and without
`--copy-dt-needed-entries`. An explicit remap of the parent still
applies.

Use the resolved path loader for that search. Without a chroot or
preopened inputs it can use the same bounded host directory listings
as a link with no remaps. On Linux x86-64 an unrelated remap rule
then cost 636 fewer failed opens on FFmpeg and ffprobe, 470 fewer
on Surf and 802 fewer on OpenCV's video capture example. With a
remap selecting an actual object, six-thread GNU links of ffprobe
and that OpenCV example took 4.6% and 3.8% less time. Both improved
on all twelve pairs of release executables. These runs used prebuilt
objects, fresh outputs, no fork and no incremental or cached state.

## Check a needed name before its library's retention (2026-12-29)

For each distinct dependency, check the candidate library's soname
and command-line name first. With `--copy-dt-needed-entries`, finding
whether the candidate was kept takes another walk over the inputs.
Doing that for every unrelated library made a parent followed by
its N dependencies take cubic work in this part of the link. Two
name comparisons suffice to skip the walk for an unrelated library.

On Linux x86-64, a parent with 128, 256, 512 and 1,024 small shared
libraries on the command line took 22%, 49%, 72% and 85% fewer
user instructions respectively with that option on the parent.
These are whole one-thread links with caching, forking and incremental
linking off. Nine application links with the option changed by less
than 0.3% each. The benefit is for large dependency lists.

## Include copied libraries in the archive name filter (2026-12-30)

With `--copy-dt-needed-entries`, the GNU scan can append shared
libraries whose ranks are still zero. To know whether a strong import
should leave an earlier archive closed, the linker was walking the
dependency graph even when no member mentioned the import.

In the native scan, take the latest possible rank for an unranked
library and the earliest for an unranked member. A negative answer
is usable only if the filter covers every possible earlier provider.
The scan compares ranks strictly. If metadata is partial, versioned
names need aliases, or the work budget runs out, keep the same cutoff
at the uncovered member. The plugin path still walks dependencies.

On Linux x86-64, GNU driver links with copying enabled used 31% fewer
user instructions for OpenCV video capture, 16% fewer for gdalinfo,
12% fewer for Surf, and 9–10% fewer for FFmpeg and ffprobe. The
same nine application links without the option were all within 0.1%.
These counts use four repetitions per release build with one worker,
no fork, no cache and no incremental layout.

## Resolve runs of x86-64 debug string offsets together (2026-12-30)

Clang often fills a whole `.debug_str_offsets` section with references
to one local symbol. GCC can put several other relocations in front
of similar runs in `.debug_info`, with variable gaps between fields.

For a share with at least 128 full relocations and the existing direct
debug writes enabled, handle ordinary absolute fields as before. On a
run of 32-bit references to one local merge symbol, hold the prepared
fragment lookup, symbol value and output base across the run. Resolve
each addend separately and write only the indicated bytes. Resume the
ordinary loop at the first unhandled relocation, including an invalid
offset, a failed lookup or an overflow.

Keep the memo of recently mapped offsets. Without it, repeatedly
looking up one of many short strings in the same bucket could more
than double the instruction count. With it, twenty tests of 131,072
references to merged strings or fixed-size constants saved 18–55%.

In Linux x86-64 release builds, four one-thread driver links per
case used 5.5% fewer user instructions for Catch2 and 6.6–6.7% fewer
for GCC Ninja and libqpdf in GNU mode. LLD mode saved 8.4% for Catch2
and 10.4% for GCC Ninja. These inputs included debug info. The change
was below 0.1% for FFmpeg. Forking, caching and incremental linking
were off.

## Reject shared-library misses at the GNU Bloom filter (2026-12-29)

When a link asks many libraries about one name, most can rule it
out with the Bloom filter in `.gnu.hash`. Return at that point,
before constructing the iterator over a bucket. Use a mask for a
power-of-two word count. Other accepted sizes keep the remainder
calculation. A possible hit still needs the name and version checks.

On Linux x86-64 at `6ba0ec8d68`, this reduced user instructions
in GNU mode by 7.4% on the OpenCV video capture example, 4.3%
on FFmpeg and ffprobe and 4.2% on gdalinfo. These are five runs
per executable with prebuilt inputs, release builds without debug
info, one worker, no fork, no cache and no incremental linking.
On LLD-mode FFmpeg and Surf the difference was under 1%.

## Check both ends of export names before hashing (2026-12-29)

A small program can link against libraries with tens of thousands
of symbols. Length alone lets many of them through. For each length
modulo 256, mark a bit chosen by the first and last bytes of a
program name. Overlapping bits can only send more names to the
ordinary lookup. The index may contain aliases. Use this filter
only if every entry agrees with its global's name under the index's
identity check. Keep the existing lookup for indexes with archive
keys, more than 1,024 entries or over 64 KiB of names to check.

With prebuilt FFmpeg and ffprobe inputs, the GNU driver commands
retired 7.6% and 7.3% fewer user-mode instructions respectively.
In LLD mode, the same links used 3.3% and 4.0% fewer. These local
Linux counts used five repetitions per executable, one worker,
no fork, no cache or incremental linking and release builds without
debug info at `638a1bf455`. The two builds also produced identical
executables and dependency files on 48 tests of exports with one
and six workers, including aliases, versions and large indexes.

## Reuse successful library searches within a link (2026-12-29)

Some compiler drivers pass the same `-l` option many times. Each
occurrence can still pull new members from an archive. Share the
path for that spelling and static mode, then expand the input at
its original position. A new search path starts with no answers.
Repeat verbose searches, failed searches and searches that skipped
an incompatible library so every diagnostic survives.

On Linux x86-64 at `a0d6699b0c`, linking FFmpeg or ffprobe required
29 fewer `openat` calls and 395 fewer `statx` calls in GNU mode.
In LLD mode the savings were 29 and 394 calls respectively.
The LLD driver commands retired 7.0% and 8.3% fewer user-mode
instructions respectively across five runs. These are local counts
with prebuilt inputs, one worker, no fork, no cache or incremental
linking and release binaries built without debug info. The separate
estimate of archive sizes was unchanged in these measurements.

## Rule out missing indirect libraries in one directory scan (2026-12-29)

The GNU driver can visit the same search directories for hundreds
of dependencies of shared libraries. After eight probes of an
existing directory, try reading it once if its size is at most
8 KiB. Stop at 256 names. Abandon the listing on errors or non-ASCII
entries. Probe listed names, including symlinks and ASCII case
variants. Keep recording each miss so that an earlier provider can
invalidate a cached link. Only use listings for ordinary host paths,
without a chroot, preopened inputs or remapping.

FFmpeg made 636 fewer failed opens and OpenCV's video capture example
made 802 fewer. GNU link time fell by 3.7% and 3.2% respectively,
with gains on every pair of executable copies. These two comparisons
cleared the 1% margin after adjustment across 14 comparisons. No
slowdown cleared it. All 2,496 output pairs matched. The two examples
each used 240 balanced pairs across 12 copies of each release build
at `987b12600c` with debug info off. These local Linux timings on a
busy host include the compiler driver on CPUs 0–5, a fresh output and
an empty cache per link.

## Count repeated archives without repeating the search (2026-12-29)

Some compiler commands repeat the same libraries many times. The
estimate for populating output pages used to search the same fixed
directories for each occurrence. Remember the archive size, including
zero, for each spelling and static mode during that estimate. Still
count each occurrence. Build each candidate filename once and skip
exact names without an archive suffix. The linker resolves inputs
separately, in their original order.

On Linux x86-64 at `86a22e2ffc`, FFmpeg and ffprobe each needed 417
fewer `statx` calls in both modes. The LLD driver took 3.2% and 3.7%
less time respectively. The GNU driver took 1.5% less on each.
Each of those comparisons used 240 balanced pairs across 12 copies
of each executable. Across 28 other comparisons the geometric mean
fell by 0.65%. These local timings include the compiler driver on CPUs
0–5 of a busy host with a fresh output and empty cache per link.
Both release builds omitted debug info. The outputs matched across
all 4,224 timing pairs.

## Checking missing libraries in crowded directories (2026-12-29)

An unchanged FFmpeg link spent time listing an entire system library
directory to rule out a short list of paths. For runs of at least 64
misses, try the paths individually if the directory reports more
than 128 bytes per miss. The size only estimates the cost of listing.
Each path still needs a negative result. Small directories and long
lists keep the shared directory scan. To group consecutive paths,
check the directory prefix once per path and inspect only the last
component for separators, NUL, dot and dot-dot.

On Linux x86-64 at `21914b507e`, warm GNU links of FFmpeg and ffprobe
took 10.7% and 12.2% less time with six threads and 11.9% and 12.6%
less with one. Both improved on all ten pairs of executable copies.
Across Surf, gdalinfo, Git, Ninja, Tesseract and qpdf at both thread
counts, the geometric mean fell by 0.80%. Each comparison used 32
order-balanced pairs per copy, including the compiler driver on CPUs
0–5 with `--no-fork --stats`. Both release builds omitted debug info.
All 5,120 pairs reused the output and matched its digest.

## A second string hash beside a small archive (2026-12-29)

[Ren 1.2.0](https://ren.j5.nz/releases/v1.2.0/ren-v1.2.0-src.tar.gz)
widens its compact link events when their IDs require it. Our
earlier density estimate decides when it pays to fill a second
hash field during a merge scan. A single prepared archive member
could keep that estimate from running for all the loose objects.

Sample the loose strings even on the pipelined path. If the
estimate calls for a second hash, cap the bytes we might have
to rescan at 1/32 of the total. Count every extracted section
against that budget. Require exact decoded sizes and an uncached
link for this extra work. Existing decisions to collect a second
hash stand, and prepared scans that have it can still be reused.

Across five GCC builds of Ninja on Linux x86-64, GNU link time
fell by 2.5–3.6% and LLD link time by 2.7–5.1%. These include
static, static PIE and static libstdc++ links. A Clang build of
Ninja, static Git and static SQLite changed by less than 0.5%
in each mode. Measurements are geometric means of paired elapsed
time ratios over 200 pairs per case on CPUs 0–5, including the
compiler driver on prebuilt inputs with fresh outputs, empty
caches and ten copies of each release build.

## Map references directly when large libraries supply export names

When a link uses a large library with contiguous definition keys,
Bald can map those keys into the library's slice of the result.
A long reference list used to send every library back through a
temporary vector of names. Split the references at dependency
records instead. Each nonempty run fills the next part of that
library's slice in parallel, in the original order.

In LLD mode, Surf linked 3.1% faster with WebKit on x86-64.
The other eight applications were within 0.6% either way.
Each comparison used 192 pairs across eight executable copies on
CPUs 0–5 with fresh outputs and no linker cache. Generated links
with 4,096 plain, weak or versioned references were 3.1–5.6%
faster with six workers. Larger lists varied, including a
65,535-reference link that was flat with six workers and 9.4%
faster with one.

## Replacing an obsolete directory miss (2026-12-29)

[Faber's executable cache](https://github.com/faberlang/faber/blob/e7f4a018f760d5183d167968b3085743bc7f1ba1/crates/faber/src/commands/ir_cache_clif.rs#L1-L24)
prompted a check of which inputs decide whether a previous output
can be reused. For a linker, they include the paths that did not
produce a library. A new search directory can appear empty. After a
full link, the directory exists and the relevant miss is now a file
inside it. Updating only the output stamp left the old directory
miss in place, forcing a full link every time.

Compare the sorted, deduplicated probes on a full link before taking
the stamp-only path. Exclude the library interface records that the
writer adds later. Rebuild the cache if the probes differ or cannot
be read. The first link after a directory appears still checks it.
A library that arrives there later must be considered.

On Linux x86-64, add an initially absent directory to the GNU
`-rpath-link` search, link, then create the empty directory and
link again. Subsequent invocations for Surf, gdalinfo, FFmpeg and
ffprobe reused the output in all 360 trials. Before this change
they repeated the full link in all 360. Elapsed time fell by 81.45–85.15%.
With unchanged search paths across eight programs, the geometric
mean moved by +0.03% for hits and +0.26% after deleting just the
output. Building a new cache took +0.27% and linking with caching
off took +0.46%. Those controls use `--no-incremental` for direct
output comparisons and 60 pairs per case.
These measurements include the compiler driver on CPUs 0–5 with
six linker threads and `--no-fork`.

## Reading three line registers for one warning (2026-12-29)

[Kova's binder](https://github.com/kovalang-org/kova/blob/e2e674336a2ddcc6bbbc0cb370ffc3201bc1e71d/src/link/bind.kova#L323-L384)
follows outstanding names. [Ren 1.2.0](https://ren.j5.nz/releases/v1.2.0/ren-v1.2.0-src.tar.gz)
keeps a compact event stream in `compiler/link_ops.ren`. In Bald, a
single GNU warning can still require walking a long stream of DWARF
line instructions even after we stopped building a full table for it.

For a common DWARF 4 or 5 encoding, read the stream with gimli's
checked reader and track just address, file and line. Look up the
file after finding the last winning row in each unit. A later
sequence can start earlier, so stopping at the first higher address
would be wrong. Start over with gimli's line engine on an unsupported
operation or encoding, a read failure or arithmetic outside the range
of the registers. This also covers changes to the file table.

On Linux x86-64, GNU link time for the SQLite shell fell by 9.5%
with `-static` and 8.9% with `-static-pie`. The two glibc warnings
each need one location in a large object. Static Git and Ninja
changed by less than 1% in either direction. These are geometric
means of paired time ratios over 160 pairs per case on CPUs 0–5
with ten copies per release build, fresh outputs, empty caches and
the compiler driver on prebuilt inputs.

## Reuse archive scans when grouping identical sections

The archive reader already finds the fragments in a mergeable
section. When identical sections share a scan, look up the first
representative's prepared scan before reading its bytes again.
Keep the same representative and use the ordinary scan if it has
no prepared result. With 32 or more scans in a member, search by
section index in the header order used by the reader. A linear
search for every section could make the lookup cost quadratic.

For three static SQLite builds on x86-64, paired elapsed times
fell 1.4–1.8% in LLD mode and 0.6–1.0% in GNU mode. Each comparison
used 160 pairs across ten executable copies, CPUs 0–5, fresh
outputs and no linker cache. The benefit was smaller or absent
with section GC. A generated 8,192-section member linked 10.4%
faster with one worker in LLD mode. Reusing scans with a linear
search throughout had made that same link 2.4 times as slow.

## Inputs that grew quadratically or never settled (2026-12-29)

Generated links at N and 4N, beside LLD 18, looked for work that grows
faster than its input in ELF, PE, Mach-O and Wasm links. These did:

| Input | Before | After |
| --- | ---: | ---: |
| 8,000 version-script globs, 80,000 symbols | over 10 s | 0.05 s |
| the same with C++ globs | over 10 s | 0.10 s |
| the same as `--export-dynamic-symbol` | 8.9 s | 0.05 s |
| a chain of 20,000 `/MERGE` rules | over 10 s | 0.08 s |
| a chain of 20,000 `PROVIDE`s, each reading the next | over 6 s | 0.23 s |
| `EXCLUDE_FILE` with 80,000 names | 4.8 s | 0.15 s |
| a script of 4,000 assignments whose layout alternates | over 6 s | 0.08 s, to the error |
| 12,000 `--undefined-glob`s | over 6 s | 0.08 s |
| 80,000 `$ld$previous$` symbols, each of its own library | over 6 s | 0.49 s |
| 16,000 re-exported documents in one `.tbd` | 0.95 s | 0.37 s |
| 80,000 `/MERGE` rules into one section | 1.7 s | 0.06 s |
| `NOCROSSREFS` of 8,000 sections | 0.76 s | 0.08 s |
| GNU ld mode: 80,000 undefined references after as many labels at one address | over 6 s | 0.15 s, to the errors |
| GNU ld mode: a discarded COMDAT group of 32,000 members | 4.5 s | 0.03 s |
| GNU ld mode: 80,000 COMMON symbols that a library defines | 2.6 s | 0.29 s |
| `-why_live` with a chain of 10,000 `live_support` atoms | 1.9 s | 0.03 s |
| 1,600 script rules that each discard from one of 1,600 files (`*name.o`) | 0.68 s | 0.05 s |
| the same rules placing sections, or with `KEEP` | 0.4–0.6 s | 0.04–0.07 s |
| 1,600 rules that each take one file's `COMMON` | 0.5 s | 0.05 s |

"Over" is where the run was stopped. These are single runs on a shared
4-CPU machine, with a release build before and a `ci-test` build after,
so they show the growth and no more.

`-flavor gnu` is LLD's ELF mode. GNU ld's own paths need `ld.bfd`, so time
both: three of the rows showed only there.

Scripts for firmware name a file in most rules. `FileIndex` in
`bald-script-file-match` files each such rule under four literal bytes
that its file pattern needs, so a file is asked only about the rules that
could name it. A pattern without four such bytes is still tried on every
file, as are `EXCLUDE_FILE` lists.

These are known and were left, as no real link is known to reach them:

- `--section-start` for about 15,000 sections takes 2.5 s: `address_first`
  in `bald-layout-builtin-order`, `bald-layout-segments`,
  `bald-layout-builtin-segments` and `bald-layout-user-placement` search the
  list for each section. Caching the keys in `address_first` alone took off 1 s
  in LLD's mode and nothing in GNU ld's.
- 20,000 `MEMORY` regions take about 4 s to parse and place.
- Script section globs that start with `*` are tried on every section
  (`always` in `bald-script-spec-index`). LLD does so too.
- Assignments that read later ones are only sorted within a run of plain
  assignments. A chain of 2,000 with `.` moved between them, or inside a
  section body, takes about 3 s, and one through `ADDR` over 6 s.
- A cycle of assignments that grows for ever is still followed for as many
  rounds as the script allows. Only layouts that come back are found.
- 12,000 `PHDRS` take 1.5 s, as in LLD.
- A link that keeps the digest of its output reads all of it, holes too. A
  2 GB image with one small section at each end takes 0.5 s once its output
  is deleted and its cache is not, and 0.01 s otherwise. With
  `-z max-page-size=0x10000000000` the file is 1 TB long and that link does
  not finish in a minute.

## Look up versioned library records on demand

A library can list a versioned name that no definition in the
executable can override. Look for an exact match or a default
version in the executable before fetching the library records.
For a possible match, keep both library lookups that distinguish
the default from an independent version. A single worker no
longer fills a confirmation cache that this path does not use.

With prebuilt x86-64 objects and both libedit and libbsd linked
from archives, the GNU link took 2.5% less time for SQLite, 3.1%
less for Dash and 3.0% less for GNU bc. All twelve copies improved
for each program, with 504 pairs for SQLite and 360 for each of
the others on CPUs 0–5. The comparison includes sparse type checks
in both builds and uses fresh outputs with linker caches disabled.
The shared-library variants were within 1% in either direction.

## Skip shared-library records that cannot cause a type conflict

In a GNU executable link, Bald checks symbol types against the
program's definitions and against definitions in other shared
libraries. For a library without thread-local definitions, use
the program's cached matches to find the records worth checking.
For a library with thread-local definitions, also check those
symbols even when the program never mentions them. Edited maps
still take the full walk.

Across 12 GNU links of prebuilt x86-64 inputs, the geometric
mean of paired elapsed times fell 2.18%. Each program had 280
pairs on CPUs 0–5, using ten copies per release build with fresh
outputs and linker caches disabled. FFmpeg fell 3.9%, ffprobe
4.7%, FeatherPad 4.0% and Tesseract 2.4%. All ten copies improved
for each of those programs. Git, Ninja and qpdf changed little.

## Reserve room for the first shared definition of a name

Large links can index each group of libraries by name so that
lookups need only ask each group. Start each map with room for
the sum of the key counts in its group, capped at 16,384 keys.
The cap limits wasted space when the same names occur in many
libraries. The map can still grow as needed.

Of nine x86-64 GNU links with prebuilt inputs, Surf was the one
clear win. Its elapsed time fell 2.7% across 192 paired runs with
eight copies of each release build on CPUs 0–5, fresh outputs
and empty linker caches. A higher cap of 32,768 saved 3.7% on
Surf but slowed a six-worker test with 128 libraries repeating
the same 2,048 names by 3.7%. With the lower cap that test ran
2.6% faster and the case with distinct names ran 4.0% faster.

## Limit discarded-definition checks to possible referrers

In a GNU static link, a single local symbol in a discarded section
can trigger a search of every live allocated relocation. One Git link
had 129,549 of 130,085 such relocations in objects without exclusions.
This is another use of the idea behind Kova's demand-driven binding.

With no script discards, use the reader's exclusion flags to omit
empty masks. Check for discarded globals after restoring referenced
definitions. If only locals can trigger a diagnostic, an input with
no exclusions cannot refer to one. Still visit files with lazy CREL
tables so that a decoding error remains observable.

Across nine x86-64 GNU links of prebuilt Git, SQLite and Ninja inputs,
elapsed time fell 1.16% by geometric mean, or 1.05% through output
cleanup. The smaller change that only skipped the relocation walk
saved 0.67%. The full change saved 1.5% for static Git, 1.7% for
static SQLite and about 2% for two static Ninja builds at `-Og`.
Ordinary static Ninja and the libstdc++ control were inconclusive.
Each case used 200 paired compiler-driver runs on CPUs 0–5, ten
copies of each release build, fresh outputs and empty linker caches.

## Keeping a single row for a GNU warning (2026-12-29)

[Kova's binder](https://github.com/kovalang-org/kova/blob/e2e674336a2ddcc6bbbc0cb370ffc3201bc1e71d/src/link/bind.kova#L323-L384)
uses the names an input needs to decide what to read. A similar
opportunity came up while profiling diagnostics in ordinary links.
By the time Bald needs a source location for a GNU warning, it
already knows the reference sites. If a file needs just one site,
the full sorted DWARF line table will only be queried at one address.

Keep the last row with the greatest address at or below that address.
A later sequence may start earlier. An end row can win a tie and
means there is no line at that address. Keep the existing fallback
to a variable declaration, and build the full table for multiple
sites or for a lookup outside the original set.

The static SQLite shell reports two glibc warnings, one each in
`sqlite3.o` and `shell.o`. On Linux x86-64, CPUs 0–5, GNU
link time fell by 15.0% with `-static` and 11.6% with `-static-pie`.
Static Git and Ninja showed no clear change. These are geometric means
of paired elapsed time ratios over 200 pairs per case, including
the compiler driver on prebuilt inputs. Each comparison used ten
copies of each release build with fresh outputs and empty caches.

## Computing both hashes in a dense string scan (2026-12-29)

[Ren 1.2.0](https://ren.j5.nz/releases/v1.2.0/ren-v1.2.0-src.tar.gz)
records compact events in `compiler/link_ops.ren` and widens them
only if the IDs require it. In Bald, the extra field already fits in
the scan record. The question is when to compute it. Hashing strings
a second time in shard order can fetch the same cache lines repeatedly.

On x86-64, for a small-shard merge between 1 MiB inclusive and 6 MiB
exclusive, estimate the string count from 43 windows of 1 KiB each.
In a test with short and long strings, 16 windows repeatedly sampled
the same part of each block. The prime count avoided that pattern.
Neither choice guarantees a representative sample.

Count terminators in byte strings only. At an estimate of 65,536 or
more, compute the second hash while scanning. This can save a pass
over the string data. Keep choosing the comparison from the actual
fragment count and size, including when a cached scan comes from a
denser link. In particular, keep exact comparison for long, mostly
unique inputs in the small shards.

On Linux x86-64, CPUs 0–5, each comparison used 160 pairs across
10 copies of each release build with fresh outputs and empty caches.
Elapsed times include the compiler driver on prebuilt objects. For
GCC Ninja with `-O0 -g` and `-Og -g`, the geometric means of paired
time ratios fell by 3.3% and 3.8% in GNU mode and 2.57% and 2.15% in
LLD mode. For yaml-cpp with `-Og -g` and `-O2 -g` the reductions were
2.6% and 3.4% in GNU mode and 3.0% and 1.4% in LLD mode.
Across 23 builds the reduction was 0.84% in GNU mode and 0.83% in
LLD mode. Clang Ninja and RE2 showed no clear improvement.

Sampling also costs time. In a separate synthetic test with periodic
clusters of short strings, one 5 MiB input took 1.2% longer with
six workers and LLD mode over 96 pairs. With one worker it took
0.6% less time. The estimate affects when to hash, so an unusual
distribution can change the cost without changing the result.

## Checking for duplicate GNU hash keys in one pass (2026-12-29)

[Rat's linker](https://github.com/hexratcc/rat/blob/b4b02f2eac1beb450b819d7d7db77df91bde5c8b/src/linker/linker.cpp#L156-L221)
tracks unresolved names so it can stop loading libraries as soon
as it satisfies the required names. In Bald, a different question
also admits an early answer. Can we rule out duplicate keys without
building a list for each GNU hash bucket?

Read the chain words in order, preserving a bit per six-bit hash
prefix until the end of each run. The existing bucket walk only
compares symbols with the same hash, so each pair it would compare
must first repeat a prefix within a run.
On a repeated bit, check up to 16 previous words for the same hash
and key. If a pair looks possible or the search needs more words,
use the existing bucket walk. Only the bucket starts can tell which
chains the library uses. Keep the existing rules for weak definitions
and symbol versions.

On x86-64 Linux, CPUs 0–5, gdalinfo linked 1.3% faster in LLD mode
over 192 pairs with prebuilt inputs, fresh outputs, empty caches
and 12 copies of each build. Git, curl and libqpdf changed by less
than 0.5%. A second test used the full release build with the import
check enabled in both builds. Over 216 pairs per case, a JSON example
linked 2.3% faster in GNU mode and 2.9% faster in LLD mode. A Qt
example improved by 1.2% and 2.1%, respectively.
Changes are geometric means of paired elapsed-time ratios.

## Checking shared-library imports before building the index (2026-12-29)

[Kova's binder](https://github.com/kovalang-org/kova/blob/e2e674336a2ddcc6bbbc0cb370ffc3201bc1e71d/src/link/bind.kova#L323-L384)
follows requested names. [BAML's MIR linker](https://github.com/BoundaryML/baml/blob/09b3b03da55d30227b454817a710fb39b5e09331/baml_language/crates/baml_mir_linker/src/relocate.rs#L126-L254)
shares existing tables. On an OpenCV video capture link, Bald was
indexing 218,055 keys from 256 libraries to check 36,418 imports.

When the index would have at least four keys per request, try the
named providers first. Allow up to 16 direct dependencies and limit
the number of full searches across all workers. Confirm the spelling
in the corresponding part of the key list. A stale GNU hash can
disagree with that list. Preserve the existing version checks and
the LLD rule for a version need naming an absent library. If any
strong import remains open or the budget runs out, build the index
and check the whole set as before.

On Linux x86-64, CPUs 0–5, 192 pairs per case used prebuilt inputs,
fresh outputs, empty caches and 12 copies of each build. In GNU mode
the geometric mean of paired time ratios fell by 9.7% on the OpenCV
link, 9.2% on FFmpeg and 5.7% on FFprobe. GDAL's gdalinfo and all
four LLD-mode links changed by less than 1%. A separate case with
a missing definition cost 0.9% more over 160 pairs, with the interval
also including no change.

## Confirming late GNU exports in the retained libraries (2026-12-28)

[Kova's binder](https://github.com/kovalang-org/kova/blob/e2e674336a2ddcc6bbbc0cb370ffc3201bc1e71d/src/link/bind.kova#L323-L384)
follows requested names. [BAML's MIR linker](https://github.com/BoundaryML/baml/blob/09b3b03da55d30227b454817a710fb39b5e09331/baml_language/crates/baml_mir_linker/src/relocate.rs#L126-L254)
shares existing tables. On a qpdf link Bald was mapping 36,008
library keys again to decide which of six exports to keep.

Check the additional exports when there are at most 128 and the
probe count is at most 8,192 and at most a quarter of the keys.
Require the same global lookup and alias mapping as the full walk.
A GNU hash hit suggests a symbol index. Check the actual spelling
at that index in the base key list, since another spelling of the
same symbol does not prove a match. Also check the references
of retained libraries. If even one export remains unconfirmed,
or any library lacks an exact key list, run the usual filter.

With prebuilt inputs, fresh outputs and empty caches in GNU mode
on x86-64 Linux, CPUs 0–5, qpdf took 5.5% less time across 216
pairs on 12 copies of each build. Git and libqpdf changed by less
than 0.5%. In 212 paired driver links each, the geometric mean of
paired times fell 6.7% for a Go JSON reader, 4.9% for a D program
sorting words and 3.9% for C++ Unicode normalization.

## LLD extraction with no archive roots (2026-12-28)

[Kova's binder](https://github.com/kovalang-org/kova/blob/e2e674336a2ddcc6bbbc0cb370ffc3201bc1e71d/src/link/bind.kova#L323-L384)
follows outstanding names. [Ren 1.2.0](https://ren.j5.nz/releases/v1.2.0/ren-v1.2.0-src.tar.gz)
starts from required definitions in `platforms/elf/core_select.ren`.
In Bald's LLD mode, building the one-pass archive plan could visit
72,321 shared-library names on a FeatherPad link even though no
archive member could load.

Record the libraries in input order. Collect object references and
include the entry point and forced undefined names before looking
at the libraries' definitions. An empty list of roots leaves only
eager inputs live. Keep the existing checks for library references,
COMMON symbols and non-default visibility, including weak references
that add no root. A library without an exact key list still needs
the walk that builds its map.

On x86-64 Linux, CPUs 0–5, 192 paired runs per case with prebuilt
inputs and the GCC or G++ driver used fresh outputs and empty caches.
Across 12 copies of each build the geometric mean of paired LLD-mode
times fell 4.1% for qpdf and 4.0% for FeatherPad. For Git and
Xarchiver the change was under 0.5%. A second test with 216 pairs
saved 3.8% and 4.5% for qpdf and FeatherPad. Another variant filtered
active searches by name length and archive bucket. It gave similar
results on those two links.

## Filtering GNU library names when an archive comes first (2026-12-28)

An archive can make Bald check a shared library before the first group
pass. Previously this disabled name filtering for both that library and
any additions to the group. Apply the same bound on possible requests
used for fresh groups to the initial libraries and to each new batch.
This extends [Rat’s use of references to select library names](https://github.com/hexratcc/rat/blob/b4b02f2eac1beb450b819d7d7db77df91bde5c8b/src/linker/linker.cpp#L156-L221).

Files can already refer to earlier slots by number. Keep those numbers
and rows, even if a new library comes first on the command line. In a
final selection, account for every archive member, library reference,
root and wrap target before excluding a name. Keep the full search for
an open selection, incomplete metadata, plugins or dense requests. A
reused scan can also have its own requested names or wrapping rules.
Keep the full search for new libraries if those requests are outside
the supplied roots or the scan has its own wrap mappings.

On a Ryzen 9 7950X3D running Linux x86-64, link 34 programs and library
orders through the compiler driver on six logical CPUs. Use prebuilt
objects, GNU mode, automatic worker counts, fresh outputs and an empty
private cache for each invocation. Compare this change alone over 192
order-balanced pairs per case. Times below are median foreground
milliseconds, including driver startup. Changes are paired geometric
means. Every pair produced identical output.

With `libz.a` and the first shared library in a group, the Clang/LLVM
example went from 78.84 to 48.79 ms (−38.0%), Qt from 51.44 to 43.04 ms
(−15.3%), GTK from 21.86 to 20.45 ms (−6.7%) and curl from 15.42 to
15.03 ms (−3.1%). Putting `libz.a`, `libsqlite3.a` and `-lm` before
the original list also helped Clang/LLVM (−37.6%) and Qt (−14.5%).
The changes for the seven original commands and the same commands
prefixed with just `libgcc.a` ranged from −0.8% to +1.1%.

## Read indirect ELF definitions only for weak imports (2026-12-28)

[BAML's MIR linker](https://github.com/BoundaryML/baml/blob/09b3b03da55d30227b454817a710fb39b5e09331/baml_language/crates/baml_mir_linker/src/relocate.rs#L126-L254)
shares an existing table between tasks. [Kova's binder](https://github.com/kovalang-org/kova/blob/e2e674336a2ddcc6bbbc0cb370ffc3201bc1e71d/src/link/bind.kova#L323-L384)
starts with the imports of each object. In Bald, collecting the
indirect providers of a few weak imports used to fill the records
for every definition, including the ones the next step discarded.

For an exact, unedited library, walk the existing names in order,
check the length and spelling, and read the symbol index and record
only for a match. Both a base name and its version can refer to the
same symbol, so the position of a name in that list cannot stand
in for a symbol index. Using the list preserves the answer even if
the library's hash table misses a name. Keep the existing walk for
all other libraries.

Across 216 pairs of prebuilt GCC and G++ application links per
case on x86-64 Linux, CPUs 0–5, each with a fresh output and empty
cache, paired geometric mean GNU time fell 3.4% on qpdf, 2.0% on
ffprobe and 1.8% on FFmpeg. Separate one-worker runs including
their replay driver used about 3.7% fewer user instructions for
qpdf and 1.3% fewer for both media programs. Git used essentially
the same number of instructions. Small timing differences on other
inputs could also reflect executable layout or host load.

## Skip empty indirect libraries during demand checks (2026-12-28)

[Kova's binder](https://github.com/kovalang-org/kova/blob/e2e674336a2ddcc6bbbc0cb370ffc3201bc1e71d/src/link/bind.kova#L323-L384)
and [Ren 1.2.0](https://ren.j5.nz/releases/v1.2.0/ren-v1.2.0-src.tar.gz)
(`platforms/elf/core_select.ren`) both narrow the work to names that
are still needed. Bald already limits the definitions of an indirect
provider to the symbols the program references only weakly. This often
leaves many providers with no definitions at all.

After keeping the first such library, keep a separate list of the
libraries to ask about each outstanding demand. Keep every library in
the original dependency order, including empty ones. Their imports
and dependencies still matter. Retain the existing threshold for
switching to a name index because a stale hash table can give a
different answer from a walk of the keys.

On x86-64 Linux, 216 paired runs per application replayed prebuilt
GCC and G++ link commands on CPUs 0–5, each with a fresh output and
an empty cache. Against the parent, the geometric mean of paired
times fell 2.9% for ffprobe and 2.5% for FFmpeg in GNU mode. Git
and FeatherPad changed by less than 0.3%. All 13 LLD estimates were within 0.6%
of the parent.

## Checking the dependencies named by a shared library (2026-12-28)

[Kova's binder](https://github.com/kovalang-org/kova/blob/e2e674336a2ddcc6bbbc0cb370ffc3201bc1e71d/src/link/bind.kova#L323-L384)
follows an object's imports as it selects definitions. One place Bald
can narrow a search is the check for unanswered library references.
It needs to know whether any provider can answer. A positive answer
here has no effect on which library wins a binding.

For a versioned import, try the default definition in the library
named by `vn_file`. In a Qt test this answered 11,029 of 11,060
versioned imports. Keep the full search for misses, including exact
non-default versions and definitions supplied by a different library.
Use the normal rules for literal version syntax and for LLD's handling
of a missing dependency.

For a plain import, try libraries named in the first eight `DT_NEEDED`
entries. The limit bounds extra work on misses even with repeated
entries. Skip these probes when the group has a name index. Its keys
can disagree with a stale hash table. Both shortcuts use only libraries
already in the diagnostic search, including the interpreter when eligible.

On x86-64 Linux, 176 paired links per application on CPUs 0–5
replayed the GCC and G++ commands with prebuilt inputs, a fresh output
and an empty cache per link. Relative to the parent, the geometric mean
of paired times fell 3.3% for FeatherPad and 2.5% for Xarchiver in GNU
mode. In LLD mode FeatherPad fell 1.5% and Xarchiver was flat. Git and
FFmpeg changed by less than 1% in both modes.

## When weak references already have a required provider (2026-12-28)

[Kova's binder](https://github.com/kovalang-org/kova/blob/e2e674336a2ddcc6bbbc0cb370ffc3201bc1e71d/src/link/bind.kova#L323-L384)
follows outstanding names. [Ren 1.2.0](https://ren.j5.nz/releases/v1.2.0/ren-v1.2.0-src.tar.gz)
uses a list of demands in `platforms/elf/core_select.ren`. In Bald
the early GNU library selection often repeated a full walk to
answer one question. Will a weak import lose its provider?

When all those imports share one library, look for a strong
reference from an earlier regular object that forces that library
to stay. The reference must reach it before an earlier library
or a regular definition can answer. Require the same answer from
hash probes and enumerated keys, and preserve walks that may switch
a stale table to an eager map. The prefix check stops after 131,072
keys. On uncertainty, run the usual early selection. The final
selection still determines loader order, metadata and diagnostics.

Moving the library ahead of the object can leave the import
unresolved. With an absolute function address, removing the order
check in a test build let a spurious PLT entry defeat a null check.
A group rescan can keep that same library. Test both outcomes
against GNU ld and execute the images.

On x86-64 Linux, 148 paired runs per case on CPUs 0–5 replayed
the GCC and G++ link commands with prebuilt inputs, a fresh output
file and an empty cache per link. Against the parent, this saved
7.5% for FFmpeg, 6.9% for FeatherPad and 5.8% for Xarchiver in
GNU mode. Git changed by less than 1%. The LLD intervals for all
four included zero.

## Prepare a library query once (2026-12-28)

[BAML's MIR linker](https://github.com/BoundaryML/baml/blob/09b3b03da55d30227b454817a710fb39b5e09331/baml_language/crates/baml_mir_linker/src/relocate.rs#L126-L254)
shares read-only lookup data. [Kova's binder](https://github.com/kovalang-org/kova/blob/e2e674336a2ddcc6bbbc0cb370ffc3201bc1e71d/src/link/bind.kova#L323-L384)
follows outstanding names across providers. In Bald, several passes
ask many libraries about the same name. Sharing the hash of
`name@version` still left each library to find the separator and
hash the base again.

Prepare the base bytes, optional version and base hash once per
search. The covering GNU hash path excludes `@` anywhere in
`.dynstr`, so a literal comparison of the qualified spelling there
cannot succeed. Split at the first separator. Check a library's
current map first using the full spelling, including after an edit.
Aeneas checks the split lookup and the use of the string table
invariant. An unchecked raw table can contain literal separators,
so the invariant matters.

On Linux x86-64, 148 paired runs per case on CPUs 0–5 replayed
GCC and G++ link commands with prebuilt inputs, removing the
previous output and giving Bald an empty cache each time. This
saved 6.0% for FeatherPad, 5.6% for FFmpeg and 5.5% for Xarchiver
in GNU mode. The LLD intervals included zero for all three.
Another test of 360 rounds with duplicate copies of each linker
put the LLD change within 0.6% on each of five smaller programs.

## Filter library names for section bounds (2026-12-28)

[Kova's runtime index](https://github.com/kovalang-org/kova/blob/e2e674336a2ddcc6bbbc0cb370ffc3201bc1e71d/src/link/runtime_index.kova#L191-L293)
and the demand list in [Ren 1.2.0](https://ren.j5.nz/releases/v1.2.0/ren-v1.2.0-src.tar.gz)
(`platforms/elf/core_select.ren`) suggested asking which names could
possibly survive an export scan. In Bald, shared libraries can cause
the linker to define section bounds even if no object has used them.

- `__start_` and `__stop_` require a C identifier. A completed section
  summary with no identifier groups rules out every such name. An
  unknown summary keeps the search.
- The eight standard names and valid section markers all exclude `@`.
  For exact, unedited definitions, stop before the generated version
  keys. Keep the references and their order. The ordinary export
  enumeration still visits every key.
- Clamp the length filter at 63. A long C++ name used to wrap around
  and sometimes trigger the comparisons for a short standard name.
- Preserve the eager map walk for non-exact libraries. Building that
  map can affect subsequent lookups on a stale GNU hash table.

On x86-64 Linux, 156 paired runs per case through GCC or G++ on
CPUs 0–5 used prebuilt inputs, a fresh output and an empty cache
per link. A C++ link against libclang-cpp and LLVM took 3.7% less
time in GNU mode and 4.6% less in LLD mode. A C link against libclang
saved 2.4% in GNU mode. Its LLD interval included zero.

## Store base names beside their versions (2026-12-28)

[BAML's MIR linker](https://github.com/BoundaryML/baml/blob/09b3b03da55d30227b454817a710fb39b5e09331/baml_language/crates/baml_mir_linker/src/relocate.rs#L126-L254)
shares read-only export data between linker tasks. Walking the export
data in Bald exposed another opportunity for reuse. The order of
`.dynsym` entries can differ substantially from the order of the names
in `.dynstr`. Repeated scans of the keys end up jumping around the
string table, especially for large C++ libraries.

The parser already builds `name@version` in symbol order. Once a run's
storage is stable, use those prefixes for the base keys too. This
changes the addresses of the bytes, preserving their contents, order
and owners. Use the shortcut only for runs of at least 512 definitions
where **each** definition added both keys. A hidden version and an
unversioned symbol can cancel in the counts while leaving the two
lists out of step. Runs with either keep their original slices. A
separate compact copy of all names did not pay for itself.

On a Ryzen 9 7950X3D, CPUs 0–5, automatic workers and warm inputs, 130
interleaved standalone GNU links per build, fresh output and no cache.
Times are medians, with paired changes and 95% intervals.

| Program | Before (ms) | After (ms) | Change |
| --- | ---: | ---: | ---: |
| C++ calling Clang and LLVM | 48.79 | 46.78 | −4.3% [−4.9, −3.6] |
| Same libraries, grouped with static zlib | 80.36 | 76.89 | −5.4% [−6.4, −4.4] |
| C calling LLVM | 23.79 | 23.56 | −1.0% [−1.7, −0.2] |
| Qt 6 | 46.49 | 46.33 | −0.2% [−0.9, +0.5] |
| Go JSON | 16.42 | 16.64 | +1.3% [+0.2, +2.4] |

In a 330-pair repeat for smaller cases, Go JSON was +0.7% (−0.1% to
+1.5%). The five estimates were all within 0.7% of the baseline.
In 188 pairs through GCC with prebuilt objects the two C++ programs
saved 2.8% and 7.3%. The standalone C++ savings still measured 3.7%
each with the earlier-archive shortcut already enabled. LLD mode
showed little change.

## Limit dependency searches to possible earlier archives (2026-12-28)

[Kova's runtime index](https://github.com/kovalang-org/kova/blob/e2e674336a2ddcc6bbbc0cb370ffc3201bc1e71d/src/link/runtime_index.kova#L191-L293)
and [Rat's archive selection](https://github.com/hexratcc/rat/blob/b4b02f2eac1beb450b819d7d7db77df91bde5c8b/src/linker/linker.cpp#L44-L81)
suggested asking which providers a lookup could actually affect.

In a native GNU link, a resolution through `DT_NEEDED` can suppress
extraction for a shared library's reference only when its first archive
provider has a lower scan rank. Skip the walk for libraries up to the
first member. They still participate as providers for other libraries.

When an archive precedes a library with at least 128 imports, use up to
8,192 metadata rows to mark possible archive names in an 8 KiB bitmap.
Keep the full search for hits. Stop using negative answers beyond the
rank of any member that could have aliases, lacks complete native
metadata or exceeds the budget. This uses ranks even when the input
slice is out of order. Unassigned ranks cannot exclude a provider.
Discover embedded IR first. Plugin links need the complete answers.

On x86-64 Linux, 144 interleaved pairs through GCC in GNU mode used
prebuilt objects, CPUs 0–5, automatic workers, warm inputs, a fresh
output and a new private cache for every command. Times are medians to
driver return. Changes use paired ratios with 95% intervals.

| Program | Before (ms) | After (ms) | Change |
| --- | ---: | ---: | ---: |
| C using GTK, SQLite and Cairo | 22.48 | 19.70 | −12.3% [−13.0, −11.7] |
| Qt 6 | 47.66 | 42.79 | −10.1% [−10.6, −9.6] |
| C querying three FFmpeg libraries | 24.96 | 23.22 | −6.8% [−7.5, −6.1] |
| C calling libcurl | 13.89 | 13.35 | −3.6% [−4.5, −2.7] |
| C++ calling Clang and LLVM | 49.49 | 47.63 | −4.2% [−5.0, −3.3] |
| C hello world | 7.39 | 7.40 | +0.5% [−0.3, +1.2] |
| C++ hello world | 9.60 | 9.62 | −0.2% [−1.1, +0.7] |

In 142 standalone pairs with an archive before GTK, the command took
12.6% less time. Raising the budget to 32,768 rows gave little further
benefit. LLD mode usually bypasses this search. All 13 LLD-mode
intervals through GCC included zero.

The two Bald builds agreed on 1,440 dependency cases and 720 cases
around the cutoffs. The tests cover regular and thin archives, versioned
symbols, indirect dependencies, linker scripts and both modes. A subset
of 144 commands compared against GNU ld 2.42 had 12 existing differences
in archive selection and unresolved references. Both Bald builds gave
the same answers on those commands.

## Reuse the archive probe for shared library order (2026-12-28)

[Kova's runtime index](https://github.com/kovalang-org/kova/blob/e2e674336a2ddcc6bbbc0cb370ffc3201bc1e71d/src/link/runtime_index.kova#L191-L293)
uses the imports of a program to select runtime sections. One useful
variation for arbitrary archives is to keep a negative answer from the
current link. In GNU mode, the first read of an `--as-needed` library
in a link with explicit groups can ask whether an earlier archive
could supply one of its definitions. This used to repeat the lookup
for every exported name.

When seeding such a library, each hit in the lazy table has just
been recorded in `codegen_shadows`. Check the first member for each
hit there, before visibility or plugin processing can remove entries.
If no matching member precedes the library, the list that
`needed_past_archives` would build is empty. Keep the ordinary demand
test and skip that second walk. A possible earlier provider, including
one through a default version, still takes the full path.

On a Ryzen 9 7950X3D, CPUs 0–5, automatic workers, warm inputs, empty
private caches and fresh outputs, 130 interleaved standalone GNU links
per build gave these results. The table shows medians and paired changes
with 95% intervals.

| Program | Before (ms) | After (ms) | Change |
| --- | ---: | ---: | ---: |
| C++ calling Clang and LLVM | 48.79 | 47.88 | −1.7% [−2.4, −1.0] |
| Same libraries, grouped with static zlib | 80.36 | 78.63 | −3.0% [−4.0, −2.1] |
| C calling LLVM | 23.79 | 23.49 | −1.0% [−1.8, −0.2] |
| Qt 6 | 46.49 | 46.38 | +0.1% [−0.9, +1.1] |
| C calling FFmpeg | 24.99 | 25.16 | +0.9% [+0.3, +1.5] |

In 188 separate pairs through GCC with prebuilt objects the C++ cases
saved 1.7% and 1.0%. The FFmpeg difference did not repeat there
(−0.1%, interval −0.5% to +0.4%). Most smaller links changed little.

## Versioned imports in shared libraries (2026-12-28)

[BAML's MIR linker](https://github.com/BoundaryML/baml/blob/09b3b03da55d30227b454817a710fb39b5e09331/baml_language/crates/baml_mir_linker/src/relocate.rs#L126-L254)
shares import and export tables during relocation.
[Rat](https://github.com/hexratcc/rat/blob/b4b02f2eac1beb450b819d7d7db77df91bde5c8b/src/linker/linker.cpp#L156-L221)
keeps one demand table as it visits providers. Following a single
versioned import through Bald exposed two separate allocation costs.

- The parser stores `name@version` for later resolution. Build that
  spelling once in the link arena. An unversioned reference still
  borrows the original bytes.
- The check for undefined references from shared libraries also sees
  the base name and version separately. Without an index, try the default
  version in each library first, sharing the GNU hash of the base name.
  Build the explicit key only if that search fails. With an index, keep
  looking up the exact spelling first. In either case a default match in
  a later library still counts. A literal `@@` still takes the library's
  full definition path. Keep the two object-file spellings and the
  original diagnostic when neither library lookup succeeds.

On a Ryzen 9 7950X3D, CPUs 0–7, release Bald in GNU mode, 192 interleaved
pairs through GCC with prebuilt objects, warm inputs, fresh output and
automatic worker selection. Medians include GCC startup. Percent changes
use paired times with 95% intervals.

| Program | Before (ms) | After (ms) | Change |
| --- | ---: | ---: | ---: |
| C querying three FFmpeg libraries | 19.78 | 19.28 | −2.5% [−2.9, −2.2] |
| C querying libcurl | 11.05 | 10.80 | −2.0% [−2.4, −1.7] |
| C using GTK, SQLite and Cairo | 16.44 | 16.33 | −0.7% [−1.3, −0.2] |
| C calling libclang | 16.12 | 15.97 | −0.9% [−1.3, −0.5] |
| C++ hello world | 7.44 | 7.43 | −0.5% [−1.0, +0.0] |

In the same LLD-mode experiment all nine intervals included zero.
A separate 194-round direct GNU comparison isolated the lookup change.
For the FFmpeg and libcurl calls it saved 1.8% and 2.5% respectively.
Adding the arena change brought those to 3.3% and 3.4%. With 16,384
synthetic versioned imports, lookup alone saved 2.1%, both together 4.2%.
A trial that only changed storage sometimes slowed down the subsequent
version check on long names. Prefetching names gave mixed results.

## Absolute fields in unallocated x86-64 sections (2026-12-28)

[Lingua](https://github.com/autobutler-org/lingua/blob/e79aa72e2b7032e7924f832056535f0a5bee6cf8/src/build/link/mod.rs#L93-L135)
looks up a target and patches a known field with a range check. Its
x86-64 example uses a PC-relative displacement. Bald's opportunity was
absolute fields in debug sections. A GCC 13 SQLite object built with
`-O2 -g` has 88,498 unsigned 32-bit and 70,024 absolute 64-bit relocations.
A reference to a local debug section often has symbol value zero and
carries the entire offset in the addend.

Use the prepared loop even below 65,536 merge fragments. For untouched
non-allocated sections, write ordinary `R_X86_64_32` and `R_X86_64_64`
fields from the resolved value and addend. Require a defined local for a
zero value. Check the full sum before narrowing. Leave overflow, short
tails, special flags, edits and possible tombstones to the general path.
The Lean proof checks the stored bytes and the reference range rule for
both widths. It also checks that a successful direct write at symbol
value zero has a local definition. Tests distinguish a defined zero from
an undefined local in both drivers.

On a Ryzen 9 7950X3D running Linux x86-64, GCC commands linked prebuilt
objects using `-fuse-ld=bfd` or `-fuse-ld=lld` with Bald selected via
`-B`. Each command got a fresh output and empty private cache, with
automatic worker selection. Medians in milliseconds include compiler
driver startup. Changes are paired geometric means over 120 GNU and
160 LLD pairs, balanced for execution order. Each program ran and the
two builds emitted identical files.

| Program | GNU ms | Change | LLD ms | Change |
| --- | ---: | ---: | ---: | ---: |
| C++ hello world | 7.37 → 7.39 | 0.0% | 5.68 → 5.70 | +0.3% |
| SQLite | 10.66 → 10.55 | −0.9% | 9.21 → 9.06 | −1.9% |
| C++ regex | 9.95 → 9.82 | −1.1% | 7.99 → 7.65 | −4.4% |
| C++ regex, static libstdc++ and libgcc | 9.97 → 9.83 | −1.2% | 8.83 → 8.48 | −4.1% |
| C++ regex, fully static | 12.87 → 12.72 | −1.2% | 11.02 → 10.67 | −3.3% |
| Rust word count | 12.26 → 12.20 | −0.6% | 10.42 → 10.31 | −1.2% |

Input order changes how much of the saving reaches the end of a link.
In a separate 144-pair run of Bald alone, putting the large SQLite
object first saved 6.3% with the LLD driver. Reversing just the two
objects saved 3.0%. The corresponding GNU figures were 3.1% and 1.3%.
With one worker, the LLD writer phase took 12.2% less time for SQLite
and 16.6% less for regex. Lowering the threshold for splitting sections
over more workers also reduced some wall times but cost extra CPU, so
the thresholds stayed unchanged. Clang's SQLite object, the build
without debug info and large Bevy and ClickHouse links showed no
repeatable improvement.

## Fewer names to track in GNU library groups (2026-12-28)

[Rat's linker](https://github.com/hexratcc/rat/blob/b4b02f2eac1beb450b819d7d7db77df91bde5c8b/src/linker/linker.cpp#L156-L221)
starts from references and records which of those names each library
can satisfy. In Bald a later archive member or a previously hidden shared
library can change the answer. Keep every pass and definition position,
but use one unaddressable slot for all the names no pass can ask for.

For a fresh catalog in final native selection, build a temporary bit set
from the routing hashes the parser already collected for every global
name. Include unselected archive members, library references, root
symbols and both sides of each wrap mapping. Test the same inexpensive
sample on library definitions, in parallel for large flat tables. Every
possible match still goes through the full keyed hash and slot lookup
in definition order. Keep the full catalog for existing slots, a handoff
to another selection, incomplete metadata, plugins, scripts that can add
names and versioned object symbols.

Start at 4,096 definitions. Limit the extra walk to two thirds of the
definition count rounded up, clamped to 8,192–65,536 potential queries.
The lower bound leaves room for startup archives. With a higher limit
and 99% of 65,536 definitions imported, the link took 4% longer than
with the parallel catalog. With this cutoff it took 0.9% longer over
72 pairs on eight cores (95% interval from −0.2% to +2.0%). Importing
all 131,072 definitions took 0.4% longer (−0.4% to +1.2%).

These are two separate experiments on a Ryzen 9 7950X3D, Linux x86-64.
Both used the GNU driver, fresh outputs, automatic worker counts and
120 order-balanced pairs per row. The linker column measures standalone
links with empty private caches. The driver column measures a separate
set of compiler commands with prebuilt objects, including driver startup.
The table shows median foreground times in milliseconds. The changes
are paired geometric means. A dash means that experiment had no such case.

| Program | Linker ms | Change | Driver ms | Change |
| --- | ---: | ---: | ---: | ---: |
| C hello world | 4.66 → 4.49 | −4.0% | 6.52 → 6.32 | −3.0% |
| C++ hello world | 6.17 → 5.62 | −9.4% | 7.86 → 7.37 | −6.8% |
| SQLite | 9.67 → 9.41 | −2.9% | 11.00 → 10.61 | −3.1% |
| Small Rust executable | 10.81 → 10.53 | −2.7% | — | — |
| Rust word count | — | — | 12.86 → 12.46 | −2.7% |
| C++ regex | 8.72 → 8.22 | −5.5% | 10.41 → 9.90 | −5.2% |
| C++ regex, static libstdc++ and libgcc | 8.32 → 8.31 | −0.1% | 10.03 → 10.01 | −0.4% |
| C++ regex, fully static | — | — | 12.96 → 12.91 | −0.6% |
| C++ ICU text normalization | 8.32 → 7.32 | −11.8% | 10.06 → 9.12 | −9.7% |
| Go JSON processing (gccgo) | 11.79 → 9.50 | −19.2% | 13.08 → 10.74 | −17.3% |
| D word sort | 7.48 → 6.79 | −9.5% | — | — |
| Ada statistics | 6.77 → 6.20 | −8.6% | — | — |
| GTK, SQLite and Cairo | 14.28 → 14.02 | −1.5% | 15.90 → 15.59 | −1.7% |
| C using libLLVM 23 | 17.95 → 13.20 | −26.5% | — | — |
| C++ using libclang-cpp and libLLVM 23 | 35.03 → 24.59 | −30.0% | 36.90 → 26.19 | −29.1% |

The regex links with static libraries bypass this catalog. The two
release builds matched on 48,000 generated GNU group commands and 64,000
other generated commands covering library order, versions, exports,
section GC and ICF.

A repeat with the filesystem at 82% usage, down from 99%, gave similar
results over another 120 pairs. Standalone link time fell 3.9% for C
hello world, 8.1% for C++ hello world, 2.7% for SQLite, 6.0% for C++
regex and 11.7% for ICU. The corresponding compiler commands saved
3.3%, 7.2%, 2.1%, 4.7% and 9.5%. The fully static regex command and
the large program controls were within measurement uncertainty.

## Ruling out library names in their destination shard (2026-12-28)

[Rat's linker](https://github.com/hexratcc/rat/blob/b4b02f2eac1beb450b819d7d7db77df91bde5c8b/src/linker/linker.cpp#L156-L221)
indexes names that can need a library. Bald's ELF export scan also needs
to find definitions the executable can supply to libraries. For this scan
the finished global index tells us when a library name cannot match.
In a small index, record the shards containing each name length, including
aliases. Reject absent lengths before computing the route hash. If the
destination shard lacks that length, skip the second hash and table probe.

Lengths 256 apart and shard numbers 16 apart share bits. These collisions
only admit extra lookups. Keep the existing fallback for keyed indexes
and indexes over 1,024 entries. Also admit every shard for a length once
more than four bits are set. Without that cutoff, a test with eight globals
and 500,000 library keys of the same length slowed by 2.6% on one worker.
With the cutoff it sped up by 2.8%.

Here are median standalone link times in ms. Across 180 rounds the order
was balanced between the candidate and two identical builds of `3fb7a5a526`.
A Ryzen 9 7950X3D ran the LLD driver on CPUs 0–7, with fresh ext4 outputs,
`BALD_CACHE=0 --no-incremental --no-fork` and Linux 6.8. The C and C++
commands include the normal GCC startup files and libraries.

| Program | Automatic workers | One worker |
|---|---:|---:|
| C++ calling libclang-cpp and libLLVM 23 | 10.66 → 10.34 | 18.94 → 17.56 |
| C calling libLLVM 23 | 5.78 → 5.76 | 10.75 → 10.46 |
| C++ using std::regex | 6.19 → 6.18 | 7.58 → 7.44 |
| C using GTK, SQLite and Cairo | 4.14 → 4.14 | 5.70 → 5.70 |
| Small Rust executable | 8.11 → 8.14 | 11.21 → 11.22 |

With forking and automatic workers on CPUs 0–31, the first program
saved 2.8% in LLD mode and 1.6% in GNU mode over 150 rounds. The
identical builds differed by 0.0% and 0.2%. Most smaller links were
within 1%. In another 156 rounds on CPUs 0–7, a word sorter linked
against the shared D runtime went from 4.24 to 4.19 ms with automatic
workers and from 5.76 to 5.55 ms with one. A C++ text tool using ICU
was flat with automatic workers and went from 6.12 to 5.99 ms with one.
Across 64,000 generated commands the old and new builds
agreed on outputs and failures, including versions, GC and ICF.

## Ruling out long shared definitions before archive lookup (2026-12-27)

A small archive and a large shared library can cost more to resolve
together than their overlap suggests. On the Rat object calling LLVM 23
in LLD mode, Bald looked for 116,486 names among 669 lazy entries.
None matched. The longest archive key was 36 bytes, including aliases.
Checking that bound leaves 17,678 names to hash. Tracking every length
would have ruled out just one more name.

For a batch of at least 8,192 keys, find the longest name in the
finished archive table if its capacity is at most 1/16 of the batch.
That bounds the cost of walking sparsely populated shards. The ordinary
lookup already requires equal lengths. The bound never discards a hit
and preserves the order of the remaining keys. It adds no field to
archive entries and the small cases skip the scan.

On the same host as the embedded tests below, these are medians in ms
over 384 paired uncached calls, restarting after 16 pairs and alternating
which process starts first. Each link writes a fresh output.

| Rat calling LLVM 23 | CPUs 0–7 | CPUs 0–31 |
|---|---:|---:|
| One worker | 5.241 → 5.011 | 5.340 → 5.133 |
| Automatic | 2.842 → 2.780 | 3.806 → 3.745 |

With the two-worker ceiling the direction changed between runs on
both CPU sets. A repeat with 1,536 pairs saved 2.3% on CPUs 0–7 and
lost 3.0% on CPUs 0–31. Two byte-identical builds differed by 0.9%
and 1.9% respectively. For the standalone LLD driver on CPUs 0–7 with
one worker the same input went from 10.858 to 10.615 ms over 120 pairs,
with 2.3% less CPU time. The five LLVM versions (17, 18, 20, 22 and 23)
saved 1.4–2.9% elapsed in that setup. Automatic standalone timing and
GNU mode were less conclusive.

A separate check varied the number of definitions around the threshold,
the longest matching name, version aliases, archive order and
`--as-needed`. Across both driver modes and one and four workers, all
720 successful links matched in bytes and execution. Another 288 invalid
inputs gave the same first diagnostic.

## Reading the host's file creation mask (2026-12-27)

A running compiler can change its mask between calls, even if the
next link reuses its previous output. The embedded scope used to make
a temporary directory and file to learn the mask on every invocation.
On Linux, read the [calling thread's status](https://man7.org/linux/man-pages/man5/proc_thread-self.5.html)
once per call. The kernel reports [the file creation mask in octal](https://man7.org/linux/man-pages/man5/proc_pid_status.5.html).
Read bytes because other fields can contain a non-UTF-8 thread name.
The library keeps the private probe as its fallback. The standalone
linker still caches its result and now shares the Linux reader.

Same Kav hello input and Rust host as below, here with 384 pairs.
I started fresh processes after every 16 pairs, reversing host startup
order each time. Wall ms include the newline and reply.

| Link | CPUs 0–7 | CPUs 0–31 |
|---|---:|---:|
| Fresh output, caching off | 0.436 → 0.382 | 0.445 → 0.397 |
| Unchanged output, default caching | 0.289 → 0.234 | 0.300 → 0.249 |

A separate host cycled through all 512 masks. I checked the observed
mask and the output mode after 2,048 calls, including both executables
and relocatable files. I also made opening the status file fail with
`EACCES`, `EIO` and `ENOENT` under seven masks. The 21 fallbacks used the
private probe, cleaned it up, left the host's mask alone and matched
the successful reads in both bytes and permissions.

## Respecting a one-worker limit on embedded ELF links (2026-12-27)

The small static case below is one way an embedded ELF link can end
up with one worker. A compiler can ask for one, set a ceiling of one,
or ask for more than its ceiling. All can keep the worker that ran
the early probes. This applies when the link defers pool construction
through the cache check and then selects a single pool. RISC-V keeps
its arena seeding. Standalone links keep their own startup policy.

Check the final pool size in the ELF driver. An earlier version tried
to infer it from the request and host options at the front end. That
duplicated part of pool sizing and missed automatic choices. The check
in the driver also covers the small static case. It requires a worker
in an existing one-worker pool, so it never registers the host thread.

Median wall ms from the same Rust host experiment as below, here
with `--threads=1` and 256 paired rounds per row. I reversed host
startup order every 16 pairs. Executable bytes and program results
were checked outside the timer.

| Input | CPUs 0–7 | CPUs 0–31 |
|---|---:|---:|
| Kav hello | 0.495 → 0.443 | 0.544 → 0.459 |
| Rat SQLite shell | 4.170 → 4.069 | 4.791 → 4.198 |
| Rat caller of LLVM 23 | 5.337 → 5.228 | 6.227 → 5.280 |
| BAML greeting | 13.642 → 13.447 | 15.099 → 14.272 |

With only a one-worker ceiling, Rat's LLVM example took 5.245 ms
instead of 6.356 on CPUs 0–31 (144 pairs). Kav hello already took the
small static route and stayed at about 0.44 ms. I traced 840 API calls
on four CPUs. Thread creation dropped in all 58 groups eligible for
the change and stayed the same in all 82 controls, including RISC-V,
a wider pool and a link with 50 inputs.

The two-worker LLVM control looked 1.4% slower in an earlier eight-core
run. Two byte-identical builds of the original host also differed by
several percent when I changed the launch order. Varying the order
between blocks of 16 pairs, I measured 4.402 → 4.400 ms for the
two-worker control over 1,536 pairs. The serial case was more stable.
When I restarted both hosts after eight pairs instead, the serial LLVM
caller was faster in 184 of 192 blocks, and Kav hello in all 192.

With two workers on CPUs 0–7, Rat's SQLite shell and the BAML greeting
were each about 0.5% slower in 256 pairs. In a repeat with 640 pairs
I measured 3.326 → 3.347 ms and 8.579 → 8.637 ms respectively. These
links still construct a second pool. The one-worker savings above
are specific to links that can keep their first worker.

## The first worker of an embedded ELF link (2026-12-27)

[Lingua](https://github.com/autobutler-org/lingua/blob/e79aa72e2b7032e7924f832056535f0a5bee6cf8/src/build/mod.rs#L277-L321)
writes its ELF image in process. To measure this part of compiler
integration, I passed [Kav's static link](https://srcdump.net/shrub/kav/tree/main/item/compile.c.html)
to `bald_elf_lib::link` in a running Rust program. Kav itself still
launches a linker. Its standalone times are in the earlier section.

Each embedded invocation starts on a private one-worker pool, including
the early probes. For the same small static object that qualifies for
one worker in a standalone process, the ELF driver can now continue on
that worker after the fast-relink check. It needs no second pool.
The width is local to this call. The host thread stays out of Rayon
and keeps its affinity. A thread count set by the user or environment
still takes precedence. On four cores three fresh uncached hello links
made 3 threads in total, down from 15.

Median elapsed ms on the 7950X3D, 192 interleaved pairs per example,
warm objects and a fresh ext4 output. Two Rust processes received a
newline per link and sent back the call duration. I restarted both after
every 32 rounds. Wall time includes the exchange. Incremental linking
and caching were off. I checked output hashes and ran the executables
before and after each block.

| Input | Call on CPUs 0–31 | Wall on CPUs 0–31 | Wall on CPUs 0–7 |
|---|---:|---:|---:|
| Hello | 0.610 → 0.436 | 0.635 → 0.457 | 0.570 → 0.460 |
| Cat | 0.624 → 0.439 | 0.646 → 0.461 | 0.574 → 0.463 |
| Args | 0.617 → 0.442 | 0.640 → 0.463 | 0.590 → 0.465 |
| Fibonacci | 0.601 → 0.423 | 0.624 → 0.445 | 0.570 → 0.455 |

With default cache settings on the full host, the wall time for hello
went from 0.760 to 0.571 ms for a fresh output and 0.304 to 0.300 ms for
a repeated link with its previous output. A cache hit already bypassed
the second pool.

Merely asking for a second pool of width one took 3.4% longer on a dense
64 KiB symbol test with two CPUs available. Reusing the entry worker cut
time by 7.0% on two CPUs and 3.2% on eight in 240 more pairs each.
The 64 KiB limit works for both kinds of invocation. An apparent 3.9%
slowdown linking a Rat object with LLVM 23 on eight CPUs did not recur
in two further 640-pair runs in opposite launch orders. This input
takes the ordinary path.

## Storage for library names (2026-12-27)

A single scan of a shared library already has the plain names and
their symbol numbers in the right order. Append the versioned spellings
and their owners to these two arrays. When splitting a scan, reserve
only the plain prefix in each run and keep the existing parallel join.
It places every plain name before any versioned one.

Skip reserving space for versioned names when there is no version table
or no version definition. Otherwise divide the size of `.dynstr` by the
number of non-null dynamic symbol slots. Allow 16 bytes for a version
and round up to 64, 128 or 256 bytes per symbol for the first allocation,
with at most 256 MiB per run. This is a capacity hint. Longer names
and versions still grow the buffer. The estimate never determines which
key or symbol to keep.

- Across the local Linux LLVM 17, 18, 20, 22 and 23 libraries, all 70
  runs of up to 4,096 symbols exceeded the old 64-byte budget. None
  exceeded 128. LLVM 23 needed 70.4 to 85.1 bytes per slot, counting
  only the spellings actually appended.
- With the Rat caller of `LLVMGetVersion`, adjacent dynamic symbol names
  in LLVM 23 were over 4 KiB apart 98.6% of the time. Prefetching one
  or two cache lines 12 or 32 names ahead gave little benefit. A fixed
  96 bytes helped LLVM but overshot after growing. On a library of
  40,960 versioned names 244 bytes long, it cost 16% elapsed. Keeping
  the usual doubling steps cut elapsed time by 22% on that input.

Direct links on the 7950X3D, eight physical cores sharing L3, release
`bald-elf`, cold process, warm inputs, fresh ext4 output and cache off.
These are medians in ms for just the storage change in 144 interleaved
rounds, with no executable version script.

| Input | Mode | Auto before | Auto after | One worker before | One worker after |
|---|---|---:|---:|---:|---:|
| Rat with LLVM 23 | LLD | 6.94 | 5.89 | 11.77 | 11.21 |
| Rat with LLVM 17 | LLD | 6.35 | 5.52 | 11.17 | 9.94 |
| 500,000 plain exports | LLD | 11.45 | 11.31 | 20.82 | 18.23 |
| C greeting | LLD | 3.00 | 3.02 | 3.53 | 3.51 |
| Rat with LLVM 23 | GNU | 20.87 | 19.96 | 28.90 | 28.46 |
| Rat with LLVM 17 | GNU | 18.93 | 18.20 | 26.65 | 25.75 |
| 500,000 plain exports | GNU | 13.32 | 13.32 | 22.28 | 19.68 |
| C greeting | GNU | 4.62 | 4.66 | 5.12 | 5.10 |

LLD mode with LLVM 23 also cut CPU time from 26.28 to 25.14 ms and
peak RSS from 44.25 to 42.75 MiB. On one worker the 500,000 plain
exports used 54.25 instead of 63.25 MiB. The small C link cost an
extra 0.02 to 0.04 ms with automatic workers. The LLD SQLite shell
link also cost 0.02 ms more. Using separate loops for names and
owners did not recover that cost. Reusing the arrays for plain names
alone improved the export test but took longer for versioned libraries
on one worker.
In a separate 24-pair check on five large C++ applications, all ten
elapsed intervals included zero. An apparent 2% CPU increase on Firefox
disappeared in a repeat with other cores idle. Across 48 more rounds,
GNU elapsed rose 0.4% and the LLD interval included zero.

For each of 37 name and version length combinations, I ran 64 pairs
in LLD mode with automatic workers and 64 with one worker. Of the 74
elapsed intervals, 67 were below zero and seven overlapped zero.
Both builds agreed on all 296 execution checks in the two modes and
worker settings, plus 56,000 generated commands covering archive groups,
symbol versions, aliases, weak symbols and TLS.

## Versioned library definitions and executable exports (2026-12-27)

With an output version script, LLD mode used to check every missed
library name for a version, look up the node, then sometimes search the
libraries again. An earlier export scan for GC or ICF skipped these
checks. In one program the choice of GC decided which function ran.

- Establish the required aliases while folding explicit defaults, before
  any of the export scans. With no explicit defaults there is no extra
  search. A library's reference to a version still asks for the default
  in both modes. See [compatibility](compatibility.md) for the distinction
  between a library referencing a version and defining it.
- Probe library indexes directly for up to 512 potential probes or up to
  a quarter as many probes as definition keys. Above that, scan the keys
  once. When the keys outnumber the defaults, retain just matches for
  requested spellings. Always probing more than doubled the time with
  32,768 defaults and 32 small libraries.
- The stable LLD sort used to look up each symbol's last position on
  every comparison. Cache the sort keys and keep the result of folding
  the defaults to one per base name. Only GNU mode still needs a second
  map of earlier defaults. Reuse the buffer for the single-@ spelling.

Each link used a script assigning a version to `_start`. The callers
have no explicit default versions. These are LLD-mode medians in ms
before and after the change, with 144 pairs on eight physical cores.

| Input with version script | Automatic workers | One worker |
|---|---:|---:|
| Rat with LLVM 23 | 7.11 → 6.92 | 13.16 → 11.82 |
| GCC with LLVM 23 | 7.08 → 6.87 | 13.04 → 11.75 |
| 500,000 library exports | 11.61 → 11.24 | 23.09 → 20.61 |

With 32,768 explicit defaults and 32 libraries of 8,192 definitions
each, 54 pairs took 24.85 → 22.27 ms with overlapping names, and
19.70 → 15.86 ms with disjoint names. Without the cached ordering and
single map the overlapping case had regressed in an earlier run.

## Library export lookups in input order (2026-12-27)

[BAML's intermediate linker](https://github.com/BoundaryML/baml/blob/09b3b03da55d30227b454817a710fb39b5e09331/baml_language/crates/baml_mir_linker/src/relocate.rs#L126-L254)
assigns ranges to packages and resolves imports against read-only tables.
[Lingua's linker](https://github.com/autobutler-org/lingua/blob/e79aa72e2b7032e7924f832056535f0a5bee6cf8/src/build/link/mod.rs#L37-L58)
keeps the original order of items that survive its reachability pass.
In Bald the corresponding constraint is that several consumers of the
library name cache agree on the position of every definition and reference.
Repeated names and misses occupy slots. A dependency name does not.

- If a library supplies at least 4,096 contiguous definition keys, count
  the slots and give each library a disjoint region of the output. Map
  keys from the input slices straight into that region. Keep the flat
  parallel walk for small inputs and for long reference lists or large
  definition maps without contiguous keys. GNU links with native default
  versions keep their separate lookup rules.
- In a small global index, reject absent lengths before hashing the
  library name. Use the actual index entries, including aliases. Lengths
  64 bytes apart share a bit. A keyed index or more than 1,024 entries
  disables the filter.
- Standard bounds and automatic section markers need a separate scan.
  Split it inside an exact library with at least 8,192 keys. Most names
  fail the prefix and length checks.

Release medians in ms on eight physical cores of the 7950X3D, 144
interleaved triples, with the direct link method described below. Each
column adds just the indicated change to the preceding build. The first
two builds repeat the GNU demand experiment. The LLD rows serve as a
control for that GNU change.

| Input | Mode | `d3d0aa1439` | + GNU demand | + export lookups |
|---|---|---:|---:|---:|
| Rat with LLVM 23 | GNU | 27.24 | 22.77 | 21.27 |
| Rat with LLVM 17 | GNU | 24.78 | 20.31 | 19.16 |
| Rat SQLite shell | GNU | 6.94 | 6.72 | 6.21 |
| BAML greeting | GNU | 13.10 | 12.99 | 12.72 |
| Rat with LLVM 23 | LLD | 8.23 | 8.20 | 6.84 |
| Rat with LLVM 17 | LLD | 7.40 | 7.38 | 6.39 |
| Rat SQLite shell | LLD | 4.55 | 4.55 | 4.46 |
| BAML greeting | LLD | 7.98 | 7.93 | 7.91 |

On the Rat/LLVM 23 case, the last step reduced total CPU time from
63.11 to 59.06 ms in GNU mode and from 29.17 to 26.05 ms in LLD mode.
Looking up the same inputs compiled with GCC gave similar gains. A
general check for empty shards on every global lookup did little here
and would have charged other users of the index.

The first and last builds agreed on 56,000 generated commands, including
33,556 matching outputs and 22,444 matching failures. These include the
GNU demand cases below, additional LLD runs varying GC and ICF, and
explicit checks of aliases, output versions and section bounds.

## GNU shared-library demand in small executables (2026-12-27)

[Rat's linker](https://github.com/hexratcc/rat/blob/b4b02f2eac1beb450b819d7d7db77df91bde5c8b/src/linker/linker.cpp#L194-L221)
stops its library search when it has resolved every required name. GNU
archive groups, explicit dependencies and symbol versions can still affect
a Bald link at that point. Instead use facts available at each group visit
to avoid work on individual definitions.

- A Rat object calling `LLVMGetVersion` against LLVM 23 gave the GNU
  demand catalog 123,081 entries across five libraries, with 122,681
  distinct slots. Only 242 slots had strong references from libraries.
  Use the existing slot bitmap to skip impossible entries when preparing
  the referrer index. Compare the full spelling of each remaining key.
- Wait until the first read or write to allocate the four dense history
  columns. A group can start recording private facts before the caller
  has used the shared empty history. This saves an allocation and copy
  of about 3.7 MiB on the LLVM 23 link.
- In a one-worker pool, assign slots and return them in one pass. With
  multiple workers split the final lookup inside lists of 8,192 or more
  keys. Preserve existing slot numbers and each library's key order.
- For an executable and an exact, unedited library with at least 4,096
  keys and fewer globals than one eighth of that count, check the raw
  symbol type and cached global before materializing the record. Check
  every TLS definition even without a native reference. Two libraries
  can disagree about TLS by themselves.

Medians in ms of 144 interleaved pairs against `d3d0aa1439` on a
7950X3D, eight physical cores sharing L3, release `bald-elf` invoked
as `ld.bfd`, fresh ext4 outputs, `BALD_CACHE=0 --no-incremental --no-fork`.
Direct replays of GCC's native link commands include startup objects and
system libraries. Rat compiled the three C cases at `-O1`.

| Input | Auto before | Auto after | One worker before | One worker after |
|---|---:|---:|---:|---:|
| Rat with LLVM 23 | 26.70 | 22.45 | 35.12 | 29.15 |
| Rat with LLVM 17 | 24.36 | 20.13 | 32.94 | 27.06 |
| Rat SQLite 3.38.2 shell | 7.09 | 6.80 | 8.09 | 7.69 |
| BAML native greeting | 13.74 | 13.64 | 20.68 | 20.37 |

LLVM 23 total CPU time went from 70.09 to 62.68 ms and peak RSS from
81.0 to 75.2 MiB on auto. Compiling the same caller with GCC gave a
similar elapsed change, 26.84 to 22.40 ms. Allowing all 32 CPUs, 120
paired Rat links against LLVM 23 went from 27.54 to 23.18 ms.

The two builds agreed on 24,000 generated commands varying archive groups,
visibility of conditional libraries, weak and common symbols, versioned
keys, TLS, input order and worker count. This includes 14,249 matching
outputs and 9,751 matching failures with the same diagnostics. An extra
partition of keys into temporary per-shard vectors cost more than it saved.

## One small static ELF object (2026-12-26)

[Kav](https://srcdump.net/shrub/kav/tree/main/item/compile.c.html) pipes
QBE's output into the assembler alongside its runtime, then runs
`ld -static --gc-sections -o OUT OBJECT`. At revision `8bcb95c6d7` its
Fibonacci, hello, args and cat examples give the linker 5,496–16,832
bytes and 25–99 relocations each.

On Linux x86-64, use one worker for an automatically sized, one-shot
static executable with one direct x86-64 ELF relocatable of at most
64 KiB. The regular-file check before reading the header already knows
the length, including after input remapping. Archive members and shared
objects cannot supply this hint. Keep explicit thread limits, plugins,
embedded calls and other output kinds on their existing paths.

Two experiments set the limits.

- A 512 KiB cutoff worked for padding and pointer arrays, but regressed
  symbol-heavy objects by up to 24%. They already lost time at 128 KiB.
  At 64 KiB the serial path helped on all five inputs tested, including
  calls and a chain of functions in separate sections.
- On the two-cache host, serializing alone sped up direct links but
  slowed three complete builds. Timing Kav's call to `ld` showed the
  loss in the forked link. Apply the existing quiet-host placement
  before the fork so parent and child share an L3. Skip placement with
  an inherited jobserver. The fork itself and its completion protocol
  stay unchanged.

Ryzen 9 7950X3D, release, warm inputs, 192 interleaved pairs per
example and CPU set, fresh outputs. On CPUs 0–7, replaying the captured
objects with `BALD_CACHE=0 --no-incremental --no-fork` cut median wall
time by 10.7–11.0% and process CPU time by 52–53%. With all 32 CPUs
available, complete unmodified Kav builds with QBE 1.3, the assembler,
Bald as `ld` and default cache settings improved as follows.

| Median elapsed ms | Before | After |
| --- | ---: | ---: |
| Fibonacci | 5.38 | 5.08 |
| Hello | 8.85 | 8.51 |
| Args | 9.67 | 9.33 |
| Cat | 10.67 | 10.36 |

On one cache, full builds improved by 1.6–3.4%. Outputs matched byte
for byte and ran as expected. A separate GNU Make trial on the full
host linked 24 hello executables with `-j8` in 11.10 → 9.76 ms
(52 pairs, default fork, cache off).

## PE links with one large compiler object (2026-12-26)

Lane's Windows [compile timings](https://lane.trisgram.com/measurements/)
led to a separate test of Bald's PE linker. One large COFF file can
leave two expensive passes on a single worker.

- In the path without preassigned name IDs, the table initially holds
  one entry for each distinct pending input definition. If its size
  equals the number inserted, there are no duplicates. Skip looking
  up every definition again. Still check collected definitions and
  process other events in order.
- COFF symbol emission normally groups 16 objects per job. With at most
  16 objects, at least one table of 65,536 or more records and multiple
  workers, divide the work into runs of 16,384 slots. Extend each run
  over any auxiliary records of its last symbol. The existing ordered
  join preserves claims, diagnostics and string offsets. Edited tables
  lack an auxiliary bitmap and stay whole.
- Reserving for every slot up front increased peak RSS by 26% on a
  million local symbols with `-x`. Reserve for the rest only if at least
  half the first 128 slots (through any auxiliary records) produce rows.

Fresh x86-64 PE links on Linux, Ryzen 9 7950X3D, eight physical cores
on one die, 32 interleaved pairs, warm inputs, `--no-fork`, `--stats`,
`--no-incremental`, `BALD_CACHE=0`, GC and ICF off. Clang 18 at `-O0`
for the MSVC target compiled 100,000 C functions and an entry point.
The independent million-function objects have one text section with a
relative jump in every other function. Median milliseconds through exit:

| Input | Mode | Elapsed | CPU |
| --- | --- | ---: | ---: |
| Clang | LINK | 19.62 → 17.81 | 43.09 → 41.67 |
| Clang | LINK /debug:dwarf | 27.74 → 21.37 | 53.94 → 55.59 |
| Clang | GNU | 26.40 → 20.91 | 54.32 → 56.41 |
| 128-byte globals | LINK | 218.65 → 183.45 | 601.30 → 570.34 |
| 128-byte globals | GNU | 322.45 → 211.31 | 786.35 → 788.74 |
| 16-byte locals | GNU | 76.23 → 58.76 | 148.74 → 177.27 |
| 16-byte locals | GNU -x | 46.77 → 44.78 | 56.47 → 60.12 |

Default LINK mode omits the symbol table and benefits from the first
change alone. On short locals the extra workers traded CPU time for
latency. Executables were byte-identical across the two builds. These
are single-object tests without a PDB, independent of Lane's compiler.

## One large ELF symbol table (2026-12-26)

[Lane's compiler measurements](https://lane.trisgram.com/measurements/)
separate collecting declarations from generating and laying out code.
On 24 threads, the serial collection pass took 98.8 of 230.9 ms for
1,000,010 generated functions at `-O0`. Layout took 12.0 ms. These are
the best in-process times on Windows, excluding the executable write.

The analogous bottleneck in Bald was the first pass of ELF resolution.
Files could run in parallel but a single large file still had one worker
count its names, fault in storage and distribute the occurrences to 16
shards. For an unwrapped table with at least 65,536 globals, count runs
of 16,384 symbols concurrently. Carve each shard into disjoint destinations
in run order. Within a run, the original symbol index still addresses the
file's keys. This keeps first occurrence order and needs no second copy
of the occurrence array. The serial and `--wrap` paths are unchanged.

Independent ELF64 x86-64 test, one object, a million functions, 16 bytes
of string table per name. The entry calls the last function. The full
case alternates PC32 references to the following function and PLT32 calls
to the preceding one. The entry-only case keeps the symbol table and
removes those pairs. All the code is in one live section.

Standalone release linker at `dfa3e0223c` and with this change. Median ms
over 32 balanced warm pairs on Linux ext4, Ryzen 9 7950X3D, CPUs 0–7,
eight workers. Use LLD mode, `--gc-sections -static -e _start`, fresh
outputs, `BALD_CACHE=0 --no-incremental --no-fork --stats`. Process time
includes exit. Both builds produced identical files.

| Functions | Bytes each | Resolve before | After | Process before | After |
| --- | ---: | ---: | ---: | ---: | ---: |
| Global, full | 128 | 32.51 | 27.40 | 128.06 | 123.43 |
| Global, entry only | 128 | 20.00 | 11.45 | 104.14 | 95.39 |
| Global, full | 16 | 32.26 | 27.53 | 100.30 | 95.19 |
| Local, full | 128 | 3.10 | 3.16 | 91.60 | 91.67 |

Section GC preprocessing runs alongside this pass. Its relocation scan
limits the saving on the full case. The large Bevy dylib capture went
from 136.52 to 133.57 ms in resolution and 1,224.46 to 1,224.27 ms
overall. The full-link difference there was within the noise.

### Assigning global values

After resolution, layout still assigned all global values and flags in
one file on a single worker. Reuse the local-symbol run size of 32,768
for files with at least two runs of globals. Give each worker matching
slices of both output arrays. Look up the global ID relative to the
first global, and use the absolute index for section and discard checks.
Keep lazy planning and single-worker links on their existing paths.

Separate 32-pair run with the resolution change on both sides, same
inputs and options as above, release builds without debug information.
The short final run is covered by a link test with local symbols, a TLS
definition and an undefined weak reference.

| Functions | Bytes each | Layout before | After | Process before | After |
| --- | ---: | ---: | ---: | ---: | ---: |
| Global, full | 128 | 27.78 | 21.41 | 132.74 | 125.08 |
| Global, entry only | 128 | 26.18 | 20.05 | 103.26 | 97.65 |
| Global, full | 16 | 26.63 | 20.52 | 101.33 | 96.35 |
| Local, full | 128 | 34.37 | 34.61 | 97.55 | 97.34 |

### Joining runs of local symbols

The workers already computed local values in parallel. One worker then
copied all surviving records and optional input indices into the arena.
In GNU mode, an object without a file symbol could require a second
copy to prepend the file name. Count survivors per run, reserve the
file marker with origin zero when needed and partition both output
slices in input order. Each worker can now copy its own records and
indices directly. A run can be empty after filtering.

Separate 32-pair run with both global changes on each side, same
machine and settings. The input has no file symbol. Times are median
milliseconds. The 128-byte GNU case also went from 499 to 452 MiB of
peak resident memory.

| Functions | Mode | Bytes each | Layout before | After | Process before | After |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Local, full | LLD | 128 | 32.99 | 17.80 | 92.39 | 78.52 |
| Local, full | LLD | 16 | 30.72 | 15.93 | 70.08 | 54.73 |
| Local, full | GNU | 128 | 49.21 | 19.34 | 108.42 | 77.34 |
| Global, full | LLD | 128 | 19.54 | 19.60 | 116.26 | 117.41 |

### Writing local symbols

The output writer usually takes all locals from a file in one job.
When the symbol and string tables together are at least as large as
the preceding file data, divide local units of 65,536 or more entries
into runs of 32,768. Recount each run's name bytes in parallel. Keep
the original units for input ownership and incremental symbol indices.
An all-empty run in a mixed unit could turn section symbols into a
nameless unit and change their string offsets, so skip that split.

Separate 32-pair run with the preceding changes on both sides, a
million local functions in LLD mode, median milliseconds. The extra
parallel work cost 9 to 12 ms of aggregate CPU for the two smallest
function sizes. The other sizes keep the original writer.

| Bytes each | Write before | After | Process before | After |
| ---: | ---: | ---: | ---: | ---: |
| 16 | 17.90 | 9.42 | 55.97 | 47.25 |
| 32 | 20.97 | 12.18 | 59.78 | 51.23 |
| 64 | 24.03 | 24.18 | 63.94 | 63.43 |
| 128 | 33.55 | 33.17 | 78.06 | 77.50 |

Splitting every large unit also adds work while the code writer is
busy. With a tmpfs output, 600,000 locals, 128 bytes per name and
384 bytes per function, that variant took 76.53 ms against 74.24 ms.

### Building GC targets while resolving symbols

GC looks up each referenced global and packs the results in set-bit
order. A file with a million references could hold up resolution even
after sharding the names. For at least 65,536 referenced globals,
split the bitmap at 512-word boundaries. Count the bits in each run
to reserve disjoint slices in the packed table. The bit iterator starts
at zero in each slice, so add the run's first symbol index before the
definition lookup. Empty runs consume no slots.

Separate 40-pair run with the previous changes on both sides, eight
workers, same release settings. Resolution includes the overlapping GC
work. Independent verification was running on the other CPU complex.

| Functions | Bytes each | Resolve before | After | Process before | After |
| --- | ---: | ---: | ---: | ---: | ---: |
| Global, full | 128 | 31.66 | 22.54 | 135.82 | 127.59 |
| Global, full | 16 | 30.14 | 21.38 | 98.29 | 88.90 |
| Global, entry only | 128 | 14.32 | 13.95 | 105.90 | 106.16 |
| Local, full | 128 | 3.52 | 3.52 | 87.01 | 87.89 |

### Reserving space for retained locals

Each 32,768-symbol run builds a vector of records and sometimes a
parallel vector of input indices. If the run emits its 65th record with
at most 64 discarded symbols so far, reserve space for all remaining
inputs in one step. This avoids copying the growing vectors for dense runs.
Runs with very few retained names keep their small allocations.

Separate 40-pair run, eight workers, with all preceding changes including
the code relocation split below on both sides. Median milliseconds and
peak resident MiB, with verification running on the other CPU complex.

| Million locals | Mode | Process before | After | CPU before | After | MiB before | After |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 16 bytes each | LLD | 57.60 | 52.92 | 201.45 | 195.53 | 239 | 233 |
| 128 bytes each | LLD | 89.81 | 83.76 | 375.44 | 363.20 | 452 | 446 |
| 128 bytes each | GNU | 88.84 | 84.14 | 372.98 | 364.09 | 452 | 446 |
| 16 bytes, emit relocations | LLD | 118.13 | 112.14 | 267.08 | 261.44 | 269 | 264 |
| 16 bytes, retain 1 in 1,024 | LLD | 23.93 | 23.83 | 62.26 | 61.55 | 118 | 118 |

The sparse control used `-X` with temporary labels for the other 1,023
names. Retaining one in four, discarding all locals and stripping the
symbol table also gave full-link differences within noise.

## What Pomar hands the linker (2026-12-26)

Pomar's [Linux debug path](https://github.com/bbodi/pomarlang/blob/4eab6c255ac2e79c249c7cdc15560c24ee491575/src/main.c#L2792-L2825)
can reuse the C driver's arguments and launch mold directly. It
[prunes functions and balances code generation](https://github.com/bbodi/pomarlang/blob/4eab6c255ac2e79c249c7cdc15560c24ee491575/src/gen/program.c#L897-L975)
across at most 16 native objects by default. Its
[generator](https://github.com/bbodi/pomarlang/blob/4eab6c255ac2e79c249c7cdc15560c24ee491575/bench/gen.py#L116-L125)
calls a sample of each module. Raising the target from 50,000 to a
million source lines left about 2.6 MiB of generated objects in both
cases. To vary linker work, set `POMAR_KEEP_ALL=1` or change the sampling
step to one.

On the latter 500,000-line case, one worker scanned all 16 generated
objects. The ELF GC pipeline had divided 1,091 inputs into chunks,
including the lazy archive members that needed no work yet. Collect the
eager objects with their original file IDs before distributing the scan.
This keeps archive selection concurrent and leaves the pipeline slots in
link order. Limiting the chunk size for every input also splits up the
idle work in the archives.

Replay the captured Pomar arguments with standalone release `bald-elf`
at `382032aa44` and with this scheduling change. Median ms through process
exit over 32 warm pairs on Linux ext4, Ryzen 9 7950X3D, CPUs 0–7, fresh
output, `BALD_CACHE=0 --no-incremental --no-fork --stats`. Reverse the
order within each successive pair of trials. Check identical output
bytes and compare program output with the mold link before timing.

| Generated lines | Functions | Workers | Extract before | After | Process before | After |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 50,000 | Stock | 4 | 0.23 | 0.23 | 5.025 | 5.023 |
| 500,000 | Call every group | 8 | 4.28 | 1.40 | 35.49 | 32.56 |
| 500,000 | Keep all | 8 | 3.41 | 1.20 | 30.71 | 28.67 |
| 1,000,000 | Keep all | 8 | 6.84 | 2.45 | 57.85 | 53.05 |

The pipeline needs at least eight workers, section GC and enough lazy
archive data. The million-line case traded about 3% more CPU time for
8% less elapsed time. The ordinary four-worker link skips this pipeline.

### Keeping a small compiler link on one cache

Pomar asks for four linker workers on the stock case. On an idle Ryzen 9
7950X3D, those workers can end up on different dies. The automatic route
already tries to keep a small link on the larger L3. A smaller explicit
thread request had skipped that placement.

For one-shot Linux x86-64 ELF links that pass the small dynamic input
estimate, try the same placement before starting the deferred pool.
Keep the requested width. Require 2–8 workers, at least 24 usable CPUs,
at least four usable CPUs per worker and no jobserver. The existing
placement checks require a quiet host and a cache domain with at least
half the allowed CPUs. Probing on a single cache cost 1–2% in trials
with eight cores, with and without SMT.

Median ms through process exit on that host with all 32 CPUs available.
Compare release `bald-elf` at `78c4c004f1` with just this change, four
workers, same fresh-output protocol as above without `--stats`. The C
and C++ cases print a greeting and use the system driver's link arguments.

| Input | Pairs | Elapsed before | After | CPU before | After |
| --- | ---: | ---: | ---: | ---: | ---: |
| Pomar stock 50,000 | 72 | 6.60 | 5.02 | 17.67 | 13.60 |
| Pomar stock 1,000,000 | 72 | 6.63 | 5.01 | 17.82 | 13.66 |
| C | 88 | 4.07 | 3.21 | 9.26 | 7.59 |
| C++ | 88 | 5.05 | 3.87 | 12.09 | 9.50 |
| C with 24 more objects | 88 | 4.29 | 3.37 | 9.90 | 7.97 |

With just CPUs 0–7 available, stock 50,000 took 4.75 and 4.73 ms.
On the full host, across 108 interleaved builds per linker, Pomar's link
phase took 6.40 and 5.65 ms. The full compile went from 49.81 to 49.39 ms,
within the variation between runs.

### Placing the pool before loading mixed inputs

Pomar's [language server](https://github.com/bbodi/pomarlang/blob/4eab6c255ac2e79c249c7cdc15560c24ee491575/tools/lsp/lsp.pmr)
requests four workers. Its debug build generated 937,104 bytes in 12
objects. Nine cached C objects, runtime and startup code brought the
direct inputs to 5,201,224 bytes, above the 4 MiB small-link cutoff.
Some larger links already moved workers to one cache for output. Doing
this before pool creation helps the earlier passes too.

Keep the same CPU and jobserver checks. For the same mix of direct
inputs and dynamic libraries, allow early placement with at most 64
inputs and less than 128 MiB of direct file estimates. Library search
charges still count for sizing. Keep the unpriced tail when sizing
stops early and check only its direct files for placement. This took no
extra probes on the language server and two on the 100k case. There
was no clear gain from extending the limit to cover keep-all 1M.

Same full host and fresh outputs as above. Both builds include the
first placement change. The all-groups cases request eight workers.

| Input | Pairs | Elapsed before | After | CPU before | After |
| --- | ---: | ---: | ---: | ---: | ---: |
| Pomar language server | 72 | 7.64 | 5.80 | 21.33 | 16.60 |
| Pomar stock 50k | 72 | 4.90 | 4.84 | 13.46 | 13.38 |
| All groups 25k | 72 | 7.35 | 5.44 | 35.35 | 25.85 |
| All groups 100k | 72 | 9.86 | 8.71 | 50.16 | 45.61 |
| All groups 500k | 72 | 32.37 | 30.92 | 166.16 | 161.35 |
| SQLite 3.54.1, GCC -O2 -g, four workers | 64 | 9.65 | 8.52 | 20.63 | 18.34 |
| Rust word counter, debug, four workers | 64 | 9.91 | 8.66 | 26.57 | 22.80 |

Across 108 warm language-server builds per linker, the median link
phase took 7.20 and 6.10 ms. The whole build took 20.98 and 19.84 ms.
With just CPUs 0–7 available, the standalone link took 5.54 ms with
either version over 192 pairs. With CPUs 0–15, a physical core per CPU
across both dies, the 25k case took 7.52 and 7.72 ms. That mask misses
the 24-CPU placement cutoff.

### Sixteen CPUs can span two caches

On the same host, CPUs 0–15 are sixteen physical cores across two
dies. CPUs 0–7,16–23 are eight cores with SMT on one die. A fixed
pool of eight workers can share an L3 on either mask. Only the first
needs a placement.

Allow the same small dynamic links to try placement from 16 usable
CPUs. Check the first CPU's shared list before reading the rest of the
cache topology. If the pool needs more than a quarter of the allowed
CPUs, skip the full probe when the first core already shows SMT in the
mask. Where the chosen domain has fewer than two CPUs per worker,
verify that there are enough distinct cores from the sibling lists.
This keeps an eight-worker link on both dies when only four cores
and their siblings are available per die.

Median ms over 96 pairs on CPUs 0–15, same settings as above. Both
versions include the mixed-input change.

| Pomar input | Workers | Elapsed before | After | CPU before | After |
| --- | ---: | ---: | ---: | ---: | ---: |
| Stock 50k | 4 | 6.92 | 5.05 | 18.24 | 13.74 |
| Language server | 4 | 7.94 | 5.85 | 21.80 | 16.72 |
| All groups 25k | 8 | 7.76 | 5.51 | 36.34 | 25.25 |
| All groups 100k | 8 | 10.03 | 8.93 | 48.80 | 43.48 |

Across 108 builds per linker, the language server took 20.94 and
19.93 ms. On CPUs 0–7,16–23 the extra check took the standalone link
from 5.53 to 5.60 ms. The full build took 19.27 and 19.37 ms, within
run-to-run variation. With CPUs 0–7, the link took 5.55 ms either way.

### One large code section

Pomar distributes its functions across objects. As a separate experiment,
combine the 16 generated objects from the million-line keep-all case with
`ld.lld -r` before timing. A single worker now has over two million
relocations to apply to one x86-64 code section.

With at least four workers, split executable sections of at least 64 MiB
and 262,144 relocations into four runs. Require ordered, disjoint PC32,
PLT32 or REX_GOTPCRELX fields throughout. The last kind may also change
the preceding three instruction bytes. Check the preceding field at each
boundary before splitting the output. Fall back for other kinds, edits,
overlap or diagnostic recovery. More workers cost extra CPU, and on a
32 MB section even four slowed a fresh link by 3.6% in an earlier trial.

Median process ms over 48 pairs, eight workers, same settings as above
with the preceding changes on both sides. A reused output is still a full
link. Independent verification ran on the other CPU complex.

| Input | Fresh before | After | Reused before | After |
| --- | ---: | ---: | ---: | ---: |
| Million locals, 128 bytes each | 83.90 | 81.59 | 73.57 | 70.51 |
| Million globals, 128 bytes each | 120.32 | 116.21 | 107.15 | 103.86 |
| Pomar, prelinked | 74.25 | 72.32 | 72.87 | 65.64 |
| Pomar, 16 objects | 58.82 | 59.45 | 49.74 | 49.51 |

For the prelinked object, the fresh-output difference was within noise.
Reusing the output raised aggregate CPU from 228 to 253 ms. The original
16 objects have smaller code sections and stay on the old path.

## What Blood can skip (2026-12-26)

Blood's [native package path](https://github.com/anomalyco/blood/blob/a05f69e84f2c84d981db5900e23710315ae1e5cd/compiler/emit/cc.blood#L582)
hands objects to a linker. Its [x86-64 development publisher](https://github.com/anomalyco/blood/blob/a05f69e84f2c84d981db5900e23710315ae1e5cd/compiler/dev_x64/elf.blood#L1-L14)
can lay out a self-contained executable directly. The compiler controls
the identities and calling conventions of the units it gives the
[JIT](https://github.com/anomalyco/blood/blob/a05f69e84f2c84d981db5900e23710315ae1e5cd/compiler/dev_x64/relocate.blood#L55-L118).
An address taken for a function goes through a stable entry. Growing the
body can leave that entry in place and redirect its slot.

Bald already has pinned ELF entries and Mach-O thunks. A general object
can also hold a reference into the middle of a function. Moving its body
behind a stub needs proof about those references, so keep the existing
eligibility checks.

The [arm64 signing path](https://github.com/anomalyco/blood/blob/a05f69e84f2c84d981db5900e23710315ae1e5cd/compiler/dev_arm64/patch_io.blood#L19-L78)
groups edits by page, compares final bytes, and writes adjacent changed
hashes together. Bald already tracked changed pages. The extra saving was
to carry that information through publication of the CodeDirectory. For
placement records and Wasm snapshots the corresponding saving comes
from keeping the checksum state for bytes the edit leaves unchanged.

### Combined edit timings

Hold unrelated changes fixed at `a21257ba5e`. For the baseline, undo the
source and manifest changes of `a83756146d`, `2eb17bcdb7`, `b01011481b`,
`3080b4ab02`, `13d03936a7`, `25d7305f10`, `8ae449457a` and `5f220ff1e8`.
For the other build, keep those changes and add `339e6b7809`,
`ba63c77088` and, for Wasm, the bulk-memory scan below. Build each
standalone linker separately in release mode. Alternate binaries at the
same paths and reverse the order of the initial links for the second half.

Median ms over 32 warm pairs on Linux, Ryzen 9 7950X3D, CPUs 0–7, eight
workers, `--incremental --stats --no-fork` and refusal spacing disabled.
Foreground ends at the linker's last reported total. Process time runs
through exit, including deferred cache writes. Alternate a function's
size in ELF, add a second call on Mach-O, and change a call argument from
x to x+x on Wasm. Each successive edit undoes the preceding one.

| Capture | Foreground before | After | Process before | After |
| --- | ---: | ---: | ---: | ---: |
| ELF Bevy dylib | 292.24 | 160.61 | 325.13 | 195.07 |
| ELF rustc-driver | 23.37 | 21.66 | 29.61 | 27.67 |
| ELF Zed debug | 87.60 | 87.42 | 115.54 | 115.72 |
| ELF Mold debug | 8.67 | 8.65 | 11.31 | 11.29 |
| Mach-O rust-analyzer debug | 27.97 | 22.16 | 73.29 | 59.90 |
| Mach-O rust-analyzer release | 8.96 | 8.36 | 24.25 | 22.50 |
| Mach-O ripgrep | 3.70 | 3.41 | 8.85 | 8.04 |
| Wasm ty debug | 48.48 | 23.15 | 68.40 | 42.69 |
| Wasm Ruff debug | 24.03 | 11.66 | 36.26 | 24.15 |
| Wasm ty release | 15.16 | 10.01 | 18.36 | 12.93 |

Median peak resident memory rose by 13 MiB on Bevy and fell by 22 MiB
on debug rust-analyzer and 64 MiB on debug ty. The gain for a simple
Wasm immediate edit came chiefly from overlapping work. On Ruff that
edit took 23.92 → 18.94 ms through exit while median CPU time rose
from 91.53 to 93.33 ms. Separate runs below isolate each change.

With one worker over 24 pairs, Bevy took 536.51 → 420.76 ms and debug
rust-analyzer 123.05 → 100.89 ms through exit. Single-worker Wasm timings
on separate files varied too much for that comparison. On a ty immediate
edit the first 12 pairs gave 96.19 → 71.71 ms. Seeding the files in the
other order gave 76.35 → 97.00 ms. Use the same-file trials below to
compare the Wasm readers.

For the ELF `rust-analyzer-2026-12` series, both builds patched 8 edits,
re-placed objects on 40 and linked in full on 52. All 808 program checks
agreed. Across the initial build and the 100 edits, all 101 incremental
images matched their baseline counterparts byte for byte, as did all
101 full links. The median paired time difference was 1%, within noise.

## Scanning Wasm code for bulk-memory instructions (2026-12-26)

With the earlier changes through `ba63c77088`, full Wasm links took
0.5–1.0% longer over 64 pairs. The time was in `wasm-resolution`. The
parser's byte-by-byte search for `fc 08` and `fc 09` took more cycles.
The same 101 bytes of machine code lay at different addresses in the
two binaries. Search for `fc` with `memchr` and inspect just those hits.

The [subopcode can use a padded integer](https://webassembly.github.io/spec/core/binary/values.html#integers).
The old check missed padded `memory.init` and `data.drop` on active
segments. Both produced modules that Node rejected after the link.
Confirm padded candidates with the instruction decoder in that function
first. Matching bytes occur in relocation fields too, and triggering
the whole-object check on every such hit slowed release ty by 5%.

Keep the original single-byte triggers even for matches inside an
immediate. Filtering those too saved another 7 ms on release ty but
let a missing `ref.func` relocation pass in the same or another function.

Median process time in ms over 32 pairs with `--no-incremental` and
`BALD_CACHE=0`, same host, CPUs and worker count as above. The first
pair of columns isolates this scan on `b69e4a8172`. The second compares
the builds from the combined edit timings. Full links of ELF ripgrep
and Mold and Mach-O rust-analyzer (both profiles) stayed within noise.

| Wasm capture | Scan before | After | All changes before | After |
| --- | ---: | ---: | ---: | ---: |
| ty debug | 338.95 | 333.36 | 337.11 | 332.82 |
| Ruff debug | 193.52 | 190.81 | 192.62 | 190.82 |
| ty release | 109.31 | 107.19 | 109.16 | 106.64 |

## Sharing decoded ELF symbol tables across checks (2026-12-26)

A one-object edit to the Bevy dylib decoded the same 807,759 dynamic
symbols six times. Keep the decoded table on the immutable image alongside
the regular symbol table. The two tables can disagree, including on whether
a section index can be read. Cache their results separately. An edit that
never needs one pays no decoding cost for it.

Repeat the Bevy experiment below with both builds using the faster
export checks. Alternate separate release binaries at the same
paths, reversing which build seeds its files first in the second run.
With eight workers over 32 pairs, Bevy's median foreground time fell
from 164.83 to 160.27 ms and process time from 198.01 to 193.58 ms.
Median CPU time fell from 829 to 788 ms. Keeping the decoded table live
raised median peak resident memory from 1,465 to 1,475 MiB. With one
worker over 24 pairs, process time went from 418.01 to 415.29 ms and
memory from 1,424 to 1,449 MiB.

In the 100 edits of `rust-analyzer-2026-12`, before and after the
export checks below, both builds patched 8, re-placed 40 and linked 52
from scratch. All highlight and parse outputs agreed. This executable
does not exercise the large version script. Using only the first 16 or
32 bytes for symbol fingerprints in a separate experiment sped up
building some tables, but common Rust prefixes cost more in extra exact
comparisons over the first 30 edits. Keep the whole-name fingerprint.

## Checking ELF exports during re-placement (2026-12-26)

The Bevy dylib's version script lists 806,601 global names. Checking
`--no-undefined-version` for one changed object looked up the version
owning every name. A previous patch already kept the object's defined
names, including definitions absent from the image. Ask the script about
those spellings directly. For objects still described by the initial
cache, compare literal globals against the cached lengths and both name
hashes. The separate visibility check now skips undefined symbols and
default-visibility exports before reading their names from `.dynstr`.

Alternate a live C function between 38 and 7 bytes in x86-64 captures.
Median ms over 24 pairs on the same files, Linux on a Ryzen 9 7950X3D,
CPUs 0–7, eight workers, `--incremental --stats --no-fork`, with
timing-based refusal spacing disabled. Every measured edit re-placed
one object. Process time includes teardown.

| Capture | Scan before | After | Foreground before | After | Process before | After |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Bevy dylib | 203.41 | 75.69 | 295.02 | 166.41 | 333.46 | 204.52 |
| rustc-driver | 7.95 | 6.58 | 22.12 | 20.47 | 27.63 | 26.30 |
| Zed debug | 28.34 | 28.22 | 88.74 | 88.83 | 119.97 | 119.70 |
| Mold debug | 1.92 | 1.90 | 8.54 | 8.52 | 11.17 | 11.15 |

In a separate four-way run the Bevy scan took 203 ms before, 154 ms
with only the visibility change, 131 ms with only the script change
and 76 ms with both. Zed and Mold had no version script.

## Reusing Mach-O link-edit data (2026-12-26)

The second-call edit below replaced four records in a 1,038,458-entry
debug rust-analyzer symbol table. The other records kept their indices
and all four replacements and the undefined symbols encoded to their old
bytes. In that case borrow the previous 16,615,328 bytes. Skip the overlay
write only if they are mapped at the destination and no earlier write
touched those pages. Moving a run or changing an entry still builds a
new table.

The existing local-symbol scan visits every `N_SO`, so it can also find
the following `N_OSO` paths. Read those from the old strings in parallel
and apply renames in symbol order. While that runs, merge the changed
objects' function starts into the old delta stream, sorting only the
additions. Keep checking each old address against the freed ranges.

On the same Linux host and files, alternating 36 pairs with eight workers,
median times in ms for `patch-linkedit` and the foreground link.

| arm64 capture | Link-edit before | After | Foreground before | After |
| --- | ---: | ---: | ---: | ---: |
| Debug rust-analyzer | 5.78 | 3.07 | 25.39 | 22.34 |
| Release rust-analyzer | 0.839 | 0.609 | 7.27 | 7.12 |
| ripgrep | 0.381 | 0.222 | 3.24 | 3.09 |

With one worker the debug link-edit phase went from 17.06 to 12.40 ms.
An edit that needs no new link-edit data already skips this work.

## Small edits to Mach-O unwind information (2026-12-26)

The second-call edit below removed three of 308,576 entries in the
debug rust-analyzer image's regular unwind table. Decode an entire page
of pairs at a time after the last language-specific data area (LSDA).
For sparse additions, work backwards through the sorted additions and
move each intervening run within the old vector. A kept entry still
precedes every addition with an equal key. The linear merge remains for
more than one addition per 32 kept entries. Clear the unused space in
the overlay directly to avoid growing a finished table just for padding.

On the same Linux host, alternate both implementations on the same files
for 36 pairs with eight workers. Median times in ms for the body phase
that includes unwind information, and for the foreground link.

| arm64 capture | Body before | After | Foreground before | After |
| --- | ---: | ---: | ---: | ---: |
| Debug rust-analyzer | 4.52 | 3.26 | 26.90 | 25.44 |
| Release rust-analyzer | 1.60 | 1.41 | 7.70 | 7.32 |
| ripgrep | 0.317 | 0.281 | 3.34 | 3.29 |

With one worker the debug body phase went from 4.53 to 3.26 ms.
An edit that already skips the unwind table gets no benefit here.

## Reading the prefix of Wasm CODE in windows (2026-12-26)

For the call argument edit below, debug ty has 98,713 bodies in 53 MB of
CODE. The edit is near the end. Walk the unchanged length prefixes with
a 128 KiB buffer, skipping over bodies that extend past it, and keep only
the suffix to rewrite. The count, canonical lengths, edited boundaries
and final CODE extent are still checked. Reserve space for the new file
records from the previous snapshot's payload size less its retained bytes.

Same files and method as below, eight workers, with the offset table
improvements on both sides. Take medians over 32 pairs for process time
and six separate pairs with GNU time for peak resident memory.

| Wasm capture | Before (ms) | After (ms) | Before (MiB) | After (MiB) |
| --- | ---: | ---: | ---: | ---: |
| Debug ty | 47.23 | 42.42 | 251 | 186 |
| Debug Ruff | 24.21 | 21.93 | 120 | 102 |
| Release ty | 16.30 | 12.38 | 102 | 53 |

With one worker the respective process times went from 96.83 to 91.78,
55.19 to 51.50 and 17.00 to 13.28 ms. An edit near the beginning can
still need almost all of CODE. An immediate edit that fits in place
already bypasses this walk.

## Checking Wasm offsets with one worker (2026-12-26)

With one worker, the checksum and validation each read the entire 115 MB
debug ty offset table. For tables of at least 4,096 rows, hash consecutive
160 KiB chunks in file order and validate each while it is still in cache.
Check the ordering of body addresses across chunk boundaries too. A missing
field must have the maximum address, so after validation its encoded address
can go straight into the minimum. Keep the parallel passes below with two
or more workers.

Median ms over 48 balanced rounds on the same files, with the windowed
CODE reader and the streaming checksum on both sides. A third arm used
the snapshot reader from before `3080b4ab02`. Its immediate edit took
92.76 ms on ty and 42.98 ms on Ruff through process exit. Chunking
recovered the small loss reported in the next entry.

| Debug Wasm capture and edit | Foreground before | After | Process before | After |
| --- | ---: | ---: | ---: | ---: |
| ty, change an immediate | 21.93 | 20.05 | 93.59 | 90.89 |
| Ruff, change an immediate | 9.90 | 9.56 | 43.28 | 42.55 |
| ty, change a call argument | 33.51 | 31.23 | 104.78 | 101.71 |
| Ruff, change a call argument | 15.13 | 14.51 | 50.93 | 49.15 |

## Checking the Wasm offset table once per patch (2026-12-26)

Debug ty has 2,885,545 function offset records in a 130,898,244-byte
patch snapshot. Hash that snapshot while decoding the file records and
checking the offset table. Walk the table backwards so the decoder and
the checksum start at opposite ends of the mapping. Record the lowest
field address during validation. When all fields follow CODE, a tail edit
can now establish that none overlaps it without a second scan.

Keep the streaming checksum at the end of the table with the snapshot.
Verify the old suffix on a copy of that state. When replacing only the
file records, resume from there instead of hashing the 115 MB table
again. The checksum on disk stays the same as for a fresh encoding.

Median warm process times in ms for 24 pairs on the Linux host and flags
in the XXH3 entry below, with SIMD dispatch enabled on both sides. A
temporary build selected each implementation in turn on the same files,
balancing both directions of each edit. Separate runs of the very same
binary on different copies varied by over 25% with one worker.

| Edit | Workers | Debug ty before | After | Debug Ruff before | After |
| --- | ---: | ---: | ---: | ---: | ---: |
| Change a call argument from x to x+x | 8 | 68.44 | 53.96 | 32.63 | 25.93 |
| Change an immediate | 8 | 43.78 | 36.81 | 22.37 | 18.47 |
| Change the call argument | 1 | 119.11 | 113.31 | 57.99 | 55.00 |
| Change an immediate | 1 | 92.56 | 93.58 | 43.06 | 43.68 |

With one worker the immediate edit pays for collecting the minimum but
needs neither the bound nor a replacement checksum. With eight workers
the improvement is mainly in elapsed time. Eagerly populating the mapping
slowed Ruff. Interleaving the checksum and validation in one worker in
blocks of 4,096 records gave up much of the benefit on eight workers.

## Writing changed Mach-O signature slots (2026-12-26)

For the second-call edit below, count bytes returned by `pwrite64` and
`pwritev` on the staged executable only. The debug rust-analyzer patch
changed four 4 KiB pages. It used to write an additional 1,469,210 bytes
for the signature. When the CodeDirectory slots stay at their old offsets,
write the 122-byte header and four 32-byte hashes, grouping neighbours as
in [Blood](https://github.com/anomalyco/blood/blob/a05f69e84f2c84d981db5900e23710315ae1e5cd/compiler/dev_arm64/patch_io.blood).
Clip the last body page before those writes. Keep the whole signature
write for moved tables and fragmented edits.

| arm64 capture | Bytes written before | After | Signing ms before | After |
| --- | ---: | ---: | ---: | ---: |
| Debug rust-analyzer | 1,485,594 | 16,634 | 0.976 | 0.868 |
| Release rust-analyzer | 482,458 | 12,506 | 0.329 | 0.303 |
| ripgrep | 74,106 | 8,378 | 0.068 | 0.065 |

Time separately from tracing, 52 warm pairs with eight workers on the
same Linux host and settings as below. The wall-time effect was small
and varied across runs. Bald still hashes the entire slot array to
derive the UUID. The plain patcher already wrote changed slots and can
now compare just those it recomputed without copying the entire array.

## Reusing Mach-O placement checks during an edit (2026-12-26)

[Blood's arm64 development linker](https://github.com/anomalyco/blood/blob/a05f69e84f2c84d981db5900e23710315ae1e5cd/compiler/dev_arm64/patch_io.blood)
tracks changed pages through code signing. The same idea works on Bald's
placement file. Keep the parsed tables and the verified 4 MiB chunk hashes
with the locked read-only mapping until the deferred save. Rehash every
chunk that a field write intersects. A newly opened file still goes through
full checksum, table and UTF-8 validation.

Add a second call to a live C function in a debug rust-analyzer arm64
capture, then undo it. Alternate separate release builds of `bald-macho`
on Linux x86-64, a Ryzen 9 7950X3D pinned to CPUs 0–7, with
`--incremental --no-fork`. Median warm process times in ms include the
deferred save of the 124 MB placement file.

| Workers | Pairs | Stats | Before | After |
| ---: | ---: | --- | ---: | ---: |
| 1 | 26 | on | 125.81 | 114.98 |
| 4 | 20 | off | 73.65 | 66.36 |
| 8 | 40 | on | 71.67 | 67.42 |

Eight-worker wall time was noisy. Median CPU time fell from 282.62 to
252.58 ms and foreground time was flat at 27.4 ms. This saves work after
the image is published. UUID-only edits already reused the chunk hashes.

## Standalone linkers and XXH3 dispatch (2026-12-26)

Build each linker separately with `cargo build --release -p bald-<format>`
on Linux x86-64. The combined binary and PE already enabled the `std`
feature of `twox-hash` through other dependencies. Selecting it explicitly
lets the standalone linkers use runtime SIMD dispatch on large inputs too.
The hash and cache formats stay the same.

Median warm process times in ms on a Ryzen 9 7950X3D, CPUs 0–7, eight
workers, `--incremental --stats --no-fork`. Alternate the builds in pairs
at the same paths after four warm-ups. In the Wasm captures, change a
live C function's call argument from x to x+x. In each ELF capture,
touch a copy of the largest input without changing its bytes.

| Workload | Pairs | Before | After |
| --- | ---: | ---: | ---: |
| Wasm debug ty | 32 | 77.23 | 70.18 |
| Wasm debug Ruff | 32 | 38.02 | 34.29 |
| Wasm release ty | 32 | 19.13 | 18.46 |
| ELF debug Mold | 52 | 4.93 | 4.11 |
| ELF ripgrep | 52 | 2.91 | 2.85 |

Tiny ELF immediate edits were within 1%. Cold Mold and Mach-O rust-analyzer
links showed no consistent wall-time gain.

## Incremental Mach-O, PE and Wasm edits on Linux (2026-12-26)

These are individual before/after experiments. Times are median milliseconds
per warm linker process on a Ryzen 9 7950X3D, pinned to CPUs 0–7 with eight
threads, plain release builds, incremental mode, `--stats` and `--no-fork`.
Alternate the two versions of one input at the same path and time only the
link. The measurements include the work that would usually run after a fork.

| Change under test | Workload | Before | After |
| --- | --- | ---: | ---: |
| Reuse Mach-O name and reference tables (`815a69e9cf`) | Debug rust-analyzer, add a second call in a live C function | 255 | 91 |
| Keep PE patches beside duplicate archive member names (`4611e70f5e`) | MinGW Clang, change an immediate in cc1as_main.cpp.obj | 4,379 | 206 |
| Keep Wasm CODE in place (`8d837a5870`) | Debug ty, move a call within a live C function's slot | 749 | 47 |
| Append PDB symbols from retained pages | MinGW Clang with PDB, change one object immediate | 443 | 330 |
| Append PDB symbols from retained pages | MinGW LLD with PDB, change one object immediate | 164 | 134 |

The duplicate-name case previously did a full link every time. Recording
the initial patch state costs extra. An archive with ambiguous selected
members stays pinned, so changing that archive can still require a full link.

For the PDB rows, alternate both linkers for nine pairs after two warm-ups.
Keeping the 794 MiB Clang symbol stream in its MSF pages reduced median
peak RSS from 1,551 to 1,239 MiB over three edits. The hash still has to
identify exactly one procedure reference at each unchanged offset. Moving
a reference, reindexing or changing a module's list of globals can still
require gathering the stream. When comparing PDB bytes, use the same path
for both linker binaries too. The linker module records that path.

## Reading sparse ELF section names in archives (2026-12-21 and 2026-12-22)

Large section-name tables can also hold symbol names. Scanning all
tables of at least 4 KiB from the Zed debug archives once reads
1.13 GB for 6.1 million section headers. Looking for both `.gnu` and
`.llvm` takes two passes. On x86-64 Linux hosts with the hybrid CPU
sets identified by `bald-pool-topology`, a table averaging at least
128 bytes per section uses direct prefix reads with prefetches 16
headers ahead. Other large tables keep both searches.
An out-of-range hint is skipped. Validation and classification still
run in header order, including names that share a suffix.

To isolate archive scanning, link an x86-64 Linux `_start` that just
exits zero with all explicit `.a` and `.rlib` inputs from each capture
in their original order. Use `-static --gc-sections -e _start --threads=4`.
No member needs to be selected. The i9-13900HX ran plain releases at
`fa04d9e051` with fresh ext4 outputs, scorecard layout, cache disabled
and performance mode on AC. After an exploratory run, the comparison
used 20 balanced pairs of blocks of 2, 3 and 8 links per build
respectively. Times are foreground means.
Changes use paired geometric means. Package energy through descendant
exit includes background activity.

| Archives | Wall ms | Wall change | Through exit | CPU time | Package energy |
| --- | ---: | ---: | ---: | ---: | ---: |
| Zed debug | 154.4 → 142.6 | −7.7% | −7.5% | −7.1% | −5.4% |
| Bevy dylib | 77.0 → 72.9 | −5.4% | −3.8% | −4.3% | −1.9% |
| rustc-driver | 20.3 → 18.8 | −7.1% | −6.2% | −6.8% | −9.1% |

All except Bevy energy cleared the 1% margin after Holm correction
at 5% across both directions of these 12 comparisons. The gains are
specific to scanning. In 12 balanced pairs of full links at automatic
width the wall changes were −0.1%, +0.3% and −0.3% respectively, all
inconclusive. The synthetic archive-scan link was also inconclusive.
All 20 scorecard outputs, the synthetic output and three scan outputs
were byte-identical at four workers.

### Second CPU and host selection

A Ryzen 9 7950X3D running Linux 6.8 on ext4 gave the opposite result
for plain releases at `166a9565ae` and `3e2e60254d`. With
the same input order, four workers and 20 balanced block pairs, the
direct reads increased foreground time by 11.5% for Zed, 17.6% for
Bevy and 4.9% for rustc-driver. CPU time rose 13.1%, 12.7% and 4.2%.
All six increases cleared 1% after Holm correction across both
directions of 28 comparisons, including full links and the synthetic
archive scan. Full links at automatic width showed no clear change.

In 18 rounds rotating nine builds, distances of 8 or 32 headers,
no hint, and cutoffs of 64 or 256 bytes per header all cost more
CPU time on both Zed and Bevy. The two sequential searches also warm
shared symbol names. Prefetching those names eight symbols ahead as
well still cost 3.5% more CPU time on Bevy.

Keep the direct walk on the hybrid host class measured above. The
Ryzen retains the searches. Repeating the paired comparison against
`e3e8f45b9a` with that restriction gave the following changes. The
synthetic link used automatic width. Intervals are individual 95%
Student intervals on paired log ratios.

| Input | Foreground time | CPU time |
| --- | ---: | ---: |
| Zed archives | -6.1% [-13.2%, +1.5%] | +0.1% |
| Bevy archives | +1.1% [-2.4%, +4.8%] | +0.4% |
| rustc archives | -0.1% [-0.6%, +0.4%] | -0.3% |
| Synthetic archive scan | +2.0% [-0.4%, +4.4%] | +1.4% |

In separate 40-pair Zed trials confined to each cache domain, CPU
time changed by +0.2% on the 96 MiB group and +0.3% on the 32 MiB group.
Wall time changed by +1.3% and +1.9% respectively. Both intervals
included zero and still allowed a small slowdown.
Repeating the synthetic link for 60 pairs of two links per build
gave +0.04% wall time at automatic width and -0.17% at four workers.
All 24 four-worker comparisons produced identical bytes and passed
their execution or load checks.

## Relocation and output copying

### Preparing fresh ELF outputs on hybrid CPUs with small ext4 pages (2026-12-21)

On the Core i9-13900HX with Linux 6.14, writers faulting a fresh
shared mapping together spent much of their time in the kernel.
Start the existing preparation helpers during input processing for
estimates from 256 MiB to below 1 GiB, with 8–32 link workers, no
section GC and no stripping. Keep the reservation-only path on
large-folio ext4 and other filesystems. Existing outputs, the heavy
head exception and larger estimates retain their previous policies.

In separate diagnostics, write-phase faults went from 48,273 to
7,218 on a Clang program and 179,217 to 137,016 on Mold debug.
Preparation moves some faults earlier. In an exploratory build,
forcing preparation on Mold with four workers added 4.5% elapsed
time and with one worker added 37%. Shortening idle searches instead
did not reliably improve elapsed time or package energy.

Plain release builds at `6b02775f1e` with and without the change,
fresh ext4 outputs on AC in performance mode. The Clang program links
the installed LLVM 18 static libraries and Clang archives in a group,
initializes the LLVM targets and compiles a C++ function to LLVM IR.
Mold uses the scorecard capture. Each row used 12 order-balanced pairs
of two links per arm after warmup, except one link per arm at four
workers and 10 pairs for the default layout with a fresh private cache.
The other rows used the scorecard layout with caching disabled.
Milliseconds are foreground means. Changes are paired geometric means.
Package energy through descendant exit includes unrelated activity.

| Input | Wall ms | Wall change | Through exit | Package joules change |
| --- | ---: | ---: | ---: | ---: |
| Clang, auto | 81.9 → 73.3 | −10.4% | −10.9% | −9.8% |
| Mold debug, auto | 176.6 → 167.4 | −5.2% | −4.5% | −3.8% |
| Mold debug, eight workers | 181.5 → 164.9 | −9.2% | −8.8% | −7.1% |
| Mold debug, four workers | 217.5 → 214.0 | −1.6% | −1.9% | +1.6% |
| Mold debug, defaults | 174.2 → 166.5 | −4.4% | −4.1% | −3.7% |

Clang and eight-worker Mold cleared the 1% margin on all three
metrics after Holm correction at 5% across both directions of the 15
comparisons. Only package energy cleared it for Mold with defaults.
Ten separate output comparisons matched byte for byte, including
stripped and GC links. The laptop was the only eligible host measured.

On 2026-12-22 a Ryzen 9 7950X3D with Linux 6.8 and ext4 provided
a non-hybrid control. With plain releases at `166a9565ae` and
`2ce8340524`, no foreground change cleared the 1% margin after
Holm correction across both directions of 32 comparisons. These
covered foreground and completion time, CPU time and package energy
for Clang and Mold at automatic width, four and eight workers and two
simultaneous automatic links. Each case used 12 balanced pairs.

For diagnosis, bypass just the hybrid-host check in
`start_layout_prepopulate` in both builds. At automatic width the
earlier preparation cut single-link Mold time by 9.1%. With two
simultaneous links, a separate 24-pair repeat cut Mold time by 4.6%
but increased Clang time by 4.9% (individual 95% interval +3.1% to
+6.6%) and package energy by 5.6%. The Ryzen still uses its own
worker placement. Check simultaneous links on another hybrid CPU
with small ext4 pages and on a large-folio ext4 control before
drawing conclusions about that hardware.

### Section names in partial links (2026-12-21)

In an ELF `-r` link the relocation section already contains the target's
name as a suffix. Emit the appropriate `.rel`, `.rela` or `.crel` prefix,
then record the target's `sh_name` just before appending its name. This
needs one pass and one array of offset pairs. Omit the synthetic
`.note.GNU-stack` and `.group` strings when their headers are absent.

On the same inputs as the file alignment check below, the 13,358 changed
files saved a further 4,175,224 bytes, including 3,038,112 across 10,000
unstripped modules. Both embedded purgatory objects shrank by 48 bytes.
All section names resolved identically. Outside the section name tables,
only header fields, padding and build IDs changed.

The Gentoo v6 replay covered another 2,926 partial links and saved
1,521,440 bytes. GRUB consumed all 301 relinked i386 modules. In a
separate extended-index test with 32,783 relocated sections, the two
offsets for each pair shared 46 bytes of name data. GNU ld 2.44 and
LLD 23 each produced byte-identical second-stage objects from the old
and new outputs in both linker modes on i386, x86-64 and x32.

### File alignment in GNU partial links (2026-12-21)

Linux embeds the relocatable `arch/x86/purgatory/purgatory.ro` in the
kernel for kexec. Its `.data` requires page alignment at its eventual
load address. Carry that requirement in `sh_addralign`. GNU ld 2.44 and
Gentoo's 2.47 cap section file alignment in `-r` output at eight bytes
for ELF64 and four for ELF32, including x32. This also applies to raw
debug sections when other sections are compressed. Use the same rule
in both layout passes. LLD 23 and GNU ld 2.42 used full alignment in
the file. Keep full alignment in LLD mode.

On the Gentoo 6.18.67 and Vanilla 7.3.9 captures, the embedded objects
shrank from 20,192 to 17,552 bytes and from 20,136 to 17,488 bytes.
The 10,000 unstripped modules together saved another 590,144 bytes.
Across 13,471 links on identical inputs the only byte changes were
file offsets, padding and build IDs. The module checks also compared
allocated contents, symbols and 21,394,333 relocations against GNU ld.

### Initialized ELF relocation tables (Ryzen 9 7950X3D, 2026-12-21)

With `--emit-relocs`, 64 objects of 8,192 data relocations each leave
a 12 MiB table. Zeroing it on the caller before parallel writes caused
over 3,000 minor page faults on that thread in a separate profile.
At 24, 48 and 96 MiB the same synthetic case caused at most 25 faults
in the zeroing step. Large mimalloc allocations can use fresh zero
pages, but the result depends on the allocations that precede them.

Compared release builds on `b6b18378cf` with the other changes in
PR #68 held constant. Used the uninitialized writer as the control,
four workers on CPUs 2–5, fresh ext4 outputs, no fork and no cache.
After two warmups per build, balanced ABBA and BAAB blocks gave the
following wall times. Changes are geometric means with individual 95%
Student intervals on paired log ratios. Every output matched.

| Initialization | Blocks | Wall time change |
| --- | ---: | ---: |
| One zeroed allocation | 96 | +26.82% [+25.11%, +28.56%] |
| Same, binary paths exchanged | 64 | +24.63% [+22.42%, +26.87%] |
| Parallel initialization prototype | 32 | +0.49% [−1.93%, +2.97%] |

A separate parallel pass still cost 6.74% on 64 objects with
unrestricted CPU affinity. For tables from 256 KiB to just under 32 MiB on
64-bit GNU/Linux, use the per-file counts already needed to split
the output slices. If one file contributes over half the records
and multiple workers are available, initialize a reserved vector in
parallel to distribute page faults. Otherwise let the writers fault in
their own zeroed pages from an anonymous mapping. Fall back to the
allocator if mapping fails.
For other platforms and sizes request a zeroed allocation directly.
Every path checks the byte count and supplies initialized records.

Compared the complete revision against `bc49d94d48` with 48 blocks
per case, four workers and the same output checks. Placement matters,
especially when one input owns the table.

| Inputs | CPUs 2–5 | Unrestricted affinity |
| --- | ---: | ---: |
| 64 objects | −1.84% [−3.87%, +0.23%] | +0.53% [−0.38%, +1.44%] |
| 128 Clang debug objects | +0.33% [−0.77%, +1.44%] | −0.64% [−1.65%, +0.38%] |
| One object | −6.34% [−7.59%, −5.06%] | +2.47% [+1.20%, +3.75%] |

Large application links exposed the cost of stopping at 16 MiB.
Blender release has a 25 MiB debug info relocation table. Godot
debug has four tables of 22–28 MiB. Sampling every 37th minor page
fault without forking, the 16 MiB limit gave 390 samples in memset
on Blender and 1,261 on Godot. Raising the limit to 32 MiB reduced
these to 189 and 573, close to the original writer's 209 and 558.

With automatic worker counts and `--emit-relocs`, compared each
limit against the uninitialized writer on `bc49d94d48`, holding the
other changes in PR #68 constant. Each comparison used two warmups
per build and 16 pairs. Both builds produced identical files.

| Input | 16 MiB limit | 32 MiB limit |
| --- | ---: | ---: |
| Blender release | +3.96% [+3.01%, +4.91%] | −0.64% [−1.14%, −0.14%] |
| Godot debug | +1.76% [+1.00%, +2.53%] | −0.75% [−1.75%, +0.27%] |

### Initializing merge results (Ryzen 9 7950X3D, 2026-12-22)

Mold debug took 5.3 ms longer with retained relocations on the checked
linker than on `98c6e7d3d4`. Changing just the relocation writer had
little effect. In 24 paired ordinary links, resolution took an extra
5.6 ms on average. Sampling every 37th minor fault located 104 samples
in `memset` under `record_and_dedup` on the checked build.

The merge pass initializes the atomic results before sharding. Split
this work across the pool on 64-bit GNU Linux for arrays from 1 MiB
up to the 32 MiB allocator cutoff. Keep the zeroed allocation for small
arrays, larger arrays and single-worker runs. With two warmups and 16
pairs, changing just this initialization reduced the retained Mold link
from 207.45 ms to 202.82 ms (−2.23% [−3.11%, −1.34%]). Output matched
byte for byte, including all 6,119,240 retained records.

### Retaining relocations from many ELF objects (i9-14900K, 2026-12-21)

Clang debug with `--emit-relocs` kept 210,308,981 records. In four
instrumented pairs on an earlier build, planning took 909 ms and
copying the per-file buffers into the final tables took 1,785 ms.
Parallel copies reduced the latter to 234 ms but still moved 4.70 GiB
an extra time.

Count over contiguous file ranges. Check results in input order to
preserve the first lazy CREL error. Bound parallel mark arrays to 1 MiB.
LLD keeps sections with inputs even when empty, so without a script
skip marking a file's local references if all possible targets already
stay. For rebuilt unwind records check the previous record and its
successor before repeating a binary search. Offsets may go backwards.

Count surviving records per file after placement, then fill disjoint
slices of the final tables in file order. The original implementation
checked each slice before assuming initialization. Zeroing these buffers
first cost 35 ms on Mold debug and 26 ms on Clang release in a separate
experiment. The initialized writer above keeps the short-write checks
and distributes page faults for intermediate sizes.

These were warm-input links on Linux ext4 with a fresh output and an
empty private cache. Both plain release binaries used `cc4c9c4ec1`.
The baseline already reserves room for trailing records. Direct
placement replaces those temporary buffers. Both builds distribute
large output copies and preserve parallel runs inside independent
x86-64 input tables.

Each cell shows median return times in milliseconds and the geometric
mean change over 14 balanced pairs. Every link retained relocations.
The second column keeps the capture's debug settings and the third
adds `--strip-debug`.

| Capture | As captured | Strip debug |
|---|---:|---:|
| Clang release | 182 → 115 (-36.9%) | — |
| Mold debug | 245 → 176 (-28.4%) | — |
| Godot debug | 1,269 → 701 (-44.8%) | — |
| Blender debug | 2,896 → 1,553 (-46.2%) | 830 → 512 (-37.7%) |
| Clang debug | 5,497 → 2,662 (-51.3%) | 921 → 452 (-50.7%) |
| PyTorch debug | 3,030 → 1,459 (-51.8%) | 951 → 472 (-50.3%) |
| Firefox debug | 3,304 → 1,411 (-57.4%) | 1,697 → 766 (-54.7%) |
| ClickHouse debug | 3,435 → 2,028 (-40.8%) | 1,262 → 793 (-36.2%) |

To check the case dominated by one input, combine 2,582 Firefox objects
with `ld.lld -r`, then add an object with 812 more `.debug_info`
relocations. This final link went from 4.63 to 2.88 seconds over 14 pairs.
A similar test combining 697 Mold objects took 9.9% less time.

Over eight separate pairs on unstripped Clang debug, total CPU time
fell 8.1% and sampled peak RSS fell 13.9% (5.5 GiB). Output hashes
matched. REL and RELA checks covered both linker modes on 15 targets
at one, four and twelve workers. Ordinary final links skip both passes.

### Retaining relocations on a second host (Ryzen 9 7950X3D, 2026-12-21)

Replayed the retained-relocation change `e402fbff13` on Linux 6.8.
Compared `3633c55522` with `a602a70c91`, including unrelated proof
and Windows changes. Plain release, automatic workers, warm inputs,
fresh ext4 outputs, cache disabled. Each cell gives foreground medians
in ms and the geometric mean change for four order-balanced pairs.
This is a transfer check. The i9 measurements above used an empty
private cache and a different base.

| Capture with `--emit-relocs` | As captured | Strip debug |
|---|---:|---:|
| Clang release | 192 → 133 (-30.5%) | — |
| Mold debug | 285 → 213 (-25.2%) | — |
| Blender debug | 3,266 → 2,048 (-37.5%) | 823 → 577 (-29.6%) |
| Clang debug | 6,645 → 3,768 (-43.3%) | 937 → 574 (-38.9%) |
| PyTorch debug | 3,485 → 2,097 (-39.3%) | 1,005 → 628 (-37.3%) |
| Firefox debug | 3,401 → 1,899 (-44.2%) | 1,583 → 877 (-44.4%) |
| ClickHouse debug | 4,344 → 2,967 (-31.2%) | 1,350 → 967 (-28.1%) |
| Bevy dylib | 2,427 → 1,587 (-34.0%) | — |
| Zed debug | 1,589 → 1,047 (-33.9%) | — |

All 14 cells cleared the 1% Holm screen on both foreground and
completion time across 20 cases. With compressed output on both arms,
the change saved 15.8% on Mold with zlib and 8.2% with zstd. The
zstd case cleared only on foreground time. The kernel's final links already drew most
records from one partial object. Changes there ranged from -2.4%
to -4.3% and were inconclusive. All timed outputs matched byte
for byte. Firefox, PyTorch and kernel checks were structural only.

On Clang debug, two separate stats pairs showed layout dropping
from 4,516 to 1,207 ms. Two no-fork pairs showed 8.3% less CPU
time. Median peak RSS in two further no-fork pairs dropped from
39.3 to 33.6 GiB, saving 5.65 GiB.

### Retaining runs of debug references (Ryzen 9 7950X3D, 2026-12-21)

In the kernel's large non-allocated relocation tables, most records
are absolute references to local section symbols. Write consecutive
`R_X86_64_32` and `R_X86_64_64` references together, remembering the
last symbol's placement and prepared fragment map. Return the first
other record to the normal loop with its original index. This also
preserves diagnostics on invalid references. Use the normal loop
throughout when sites or target offsets may need remapping.

Compared a prototype against `6167ddc7b8` with `--emit-relocs`, warm
inputs, fresh ext4 outputs and the cache disabled. Foreground medians
in ms and geometric mean changes for four order-balanced pairs.

| Link | Automatic | Four workers |
|---|---:|---:|
| Kernel, zlib output | 1,038 → 1,022 (-1.9%) | 1,474 → 1,384 (-6.2%) |
| Kernel, raw output | 876 → 841 (-3.9%) | 1,076 → 996 (-7.4%) |
| Mold debug | 212 → 203 (-4.5%) | 370 → 351 (-5.3%) |
| Blender debug | 1,978 → 1,923 (-3.1%) | 3,674 → 3,276 (-10.8%) |

Across ten comparisons, all four fixed-width cases and the automatic
raw kernel link cleared the 1% Holm screen for foreground time.
The four-worker raw kernel and Blender links also cleared it through
teardown. Clang release (+1.3%) and Clang debug with debug sections
stripped (-2.1%) were inconclusive with automatic workers.

Two separate no-fork pairs with automatic workers showed 6.4 billion
fewer instructions on both kernel links. CPU time fell by 2.8% with
zlib and 11.0% with raw output. On Mold, layout fell from 46 to 36 ms
and CPU time fell by 5.0%. All timed outputs matched byte for byte.
Kernel checks were structural. Additional x86-64 and x32 comparisons
covered merged strings, dead sections, mixed record kinds and both
GNU and LLD driver modes.

### Linux kernel debug records (2026-12-20)

The x86-64 kernel build runs a partial link before its final links. This
leaves nearly all the debug information in one input, `vmlinux.o`.
Distributing work by file left one worker to emit over 20 million
relocations in `.rela.debug_info` alone. Split large independent
non-allocated x86-64 tables into runs of 16,384 records, retain input
order for records and errors, and transfer ownership of the first
nonempty output buffer. Paired relocations and rebuilt frames still
use a single walk. A large object with several compressed debug
sections also benefits from inflating the streams concurrently.

These are median elapsed times for five alternating pairs on an EPYC
9454P, after one warm-up per binary. Both binaries used release builds
from `8c661257ec`, the second with the changes above. Each run used a
fresh process, 16 pinned cores, `BALD_CACHE=0`, warm files on tmpfs and
the captured GNU command line. Package builds were active on the same
machine. All output hashes agreed within each workload.

| Gentoo package and output | Before | After |
|---|---:|---:|
| vanilla-kernel 7.3.9, `vmlinux.unstripped` | 4.92 s | 2.76 s |
| gentoo-kernel 6.18.67, `vmlinux.unstripped` | 9.91 s | 6.07 s |
| gentoo-kernel 6.18.67, `.tmp_vmlinux2` | 2.98 s | 2.28 s |

The intermediate `.tmp_vmlinux2` link also passes `--strip-debug`.
One profile still spent 1,169 ms expanding inputs, mostly inflating
streams that never reached the output. Validate compression headers
and size limits during parsing, then decode non-allocated debug data
only when a reader asks for the bytes. This keeps file and line
diagnostics available on stripped links. LLD retains debug sections
with `-r -S`, so that path still decodes them in parallel.

In a separate run on the same host, nine alternating trials after a
warm-up gave medians of 1.472 s before this change, 0.327 s after it
and 1.027 s for GNU ld 2.47. These include process and sandbox startup.
The same 16 cores, tmpfs and cache settings were used, with a different
background load. The input expansion phase took 10 ms in a follow-up
profile. Replaying all 13,471 commands from both kernels preserved every
Bald exit status and output hash.

### A page boundary in the x86-64 vDSO (2026-12-20)

Linux embeds the stripped vDSO rounded up to whole pages. For
`vanilla-kernel` 7.3.9, the 64-bit image occupied 8,232 bytes. Sharing
six plain names with the ends of their `__vdso_` counterparts saved
62 bytes in `.dynstr`. After alignment the image occupied 8,168 bytes,
so `vdso2c` emitted two 4 KiB pages instead of three. The backing
pages are shared across processes. The `gentoo-kernel` 6.18.67 image
shrank from 7,736 to 7,672 bytes and already fit in two pages.

Restrict the sort to small GNU shared links with a section layout
script. At most 64 names fit the single-word mask. Sort their indices
by reversed name, compact the surviving strings in place and preserve
their original order. Keep loader strings and version records separate.
Both kernels' i386 and x32 images were unchanged. All six images
retained the same exported functions, bindings, sizes and offsets
within `.text` as GNU ld 2.47.

### Scheduling adjacent compressed sections (Ryzen 9 7950X3D, 2026-12-20)

In an x86-64 Linux 6.8 defconfig build with compressed DWARF 5,
`vmlinux.o` has 262 section headers. The eight large compressed streams
are all between indices 233 and 244. A split by header count can leave
them in one serial loop. With two workers a trace showed `.debug_str`
starting 527 ms after `.debug_info` on the same worker. Start a new
task at each large stream after the first. Keeping contiguous ranges
also preserves the first error in section order.

Replayed the captured GNU commands on `6767f27f8e` with and without
the change. Plain release, warm tmpfs inputs, fresh ext4 outputs,
fork mode, cache off. Foreground medians in ms and geometric mean
changes over four balanced pairs per row after warm-up.

| Output | Workers | Before | After | Change |
|---|---|---:|---:|---:|
| `vmlinux` | 2 | 3,638 | 3,354 | -7.9% |
| `vmlinux` | 4 | 2,652 | 2,333 | -12.0% |
| `vmlinux` | Auto | 1,932 | 1,945 | +0.2% |
| `.tmp_vmlinux2` | Auto | 132 | 132 | -1.0% |

With two workers the expansion phase fell from 794–797 to 478–480 ms
in separate profiles. Automatic scheduling already overlapped streams
in the baseline here. Both outputs matched byte for byte and passed
ELF section checks. The kernel was not booted.

### Inflating ELF zlib members (Ryzen 9 7950X3D, 2026-12-20)

Even when every large stream runs on a separate worker, one 99 MB
`.debug_info` stream expands to 236 MB and sets the pace. The
`miniz_oxide` SIMD checksum feature alone made little difference.
Use the Rust allocator build of `zlib-rs` for buffers of at least
4 KiB. Require a complete member with its checksum. GNU mode advances
by the number of input bytes consumed, so concatenated members work
without decoding the first one twice. Keep the existing size guards,
miniz diagnostics and the single-member decoder's incremental allocation
when the header asks for more than eight times the compressed size.

Same host and timing method as above, against the stream scheduling
change. For a many-object comparison, `objcopy --compress-debug-sections=zlib`
on copies of the 702 Mold object files reduced them from 1,036 to
399 MB. The archive and library inputs stayed the same.

| Input | Workers | Before (ms) | After (ms) | Change |
|---|---|---:|---:|---:|
| `vmlinux` | Auto | 1,935 | 1,825 | -5.7% |
| `vmlinux` | 2 | 3,356 | 3,214 | -4.3% |
| Mold, compressed, GNU | Auto | 317 | 288 | -8.9% |
| Mold, compressed, LLD | Auto | 305 | 283 | -7.4% |
| `.tmp_vmlinux2` | Auto | 134 | 134 | -1.6% |
| Mold, original capture | Auto | 158 | 155 | -1.3% |

The four links that inflate compressed input cleared the 1% margin
for foreground and completion time, with Holm correction in both
directions across the six comparisons per clock. Neither control was
conclusive. In separate profiles, kernel expansion fell from 515 to
369 ms. Each output matched the baseline byte for byte. Mold passed
its version probe. Kernel checks were structural.

### Native zlib decoding for ELF inputs (Ryzen 9 7950X3D, 2026-12-21)

With `libdeflater` 1.27.1, two balanced pairs decoding the kernel's
236 MB `.debug_info` into an exact buffer took about 348 ms against
387 ms for `zlib-rs`. This includes allocating the output. The GNU/Linux
CLIs use the bundled library for a member of at least 4 KiB when the
existing path already provides an exact buffer. It gives the output
length only. If that first member falls short, BFD needs the original
decoder to tell where the next member begins. Keep that decoder for
errors too. Independent deflate pieces still use their boundary checks.

Compared a prototype against `bca3bf570d`, plain release, automatic
workers, warm inputs, fresh ext4 output and four order-balanced pairs.
Each cell gives foreground medians in ms and geometric mean changes.
Mold's 702 object files were compressed individually with GNU objcopy.

| Link | Cache disabled | Empty private cache |
|---|---:|---:|
| Kernel, zlib output | 998 → 974 (-2.0%) | 1,010 → 958 (-5.2%) |
| Kernel, raw output | 846 → 768 (-8.2%) | 840 → 772 (-7.4%) |
| Mold debug, GNU | 284 → 268 (-5.3%) | 283 → 269 (-5.3%) |
| Mold debug, LLD | 282 → 275 (-2.5%) | 281 → 271 (-2.7%) |

Only the GNU Mold link with an empty private cache cleared 1% on
both clocks with Holm correction across 15 comparisons. The rest
are descriptive. Two separate no-fork pairs put kernel expansion at
396 → 358 ms and GNU Mold at 103 → 83 ms. CPU time stayed level for
the kernel and fell 5.6% on Mold. The release executable's text grew
by 50 KiB with no new shared library. The `native-zlib` and `native-zstd`
features are independent. The Rust decoders remain the library default.

All measured outputs matched byte for byte. Additional comparisons
covered legacy GNU headers and the standard format, single and
multi-shard input, both drivers, ELF32, ELF64 and both byte orders.
The kernel checks were structural.

### Preparing fresh outputs during debug compression (Ryzen 9 7950X3D, 2026-12-21)

A partial link leaves only a handful of input files. Their count misses
the early output estimates even with hundreds of MB of retained
relocations. On Linux, while compressing at least 128 MiB of debug
sections, let one helper start preparing the bytes that stay plain if
there are at least 128 MiB of those too. Cap the estimate at 2 GiB and
keep the sparse path's free-space check. Skip existing outputs, earlier
preparations and explicit section rules that can also shrink the rest.

The first version selected streaming even when the worker budget allowed
no helpers. On an untouched map, this cost 4.9% at one worker and 5.2%
at two. Sparse preparation now requires a helper. With four, eight and
sixteen workers the prototype reduced link times by 5.4%, 7.6% and 9.1%.

Replayed the kernel command above on `1afd797598` with and without the
change, four balanced pairs per row. Automatic workers, fresh ext4
output and cache off except where indicated.

| Link | Before (ms) | After (ms) | Change |
|---|---:|---:|---:|
| zlib | 1,798 | 1,643 | -9.3% |
| zstd | 2,065 | 1,900 | -8.1% |
| zlib, empty default cache | 1,789 | 1,634 | -8.4% |
| zlib, two workers | 3,192 | 3,157 | -1.2% |
| zlib, existing output | 1,551 | 1,558 | -0.2% |
| zlib, without `--emit-relocs` | 1,183 | 1,178 | -0.2% |
| zlib, no fork | 1,867 | 1,740 | -6.0% |
| zlib, tmpfs output | 1,728 | 1,658 | -4.4% |

In separate profiles write time fell from 381 to 228 ms and write
faults from 189,000 to 49,000. Some faults moved into compression.
Two extra no-fork pairs measured 4% more CPU time overall. Of the
eight comparisons, zstd and first-cache zlib cleared the 1% margin
on both clocks after Holm correction in both directions. The default
cache-off zlib link cleared it for completion only. All images matched
byte for byte and passed section checks.

### Leaving room for tail relocations (Ryzen 9 7950X3D, 2026-12-21)

The kernel's `vmlinux.o` contributes 14,968,690 records to
`.rela.debug_info`. Two later objects add just 18 and 794. The first
input's parallel concatenation allocated exactly its own length.
Appending 812 more records could then double the allocation and copy
359 MB on one worker. The layout already knows the final count. Use
that capacity for a large independent table contributing over half
the records. Smaller inputs cannot each reserve the whole output.
A single worker can also reserve up front as it emits the records.

Same method and kernel as above, including the output preparation
change. Four balanced pairs with a fresh ext4 output and cache off.
The raw kernel variant still reads compressed DWARF. The Mold capture
adds `--emit-relocs`.

| Link | Before (ms) | After (ms) | Change |
|---|---:|---:|---:|
| Kernel, zlib | 1,635 | 1,473 | -10.3% |
| Kernel, no output compression | 1,298 | 1,137 | -12.6% |
| Kernel, zlib, one worker | 4,993 | 4,911 | -1.7% |
| Kernel, zlib, two workers | 3,185 | 2,965 | -6.8% |
| Stripped kernel intermediate | 135 | 136 | -0.1% |
| Mold, retained relocations | 355 | 353 | -0.1% |

Both full kernel links at automatic workers and zlib with two
workers cleared the 1% margin on both clocks with Holm correction
in both directions over all six comparisons. In two separate profile
pairs the zlib kernel's layout fell from 571 to 413 ms and layout
faults from 394,215 to 305,660.
An alternative that filled chunks of a pre-sized array directly
saved about 196 MiB peak RSS on the raw kernel link in two no-fork
pairs. It showed no clear elapsed time gain over reserving the
tail and added an indirect call to the common emitter. Kept the
existing per-chunk vectors and input-order error collection.

All links matched byte for byte. Additional one- and four-worker
fixtures matched for GNU and LLD with uncompressed, zlib and zstd
sections on x86-64, x32, i386, AArch64, RISC-V 64 and big-endian
PowerPC64. Both codecs decoded to the raw relocated bytes.

### Writing compressed shards into the ELF image (Ryzen 9 7950X3D, 2026-12-21)

A final link used to concatenate the compressed shards, copy the
stream into a buffer with the ELF compression header, then copy
that buffer into the output. Keep the 256 KiB input boundaries and
write each shard directly to its place after the header. Zlib's
first and last pieces include the stream header and combined
Adler-32 trailer. Zstd keeps one frame per piece. The incremental
cache still returns an owned stream because records can be shared.
It too avoids the copy to attach the ELF header.

Same host and method as above, including the relocation reservation.
Each Mold run adds debug compression to the original input capture.
Four balanced pairs per row. All outputs agreed byte for byte.

| Link | Before (ms) | After (ms) | Change |
|---|---:|---:|---:|
| Kernel, zlib | 1,498 | 1,379 | -8.8% |
| Kernel, zlib, two workers | 2,987 | 2,825 | -6.1% |
| Kernel, zstd | 1,714 | 1,547 | -8.9% |
| Kernel, zlib, no retained relocations | 1,177 | 1,002 | -14.8% |
| Mold, zlib | 513 | 410 | -19.0% |
| Mold, zlib, retained relocations | 553 | 496 | -10.7% |
| Mold, zstd, retained relocations | 833 | 767 | -7.4% |

In two separate profile pairs the compression phase fell from
468 to 324 ms on the full kernel and from
324 to 270 ms on Mold with zlib and retained
relocations. Both codecs also matched the earlier linker on the
six targets above, including compressed sections with multiple
contributors and alignment gaps.

Six of the seven comparisons cleared the 1% threshold on both clocks
after Holm correction across the seven rows and both directions.
Treat the kernel zstd result as descriptive. In two further no-fork
pairs, median peak RSS fell from 3,316 to 2,893 MiB on the full kernel
and from 2,817 to 2,718 MiB on Mold with zlib and retained relocations.

### Sharing the compressed section copy (Ryzen 9 7950X3D, 2026-12-21)

The final copy of a compressed section could still leave one worker
faulting in most of a fresh output. For sections of at least 512 KiB,
split the list at a shard boundary and use the encoded lengths to
divide the destination. Each worker writes its disjoint slice in
stream order. Small lists and single parts keep the serial copy.

Compared against `6167ddc7b8` with warm inputs, automatic workers and
fresh ext4 outputs. Removed `--emit-relocs` from the final kernel
command. Foreground medians in ms and geometric mean changes over
four order-balanced pairs per cell.

| Output | Cache disabled | Empty private cache |
|---|---:|---:|
| zlib | 887 → 823 (-7.7%) | 901 → 828 (-8.3%) |
| zstd | 1,034 → 957 (-7.1%) | 1,049 → 954 (-9.1%) |

Both zstd cells cleared 1% at return and through teardown after
Holm correction across 13 comparisons per clock. With caching off
the zlib point estimates were -3.4% at two workers and -8.3% on
tmpfs. Existing output files, the original kernel command retaining
relocations and the three Mold comparisons showed no clear change.
In two separate no-fork pairs, write time fell from 137 to 57 ms
for zlib and from 149 to 67 ms for zstd. Total CPU time rose by
3.4% and 1.7% respectively. All outputs matched byte for byte,
including separate GNU and LLD comparisons on six ELF targets.
The kernel checks were structural.

### Copying large retained relocation tables (Ryzen 9 7950X3D, 2026-12-21)

With `--emit-relocs`, one final copy still put a 359 MB relocation
table into the image on one worker. Share that copy using the existing
input-section policy. At 4 MiB and above, multiple workers copy disjoint
chunks of at least 1 MiB apart from the last. Finish copying before
swapping byte order. A copy boundary can split a record.

Added to the preceding ELF changes. Same captures and four balanced
pairs per row. Foreground medians in ms on fresh ext4 files. Cache off.
All rows use `--emit-relocs` except the original Mold command.

| Link | Before (ms) | After (ms) | Change |
|---|---:|---:|---:|
| Kernel, zlib | 1,374 | 1,211 | -12.1% |
| Kernel, zlib, two workers | 2,782 | 2,707 | -2.9% |
| Kernel, zstd | 1,531 | 1,410 | -7.6% |
| Kernel, uncompressed | 1,135 | 1,000 | -12.0% |
| Mold, zlib | 489 | 491 | +1.5% |
| Mold, uncompressed | 360 | 281 | -21.4% |
| Mold, original command | 163 | 160 | -1.6% |

The three automatic-width kernel cases and uncompressed Mold with
retained relocations cleared the 1% margin on both clocks after Holm
correction over both directions of all seven comparisons. In two
separate profile pairs, write time fell from 290 to 113 ms on the
full kernel and 367 to 217 ms with compression off. All outputs
matched byte for byte.

Two separate no-fork pairs with performance counters showed a CPU
cost for this wall-time gain. Task clock rose 3.5% on the full kernel
and 3.2% on uncompressed Mold with retained relocations.
Four follow-up pairs on fresh tmpfs kept the gains on both links
(12.1% and 17.7% respectively).

### Reassembling compressed partial links (Ryzen 9 7950X3D, 2026-12-21)

The earlier `ld -r` link builds `vmlinux.o` from a thin archive of 2,809
objects. It repacks the completed image when a debug section shrinks.
Keep the header and shards separate here too. Lay out all sections
before copying any, so the finished image needs just one allocation.
Growing it on the fly can move a relocation table several times.

Same build and host, with the preceding shard change, cache off and
fresh ext4 outputs. The first row uses the captured kernel command.
The second changes the codec. The third uses the LLD personality and
omits the GNU-only `--no-warn-rwx-segments`. Foreground medians in ms
over four balanced pairs per row.

| Link | Before (ms) | After (ms) | Change |
|---|---:|---:|---:|
| GNU, zlib | 2,916 | 2,277 | -21.7% |
| GNU, zstd | 3,164 | 2,508 | -20.8% |
| LLD, zlib | 2,985 | 2,455 | -17.6% |

All three cleared 1% on both clocks after Holm correction across the
three comparisons in both directions. In two separate profile pairs
on the GNU zlib link the write phase fell from 2,589 to 2,026 ms.
In two no-fork pairs, median peak RSS fell from 4,301 to 3,485 MiB.
Every measured output matched byte for byte. Six-target comparisons
also covered ELF32, ELF64 and both byte orders.

### Rewriting partial relocation runs (Ryzen 9 7950X3D, 2026-12-21)

Before writing `vmlinux.o`, the linker rewrote 17,143,588 relocation
records on one worker. For a large partial link with fixed record
counts, assign each input section a disjoint slice of the output
table. Workers fill those slices independently, with errors and
tombstones collected in input order. The existing run sort still
handles scripts that change section order. Use the serial writer
for smaller links, deferred CREL, deletions, alignment records or
record reuse.

Same captures, four balanced pairs as above, `5a81b0820f` with and
without the change. Foreground medians in ms on fresh ext4 files.

| Link | Before (ms) | After (ms) | Change |
|---|---:|---:|---:|
| GNU, zlib | 2,271 | 1,722 | -24.4% |
| GNU, zlib, two workers | 3,166 | 2,816 | -10.8% |
| GNU, uncompressed | 1,637 | 1,071 | -34.5% |
| LLD, zlib | 2,429 | 1,641 | -32.7% |

In two separate profile pairs the GNU zlib write phase, which
includes relocation planning, fell from 1,974 to 1,444 ms.
Peak RSS in two no-fork pairs fell from 3,486–3,491 MiB to
3,293–3,294 MiB. All four links cleared the 1% threshold on both
clocks with Holm correction. Outputs matched byte for byte, including
144 comparisons across six ELF targets, both emulations and one or
four workers. Tests cover discarded COMDAT references and an earlier
input whose error follows a long run of valid records.

### Limiting the partial link's relocation cache (Ryzen 9 7950X3D, 2026-12-21)

The per-record cache gets a fully mapped offset and symbol. A hit
saves the last addition and construction of a 24-byte record. Each
keyed result takes 72 bytes in the store, and the linker kept probing
and trying to insert after filling its 128 MiB budget. A session also
kept the rewrite on one worker.

Count input relocations without decoding CREL. At 1,024 records across
the link, skip opening this store. The main cache, unchanged-output
check, copy records and compression reuse remain independent. Existing
rules still determine when the rewrite can run in parallel.

Replayed the kernel's `-r` with automatic workers, warm inputs, fresh
ext4 outputs and an empty private cache. Compared two release builds
on `bca3bf570d` with the native zlib decoder in both. The prototype
first bypassed the store at 65,536 records. All these inputs exceed
both cutoffs. Foreground medians in ms and geometric mean changes are
from order-balanced pairs.

| Kernel partial link | Pairs | Before | After | Change |
|---|---:|---:|---:|---:|
| GNU zlib | 4 | 6,541 | 546 | -91.7% |
| GNU uncompressed | 2 | 5,426 | 397 | -92.7% |
| LLD zlib | 2 | 6,943 | 595 | -91.4% |
| GNU uncompressed, explicit `--incremental` | 2 | 5,355 | 390 | -92.7% |

The GNU zlib cache shrank from 132.55 to 4.55 MiB. Separate no-fork
profiles put the write phase at 6,493 → 426 ms. With production
defaults, both builds reused unchanged zlib and uncompressed outputs
in 10–11 ms. The two cache-disabled controls were level.

The lower cutoff also helps one-worker incremental links. On two
x86-64 objects with equal counts of data and debug relocations, a
first link at 1,024 records took 3.31 → 2.84 ms. Changing the size of
the first object left half the records reusable, yet the edit took
3.58 → 2.93 ms. At 16,384 records, these times fell from 8.65 to
3.71 ms and from 14.44 to 3.70 ms. These are medians over four
pairs. At 512 records the original path was unchanged.

Output hashes matched throughout. Separate comparisons against fresh
links covered both drivers, six targets, CREL, both byte orders,
changing sizes and addends, missing outputs and damaged bytes. With
the final cutoff on `e9a599c1b8`, two more balanced GNU zlib pairs
gave 6,606 → 553 ms (-91.6%). A kernel link with a changing extra
object matched fresh output after edits and on return to the first
input, then took the unchanged-output route.

### Compacting compressed partial links in place (Ryzen 9 7950X3D, 2026-12-21)

The relocation rewrite still left the full image in a file mapping,
then copied its contents into a new buffer and wrote them back. Keep
the headers and compressed shards separately. Walk the new layout
in destination order, zeroing gaps and moving raw bytes in place.
This is safe if every nonempty raw section stays put or moves to a
lower offset. If a section moves right or the file grows, assemble a
separate image as before.

Same kernel capture and four balanced pairs as above, with the
parallel relocation writer in both builds. Fresh ext4 outputs
except for the last row. Foreground medians in ms.

| Link | Before (ms) | After (ms) | Change |
|---|---:|---:|---:|
| GNU, zlib | 1,777 | 1,425 | -19.8% |
| GNU, zstd | 2,027 | 1,688 | -16.6% |
| LLD, zlib | 1,664 | 1,353 | -18.9% |
| GNU, zlib, reused file | 2,542 | 2,230 | -12.6% |

All four comparisons cleared the 1% threshold on both clocks with
Holm correction. In two separate no-fork pairs, peak RSS for GNU
zlib fell from 3,294–3,298 MiB to 2,675–2,678 MiB, saving about
one final image. A prototype that streamed the result from anonymous
memory was faster still (1,321 ms versus 1,703 ms for its baseline)
but required an anonymous allocation for the full uncompressed file.

All outputs matched, including six poisoned-file relinks on ext4 and
tmpfs and 144 cross-target checks. GNU ld and Bald each linked the
old and new objects into identical final images for that linker.

### Copying large partial relocation tables (Ryzen 9 7950X3D, 2026-12-21)

Even after parallel planning the writer still copied the resulting
tables into the output mapping serially. Use the same chunk policy
as for retained relocations in a final link. This also covers narrow
records after encoding. A sparse incremental update still compares
small groups of records so it can leave unchanged pages alone.

Same kernel replay, four balanced pairs as above, with in-place
compaction in both builds. Fresh ext4 outputs unless marked,
foreground medians in ms.

| Link | Before (ms) | After (ms) | Change |
|---|---:|---:|---:|
| GNU, uncompressed | 1,114 | 854 | -23.5% |
| GNU, uncompressed, two workers | 1,455 | 1,297 | -10.6% |
| GNU, uncompressed, tmpfs | 869 | 685 | -21.3% |
| GNU, zlib | 1,445 | 1,181 | -18.2% |
| LLD, zlib | 1,338 | 1,069 | -19.8% |

In two separate profile pairs the GNU uncompressed write phase
fell from 801 to 558 ms.
Two no-fork counter pairs showed the cost of more concurrent write
faults on this ext4 host. CPU time rose from 2.50 to 2.86 seconds
and major faults from 28 to about 100. All five elapsed-time changes
cleared the 1% threshold on both clocks with Holm correction.
Outputs matched exactly, including 144 cross-target links with
524,311 relocations in one input section and six poisoned-file
relinks on ext4 and tmpfs.

### Reusing large partial outputs (Ryzen 9 7950X3D, 2026-12-21)

Reopening a regular output kept the inode but discarded every page
with `ftruncate(0)`. One trace spent 266 ms there before refaulting
an 840 MiB object. On Linux, compare and update contributions with
the existing sparse writer when there are at least 128 MiB of stored
bytes covering at least half the new image, itself at least 128 MiB.
Count allocated blocks since alignment can leave holes. Keep scripts
on the previous path. Every defined span is still produced and the
writer clears the gaps. This requires no link cache.

Same kernel links and four balanced pairs as above, this time over
existing outputs with the cache disabled. Foreground medians in ms.
All measured runs retained their inode.

| Link | Before (ms) | After (ms) | Change |
|---|---:|---:|---:|
| GNU, uncompressed | 1,360 | 503 | -63.3% |
| GNU, uncompressed, two workers | 1,824 | 831 | -54.5% |
| GNU, uncompressed, tmpfs | 796 | 496 | -37.5% |
| GNU, zlib | 1,565 | 1,236 | -20.9% |
| GNU, zlib, tmpfs | 1,079 | 1,061 | -1.5% |
| LLD, zlib | 1,423 | 1,155 | -18.8% |

Five of six cases cleared 1% on both clocks with Holm correction.
Compressed output on tmpfs was inconclusive. The 15 changed-input
checks covered changed contents at fixed size, growth, shrinkage,
build IDs and corrupted old bytes. All matched clean links. Six
kernel relinks and 24 further links across six targets restored
poisoned outputs exactly.

### Writing input sections in a large partial link (Ryzen 9 7950X3D, 2026-12-21)

On the kernel partial link, the input sections still accounted for
most of the serial write time after splitting the relocation copies.
For dense output of at least 64 MiB with multiple workers and no
deleted records, queue the borrowed spans while checking placements
in input order. Split the mapping at disjoint destinations. Overlaps
retain input order. A transformed section with temporary bytes ends
the batch so that no copy of that storage is needed.

Same kernel replay, four balanced pairs as above, with the existing
output policy in both builds. Fresh ext4 outputs unless marked,
foreground medians in ms.

| Link | Before (ms) | After (ms) | Change |
|---|---:|---:|---:|
| GNU, uncompressed | 828 | 532 | -36.0% |
| GNU, uncompressed, two workers | 1,287 | 1,124 | -12.5% |
| GNU, uncompressed, tmpfs | 679 | 467 | -31.1% |
| GNU, zlib | 1,150 | 861 | -25.2% |
| LLD, zlib | 1,065 | 850 | -19.3% |
| GNU, uncompressed, existing output | 483 | 480 | -0.9% |

In two separate profile pairs the GNU uncompressed write phase
fell from 548 to 250 ms.
Total CPU time with --no-fork rose by 13% in two perf stat pairs
(2.78 to 3.14 CPU seconds). All five fresh-output gains cleared the
1% Holm screen for both clocks. Existing output showed no clear
change. The before and after linkers produced identical bytes on
the replay and in 24 large GNU and LLD comparisons across six ELF
targets. Rewriting poisoned copies also restored those bytes.

### Sizing whole thin archives before expansion (Ryzen 9 7950X3D, 2026-12-21)

The kernel's 244,236-byte `vmlinux.a` names 2,809 external objects.
A four-worker pool opened and decompressed them before the usual
refinement to 12 workers. For an otherwise small automatic ELF link,
check one substantial `--whole-archive` file. In a thin archive, add
the recorded sizes of the last 256 external members to the estimate.
This bounds the header read at 15 KiB plus the magic. Leave the actual
file lengths used by input loading alone. Unreadable files, short
directories and unrecognized headers retain ordinary pricing and
diagnostics. Recorded sizes can be stale and only affect scheduling.

Same kernel replay, four balanced pairs as above, cache disabled.
Synthetic controls use GNU and LLVM thin archives containing repeated
uncompressed objects. Foreground medians in ms on ext4.

| Link | Before (ms) | After (ms) | Change |
|---|---:|---:|---:|
| Kernel, GNU, uncompressed | 528 | 401 | -24.2% |
| Kernel, GNU, uncompressed, two workers | 1,130 | 1,135 | +0.9% |
| Kernel, GNU, zlib | 873 | 728 | -16.5% |
| Kernel, LLD, zlib | 867 | 745 | -14.0% |
| Kernel, GNU, uncompressed, existing output | 487 | 356 | -27.0% |
| Kernel, GNU, zlib, existing output | 1,210 | 1,091 | -9.8% |
| GNU ar, 1,024 objects, 128 MiB output | 48 | 41 | -15.3% |
| llvm-ar, 512 objects, 96 MiB output | 43 | 30 | -30.0% |

All automatic rows above cleared the 1% Holm screen for foreground
time across nine cases. The LLD kernel and large GNU ar control missed
it on completion. The explicit two-worker run and a ninth control
with 256 tiny objects (3.44 to 3.69 ms) were inconclusive. In two
separate profile pairs, uncompressed kernel expansion fell from
272 to 137 ms. All output bytes matched, including 27 additional
links across automatic, CLI and environment thread settings.
This traded CPU time for latency. Two no-fork perf stat pairs
recorded 11% more CPU time on the uncompressed kernel link and 7%
more with zlib.

### Comparing large existing partial outputs in parallel (Ryzen 9 7950X3D, 2026-12-21)

The dense partial writer already split independent input spans and
large relocation tables. Use those splits when comparing an existing
output too. Compare each input contribution as a unit, retain the
original order for overlaps and combine byte counts after the copies.
Round relocation chunk sizes to 64 bytes so changes near a worker
boundary count exactly the same bytes as on one worker. Skip the
record loop when the entire chunk matches.

Same kernel links and four balanced pairs as above, including the
thin-archive estimate in both arms. Existing outputs on ext4 unless
marked, cache disabled, foreground medians in ms.

| Link | Before (ms) | After (ms) | Change |
|---|---:|---:|---:|
| GNU, uncompressed | 352 | 301 | -14.9% |
| GNU, uncompressed, two workers | 833 | 776 | -6.4% |
| GNU, uncompressed, tmpfs | 349 | 298 | -14.2% |
| GNU, zlib | 1,110 | 705 | -36.5% |
| GNU, zlib, tmpfs | 934 | 651 | -29.6% |
| LLD, zlib | 1,019 | 700 | -31.2% |

All six gains cleared the 1% Holm screen on both clocks across seven
comparisons. The fresh uncompressed control was flat (414 ms in
both builds). All replays kept their inode and matched the clean
output, including 15 checks with changes in contents, sizes and
build IDs. Poisoned outputs also matched on six ELF targets.
Two separate no-fork profile pairs showed that the parallel
comparisons used about 16% more CPU time on the uncompressed GNU
relink and 7% more with zlib.

### Merging scripted ELF sections in input order (Ryzen 9 7950X3D, 2026-12-21)

The kernel's 123 MB `.debug_str` contains nearly nine million
strings. Sharding on six high hash bits left just one variable
bit in the hash table's seven-bit tag. Choose shards from the
middle bits and limit their count by input size and worker count.
Within each large string segment remember one recent copy per
slot. Reuse its temporary number only after comparing the bytes
and checking that the new copy requires no stronger alignment.

A bit per first occurrence and a prefix count per word recover
GNU insertion order without sorting the distinct entries. Skip
the pass adding zero to every fragment when the block starts at
the beginning of its output section.

GNU final links on the same host, four balanced pairs, warm inputs,
fresh ext4 output and cache off. Foreground medians in ms. The
synthetic scripts collect one merge section with a reference into it.

| Link | Before (ms) | After (ms) | Change |
|---|---:|---:|---:|
| Kernel, zlib | 1,214 | 1,137 | -6.5% |
| Kernel, zlib, two workers | 2,727 | 2,450 | -9.9% |
| Kernel, uncompressed | 980 | 922 | -7.0% |
| 4,194,304 strings, 10,000 distinct | 49 | 31 | -37.2% |
| 1,048,576 unique strings | 173 | 135 | -21.8% |
| 2,097,152 eight-byte records | 29 | 22 | -23.0% |

All three synthetic cases and the two-worker kernel cleared 1% on
both clocks after Holm correction across these six comparisons.
The automatic zlib link cleared it in the foreground. In two separate
stats pairs, kernel layout took 402 to 339 ms. In no-fork measurements
the duplicate-heavy synthetic case used 32 MiB less peak RSS and
the all-distinct case used 25 MiB more. Keeping a separate array
of local representatives had also increased kernel RSS. Reusing the
entry numbers avoided that increase in two pairs.

All outputs matched, including 144 comparisons across six ELF
targets with byte strings, two-byte strings, fixed records, and
references into all three. A serial reference checks first copies,
alignments and the ID of every input entry across segment boundaries.

### Writing compressed partial links' relocation tables once (Ryzen 9 7950X3D, 2026-12-21)

A partial link can write hundreds of MB of relocation records
into the uncompressed image, then shift the same bytes when the
debug sections shrink. Keep large ELF64 RELA tables in the plan
until their final offsets are known. Check their original file
offsets and lengths when matching them with section headers.
If compression saves no space, write them at the original offsets.
The first version kept the early write for build IDs and targets
needing byte swapping. The build ID measurements below narrow that
exception to IDs needing a contiguous image.

Same kernel partial links, with the parallel output comparisons in
both builds. Four balanced pairs per row with the cache disabled.
Foreground medians in ms, fresh ext4 output unless marked.

| Link | Before (ms) | After (ms) | Change |
|---|---:|---:|---:|
| GNU, zlib | 746 | 648 | -12.6% |
| GNU, zlib, two workers | 2,273 | 2,117 | -7.0% |
| GNU, zlib, existing output | 708 | 608 | -14.9% |
| GNU, zlib, tmpfs | 654 | 583 | -10.2% |
| LLD, zlib | 731 | 667 | -7.9% |
| GNU, zstd | 978 | 896 | -4.9% |
| GNU, uncompressed | 412 | 412 | -1.2% |

The GNU zlib gains all cleared 1% in the Holm foreground screen
across these seven rows. The two-worker and existing-output gains
also cleared it through completion. In two separate no-fork pairs,
peak RSS for fresh GNU zlib fell from 2,663 to 2,449 MiB. Two
separate stats pairs put writing at 591 to 485 ms.

Outputs matched byte for byte in the replays, in 144 links across
six ELF targets and after changing or poisoning existing files.
GNU ld and Bald each linked the resulting kernel object into
the same final image they produced with the earlier object.

### Comparing the finished compressed partial link (Ryzen 9 7950X3D, 2026-12-21)

Reusing an ext4 file for a compressed `-r` link used to put the raw
sections into the old compressed layout before rewriting them at their
final offsets. Even on an identical relink this dirtied much of the file.
For a large eligible section, stage the raw layout in anonymous memory.
Compare the uncompressed parts first, drop that mapping, then compare the
compressed shards and deferred relocation tables at their final offsets.
The gap checks also handle arbitrary previous bytes.

The initial version kept the raw mapping throughout, adding 448 MiB of
peak RSS on the kernel zlib relink. Releasing it earlier brought peak RSS
back to 2,446 MiB against 2,451 MiB at baseline. With zstd the peaks were
2,747 and 2,745 MiB. These are medians over two no-fork pairs. Other
section mixes can use more memory. Limit the mapping to 2 GiB and the
bytes outside deferred tables to 512 MiB. Keep the existing writer for
scripts, build IDs requiring a contiguous image, byte swaps and failed
allocations.

Compared the revised prototype with `b46c047fdc` using warm inputs,
four order-balanced pairs, cache disabled and the preceding output
retained at the same inode. Medians in ms and paired geometric changes.

| Kernel partial link | Before | After | Change |
|---|---:|---:|---:|
| GNU zlib | 469 | 428 | -8.8% |
| GNU zstd | 615 | 570 | -7.7% |
| LLD zlib | 539 | 494 | -9.1% |
| GNU zlib, two workers | 1,993 | 1,922 | -4.3% |

With Holm correction in both directions across nine comparisons per
clock, GNU zstd and LLD zlib cleared 1% at return and through teardown.
The two fresh outputs and the raw relink changed by less than 1%.
The zlib and zstd tmpfs relinks (+1.6%, -0.9%) were inconclusive, so
keep the new path on ext4. Two separate no-fork pairs showed 7.4% less
CPU time with zlib and 5.9% less with zstd.

After adding the filesystem and memory limits, repeated the three
automatic ext4 relinks against `bca3bf570d`. GNU zlib fell from 486 to
427 ms (-11.9%), GNU zstd from 621 to 582 ms (-6.5%) and LLD zlib
from 540 to 492 ms (-8.9%). All three cleared the same screen on both
clocks. The output bytes also matched fresh links after changes to
the inputs, build ID, length and contents of the old file.

### Reading independent zstd frames in ELF inputs (Ryzen 9 7950X3D, 2026-12-21)

Bald writes one zstd frame per 256 KiB. For large eagerly decoded
sections, walk the encoder's frame headers and block lengths to
locate each frame. Decode into disjoint ranges and require the exact
output size of every frame. Leave unusual framing, high ratios,
errors and deferred inputs on the streaming path. This keeps the
lazy decoder free of parallel work inside its initialization guard.

Replayed the GNU final kernel command with the indicated producer
of `vmlinux.o`. GNU objcopy compressed a copy of the uncompressed
Bald object. Final output used zlib in every case. The two builds
were identical apart from frame scheduling. Four balanced pairs,
cache disabled, warm inputs, fresh ext4 output and foreground
medians in ms.

| Link | Before (ms) | After (ms) | Change |
|---|---:|---:|---:|
| Bald zstd | 1,518 | 959 | -35.9% |
| Bald zstd, two workers | 2,998 | 2,907 | -3.6% |
| GNU objcopy zstd | 1,730 | 1,765 | +2.1% |
| Bald zlib | 1,244 | 1,225 | -1.6% |
| GNU ld zlib | 1,227 | 1,236 | +0.6% |

Only the automatic Bald zstd case cleared the 1% Holm screen on
both clocks. Two separate stats pairs put expansion at 644 to 142 ms.
In two no-fork profile pairs total CPU time increased by 4%.
Every timed output matched its reference. In 144 additional links
on six targets, GNU and LLD modes recovered the original debug
sections with one, two and eight workers.

### Reading independent deflate blocks in ELF inputs (Ryzen 9 7950X3D, 2026-12-21)

Bald's zlib encoder flushes on a byte boundary every 256 KiB and
starts again with no dictionary. The bytes of an empty stored block
can also occur in compressed data. Use them only to guess where to
split. Start each decoder with no history, check the exact output
size, require a byte-aligned nonterminal block boundary at every
split and require a stream end only in the final piece. Combine the
Adler-32 checksums in order and compare with the member trailer.
Any mismatch goes back to the ordinary decoder on the original input.

Same GNU final kernel replays as above. The Mold control uses 702
objects compressed by GNU objcopy. Four balanced pairs per row,
foreground medians in ms on fresh ext4 with the cache disabled.

| Link | Before (ms) | After (ms) | Change |
|---|---:|---:|---:|
| Bald zlib | 1,217 | 931 | -24.0% |
| Bald zlib, four workers | 1,666 | 1,552 | -6.5% |
| Bald zlib, two workers, prototype | 2,749 | 2,888 | +5.2% |
| GNU ld zlib | 1,193 | 1,219 | +2.1% |
| Mold, GNU objcopy zlib | 286 | 286 | -0.3% |

The automatic and four-worker gains cleared the 1% Holm screen on
both clocks across these five comparisons. Two workers lost time
to decoding block by block. Keep the existing decoder below four
workers. In separate pairs automatic expansion fell from
412 to 121 ms, with 8% more total no-fork CPU time.
All 1,645 pieces across the six large debug sections agreed with
the whole-stream decode and all six checksums matched. Additional
links recovered both original sections in 144 cases on six targets.

### Sizing the decode of large zstd input sections (Ryzen 9 7950X3D, 2026-12-21)

A single large zstd frame cannot use the parallel frame path.
Growing the streaming decoder's vector repeatedly copies data.
Give the decoder the exact destination. Limit this to sections
of at least 4 MiB whose declared size is at most eight times the
stream size. Require an exact decode and retain the original decoder
and diagnostics otherwise.

Both builds include parallel frame decoding. GNU objcopy compressed
the uncompressed Bald kernel object with zstd for the first four
rows. Partial links asked for uncompressed output. The Mold control
uses the same 702 objects, compressed separately. Warm inputs, fresh
ext4 output, cache disabled and four balanced pairs as above.

| Link | Before (ms) | After (ms) | Change |
|---|---:|---:|---:|
| Kernel final, zlib output | 1,669 | 1,491 | -11.5% |
| Kernel final, uncompressed output | 1,457 | 1,270 | -12.8% |
| Kernel object, GNU partial | 1,430 | 1,271 | -11.6% |
| Kernel object, LLD partial | 2,068 | 1,894 | -8.8% |
| Kernel final, Bald zstd input | 861 | 861 | +0.3% |
| Mold, GNU objcopy zstd inputs | 410 | 412 | +0.7% |

The four single-frame kernel gains cleared the 1% Holm screen on
both clocks across all six comparisons. In two separate stats pairs
expansion for the first row fell from 955 to 765 ms. In two no-fork
profiles minor faults fell from 639,000 to 532,000. Timed outputs
matched byte for byte. Additional cross-target links recovered the
input bytes for both independent and concatenated zstd frames.

### Native zstd decoding for ELF inputs (Core i9-14900K, 2026-12-21)

For a 190,751,894-byte Mold `.debug_info` section, single-core
decoding into an exact-size buffer took 760 ms with ruzstd 0.8,
762 ms with ruzstd 0.9 and 222 ms with the bundled zstd 1.5.7.
These medians include allocation and exclude checking the bytes.

On GNU/Linux the two ELF CLIs enable `native-zstd` by default.
Try the safe bulk API for sections of at least 4 KiB expanding by
at most a factor of eight. Use it per frame on the existing parallel
path too. Require the exact output size and keep the Rust decoder
as the fallback. Library builds retain the portable default.
The bundled C code added 141 KiB to the stripped `bald` executable
here and no shared library requirement. Across four clean build
pairs of only `bald-input-decompress` and its dependencies (18 jobs),
median elapsed time rose from 6.36 to 10.99 s.

Both builds start at `7819d978cc`. The inputs come from captured
debug links, with zstd applied to separate objects by GNU objcopy
or to a partial link of 697 Mold or 2,582 Firefox objects. LLD made
the uncompressed partial links. Warm inputs, automatic workers,
fresh ext4 output and an empty private cache each time. Medians
in ms and paired changes over 14 balanced pairs per row.

| Final link | Before | After | Change |
| --- | ---: | ---: | ---: |
| Mold, GNU objcopy on a partial link | 889 | 468 | -47.8% |
| Mold, LLD compressed partial link | 932 | 445 | -51.9% |
| Mold, Bald compressed partial link | 300 | 232 | -22.3% |
| Mold, 702 separate objects | 377 | 287 | -24.2% |
| Firefox, LLVM objcopy on a partial link | 4,004 | 2,718 | -32.1% |
| Firefox, 2,586 separate objects | 1,239 | 1,134 | -8.7% |

All six cleared a 1% margin both at return and through teardown
with Holm correction across 34 comparisons, both clocks and both
directions. Six controls including uncompressed and zlib inputs
showed no clear change. In five separate profiles the first row's
input expansion fell from 736 to 309 ms. Eight pairs measuring the whole
process tree showed 22.1% less CPU time on that link.

Timed outputs matched byte for byte. Additional checks recovered
the original section bytes on 15 ELF targets in both linker modes,
with one, two and eight workers. The two builds agreed on 112
boundary and malformed inputs and on executable edits and relinks
alternating between decoders.

### Native zstd input decoding on a second host (Ryzen 9 7950X3D, 2026-12-21)

Compared `58db461992` with `b46c047fdc` using ordinary release builds,
automatic workers, warm inputs, fresh ext4 outputs and four order-balanced
pairs per comparison. Each cell gives foreground medians in ms and the
geometric mean change. Both kernel cases feed the same final link from a
partial object. GNU objcopy made one zstd frame per section. Bald made
many independent frames in large sections.

| Input | Cache disabled | Empty private cache |
|---|---:|---:|
| Kernel, GNU objcopy | 1,345 → 850 (-36.4%) | 1,345 → 845 (-37.2%) |
| Kernel, Bald | 655 → 621 (-5.8%) | 658 → 625 (-4.9%) |
| Mold, 702 objects, GNU | 404 → 337 (-16.1%) | 400 → 335 (-16.4%) |
| Mold, 702 objects, LLD | 386 → 316 (-18.2%) | 385 → 318 (-18.1%) |

The GNU objcopy kernel case and both Mold rows cleared 1% at return
and through teardown in both cache modes with Holm correction across
16 comparisons per clock. With two workers and the cache disabled,
both kernel cases cleared the same screen (-16.4% and -15.1%).
The three zlib and uncompressed controls were inconclusive. The output
matched byte for byte in all cases. Mold passed its version check.
Kernel checks were structural.

### Encoding ELF debug sections with native zstd (Ryzen 9 7950X3D, 2026-12-21)

The GNU/Linux CLIs already build libzstd for input. Their `native-zstd`
feature now also uses its single-threaded level 1 encoder for shards
of at least 128 KiB. Parallelism stays at the same fixed 256 KiB
boundaries. Request the same window, checksum and absence of content
size that the parallel decoder recognizes. Short tails still use
ruzstd because libzstd can shrink the window there. Rust-only builds
keep the old encoder. Switching encoders changes compressed bytes and
content-based build IDs. Worker count does not. Reuse stores already
include the running executable's identity.

Four order-balanced pairs per cell on warm inputs, fresh ext4 output
and automatic placement unless noted. This isolates encoding on
`bca3bf570d` with the native zlib decoder in both arms. Values are
median parent milliseconds and paired geometric changes. All 12
comparisons cleared a 1% reduction after Holm correction at 5% on
both parent and completion times.

| zstd output | Cache off | Empty private cache | Two workers, cache off |
| --- | ---: | ---: | ---: |
| GNU kernel partial | 690 → 477 (−30.1%) | — | 3,030 → 1,470 (−51.4%) |
| GNU kernel final | 1,090 → 935 (−14.7%) | 1,100 → 932 (−15.4%) | 3,117 → 1,678 (−46.2%) |
| Mold debug | 531 → 301 (−43.3%) | 515 → 303 (−41.5%) | 2,690 → 822 (−69.4%) |
| Mold with `--emit-relocs` | 513 → 300 (−41.4%) | 518 → 294 (−43.1%) | 2,829 → 972 (−65.6%) |

The partial link rewriting an existing output with caching off went
from 595 to 392 ms (−34.0%). Two separate no-fork diagnostic pairs
put CPU time down 48% on the partial link, 42% on the kernel final
and 50% on Mold with retained relocations. The compressed sections
in those three links shrank 21%, 21% and 27% respectively.

The traces matched on inputs. The program headers, uncompressed section
contents and metadata matched after verifying each content-based build ID
against its own image. The comparison allowed changed compressed sizes,
consequent file offsets and zero padding. GNU ld 2.42 and Bald
with either decoder produced identical kernel images per consumer
from the two partial objects. LLD 23 also produced identical uncompressed
partial links. Separate GNU and LLD comparisons covered x86-64, x32,
i386, AArch64, RV64 and big-endian PPC64 at one, four and 24 workers
with over 524,000 relocations, checking exact bytes across worker counts
and decoding all compressed sections.

The stripped release binary grew by 529 KiB with no new shared library.
Switching between these builds while editing debug shards in the same
incremental cache matched 44 one-worker clean links, including partial
links and both drivers. Twenty links reused compression groups.

With the partial relocation cache cutoff in `d494cd4c6e`, two further
order-balanced pairs with fresh default caches went from 672 to 484 ms
on the kernel partial link, 1,089 to 912 ms on the kernel final and
528 to 304 ms on Mold debug. Treat these checks as descriptive.

### Zstd frames for GCC libbacktrace (EPYC 9454P, 2026-12-22)

GCC 16.2.1 needs one zstd frame per debug section with the single-segment
bit and a content size. Its `ctestzstd` and `ctestzstd_alloc` each lost
four of five checks with windowed frames. Changing just the frame header
fixed both. Replacing the content size with a window descriptor in GNU
ld's output reproduced both failures. The decoded bytes, compressed blocks
and checksums stayed the same in each control.

Final `.debug*` sections through 2 MiB now get one sized frame, the
range observed with GNU ld 2.47. The GNU/Linux CLI uses libzstd level 1
even for small sections. The Rust encoder replaces the window byte with
the size. Larger sections keep the parallel 256 KiB shards. They remain
outside this reader's subset, as do GNU ld's larger windowed frames.
Partial links and other sections keep the previous strategy. Cache entries
for single segments are distinct from those for parallel shards.

The standalone suite went from 38 to 40 passes out of 40. Compare
`1cc987e03b` with the compression change on the same revision. For
`ctestzstd`, 18 ABBA rounds per worker count, cache off and no fork,
gave the following median CPU times in milliseconds. Non-incremental
replay reproduced each suite executable byte for byte. One and four
workers produced identical files within each build and layout.

| Layout | One worker | Four workers | Executable bytes |
|---|---:|---:|---:|
| Suite | 26.83 → 19.21 | 37.10 → 27.56 | 348,528 → 294,296 |
| Incremental | 27.40 → 19.69 | 37.85 → 28.67 | 760,880 → 707,872 |

These are local measurements on a busy build host. The measured link
contains several small sections. Its improvement does not predict
throughput on a single large section.

### Cache placement during debug compression (Ryzen 9 7950X3D, 2026-12-21)

On this host a medium automatic link can run on just the cores
sharing the larger L3. That helps many links. When producing compressed
debug sections, keep the other cores available from 512 MiB of
estimated inputs instead of 2 GiB. Keep smaller jobs and unknown sizes
on the existing route. For a short command requesting compression,
sample sizes before placement even when the pool itself is deferred.
This still respects explicit worker limits, CPU affinity and the
separate output placement decision.

Both arms start at `3633c55522`, before the subsequent change to
retained relocation layout. Same host, warm inputs, fresh ext4 files,
four balanced pairs per row. Cache disabled except for the first-link
rows, which start with an empty private cache per run.

| Link | Before (ms) | After (ms) | Change |
|---|---:|---:|---:|
| Kernel final | 1,186 | 1,070 | -9.2% |
| Kernel final, first link | 1,120 | 1,032 | -8.0% |
| Kernel final, zstd output | 1,330 | 1,199 | -10.5% |
| Kernel final, Bald zlib input | 876 | 700 | -19.5% |
| Kernel final, Bald zstd input | 891 | 706 | -21.1% |
| Kernel final, GNU objcopy zstd input | 1,533 | 1,380 | -9.8% |
| Mold, zlib | 415 | 356 | -15.0% |
| Mold, zlib, first link | 424 | 353 | -16.8% |
| Mold, zlib with retained relocations | 495 | 422 | -16.7% |
| Mold, zstd with retained relocations | 769 | 587 | -22.5% |

Across 17 comparisons, the kernel zstd output, all three replacement
kernel inputs and the first Mold link cleared the Holm screen at a
1% margin on both clocks. Treat other gains as descriptive. Stripped
kernel, ordinary Mold, eight-worker Mold and four partial kernel links
were within 2%. The price of the last 256 thin archive members alone
was below this threshold. All timed outputs matched byte for byte.

In two stats pairs on the first row, compression fell from 312 to
223 ms and layout from 343 to 286 ms, while input expansion rose from
338 to 398 ms. Two no-fork profiles showed 20% more CPU time on that
link. Starting an extra pool just to compress on the original cores
did little for the final link.

### Sizing and writing compressed partial links (Ryzen 9 7950X3D, 2026-12-21)

The kernel's 244,236-byte `vmlinux.a` names 612 MiB of external
objects. Counting the last 256 members found only 65.7 MiB. That
priced expansion adequately but put a compressed partial link on
one L3. Walk back from the end through up to 4,096 headers (240 KiB)
of one whole thin archive. Stop at the first non-member and still
require 256 headers. This counts all 2,809 members in this case
without opening any of them. Actual file lengths remain unchanged.

On its own this cut zlib wall time by 14% and zstd by 21%, but two
no-fork profile pairs showed 58% and 45% more CPU time. The wider
pool helped expansion and compression. Having every worker fault
in output pages at once was expensive. For Linux pools above twelve
workers, limit bulk transfers into the partial output mapping to
eight writers. Split the disjoint contributions by byte count.
Keep whole contributions for comparisons against existing output.
In a separate sweep, three or four writers slowed the link and
six to twelve were close. An anonymous image for the uncompressed
data showed no consistent advantage over limiting the writers.

Both arms start at `a602a70c91` with the cache placement change above,
before the independent GNU partial file alignment change. Same
kernel replay, warm inputs, cache off, ext4, four balanced pairs.
The second arm includes both changes.

| Partial link | Before (ms) | After (ms) | Change |
|---|---:|---:|---:|
| GNU zlib | 638 | 540 | -15.4% |
| GNU zstd | 879 | 687 | -21.9% |
| LLD zlib | 667 | 596 | -11.0% |
| GNU zlib over existing output | 609 | 467 | -23.4% |
| GNU zstd over existing output | 858 | 616 | -28.0% |

Across eight cases, both zstd rows and the existing-output zlib
row cleared the 1% Holm screen on both clocks. LLD cleared it for
foreground time alone. Uncompressed GNU, two-worker zlib and the
1,024-object control were within 1.2% on foreground time. Two
separate profile pairs showed fresh zlib expansion falling from 143
to 100 ms and writing including compression from 483 to 438 ms.
Two no-fork pairs showed 12% more CPU time for fresh GNU zlib and
13% more for zstd. Uncompressed CPU time was level. Reusing the
zlib output took 28% more CPU time in two further pairs. Against
the larger sample alone, limiting writers changed fresh compressed
link time by under 1% in both cases.

All timed outputs matched byte for byte. Six targets in GNU and LLD
modes also matched across 144 links with one and 24 workers. Each
of GNU ld and Bald linked the before and after kernel objects to
byte-identical final images.

### Other experiments

| Candidate | Observation | Decision |
|---|---|---|
| Software-prefetch relocation entries 16 ahead | W6 write ratio 0.970, control 0.960; W10 1.034, control 1.032 | Keep the sequential walk |
| Store section bytes in each output job | Jobs grew from 32 to 48 bytes; 63,011 fewer last-level reads but 63,790 more writes | Keep compact jobs |
| Cache the last symbol resolution | Ripgrep instructions +0.53%; W10 instructions +0.16% and cycles +2.0% | Keep dense per-file array lookups |
| Hoist PC32/PLT32 dispatch | Unchanged instruction and branch-miss counts | Keep the match |
| Non-temporal output stores | Only 7.7% of output bytes were copies of at least 8 KiB; 0.5% also relocation-free | Keep ordinary stores |
| Hash build-ID chunks alongside copy jobs | None of 30 one-MiB chunks in the mold self-link were written solely by copy jobs | Hash after all writers finish |

Symbol bounds checks and the early NONE-relocation skip are semantic, not
tuning candidates: non-allocated relocation targets are not index-validated by
the parser, and NONE relocations must not resolve symbols.

## ELF links dominated by one symbol table (i9, 2026-12-20)

The Bevy dylib capture has 806,602 globals and a 200,556,516-byte string
table in one object. Its anonymous LLD version script lists 806,601
exports. Scheduling whole files across the pool leaves long serial scans
in this link. Split large string searches, metadata hashing and the
one-pass archive root scan within an object. The latter must collect
references in input order. A version check can skip the lazy index if one
anonymous node lists only defined exact globals, no exact locals and no
C++ patterns. Missing names and assignments that can conflict still need
the full diagnostic pass.

Bevy imports 775,544 of 994,785 globals. In LLD mode with no explicit
insertion ranks, dense import sorts can use the existing file ranks
directly. Both these ranks and the sparse positions put the first mention
first and absent IDs last. Keep the sparse path for fewer than 16,384
imports or less than one quarter of all globals. Zed, for example, needs
only 682 imports among 2,193,517 globals.

Core i9-14900K, plain release at b394ad5d70, ten interleaved fresh
links with warm inputs, automatic threads, fork mode and the linker cache
disabled. Standalone `bald-elf` took 1,147 to 881 ms on Bevy (paired
time change -23.0%, 95% interval -24.1 to -21.8%). Zed took 616 to
625 ms (+0.2%, -1.5 to +1.9%). In multi-format `bald` with the ext4
write change on both sides, Bevy took 1,156 to 879 ms (-24.0%).
The outputs matched byte for byte.

With both changes against stock multi-format `bald`, four separate
`--stats` rounds put Bevy expansion at 153 to 43 ms, extraction at
186 to 136 ms and layout at 331 to 209 ms. Resolution itself rose from
92 to 104 ms. Writing still took 337 ms, down from 528 ms.

### Separating the Bevy gains on the release source

43ea6f4848 replaced full file ranks with sparse lookups to spare links
like Zed a full table. On Bevy it cost 4.7% (95% interval +3.6 to
+5.9%), 1,129 ms on its parent 391e6f4eb8 and 1,182 ms on the commit.
Neither Zed nor rustc-driver moved conclusively in this comparison.

To isolate the two parts of 6a10536a84, I applied just its production
edits to the `v1.1.0` source (52edc58b9e), with the earlier file and
type paths. Bevy took 1,180 ms unmodified, 1,114 ms with dense ordering
alone, 963 ms with the scan and diagnostic changes alone, and 897 ms
with both. The scans and diagnostics saved 18.5% (17.1–19.8%) even
with the release's sorting code. Dense ordering recovered a separate
loss. Both experiments used multi-format `bald`, 12 balanced rounds
under the same full-link conditions as above, with identical Bevy
output. The percentages use paired log ratios and 95% intervals.

## Merge-fragment lookup windows

`FRAG_BUCKET_SHIFT`, one-worker total link instructions:

| Shift | W5 | W6 | W8 | W10 |
|---:|---:|---:|---:|---:|
| 4 | 47,724,859 | 377,321,713 | 446,377,776 | 571,213,960 |
| 5 | 46,769,048 | 377,208,146 | 446,254,161 | 562,001,359 |
| 6 | 46,292,092 | 377,269,763 | 446,326,200 | 559,688,300 |
| 7 | 46,159,427 | 377,523,239 | 446,572,134 | 562,809,615 |
| 8 | 46,324,130 | 378,071,582 | 447,145,371 | 571,913,751 |

Six favored the most merge-heavy workload; the others were flat. Retuning
needs more than one workload.

## Recording a large ELF relink cache (Ryzen 9 7950X3D, 2026-12-21)

With automatic Linux scheduling outside an inherited jobserver, the
capacity query returned one after releasing the load gate. That left
one CPU to fingerprint all inputs and write a cache of 697 MiB on Zed
and 603 MiB on Bevy. Sample current spare capacity after release.
Keep one worker if the machine is full or the reading fails. The cache
writer already caps itself at 16 threads and adds at most one helper
per 4 MiB. Build jobserver tokens still go back at the same point.

Warm inputs and ext4. Each pair started from separate empty default
caches, linked once, timed the second link that records the cache, then
required a null link without changing the image. Outputs matched across
arms at each stage. Order-balanced pairs against the new native zstd
build, two each for Zed and Bevy and four for Mold and rustc-driver.
Values are medians in milliseconds. Completion includes draining the
child that records the cache.

| Second link | Forked parent | Forked completion | `--no-fork` |
| --- | ---: | ---: | ---: |
| Zed debug | 884 → 892 | 3,273 → 1,406 | 3,223 → 1,323 |
| Bevy dylib | 1,088 → 1,100 | 2,842 → 1,532 | 2,901 → 1,483 |
| Mold debug | 175 → 174 | 424 → 261 | 431 → 261 |
| rustc-driver | 99 → 98 | 275 → 148 | 280 → 144 |

These gains belong to cache completion, which a subsequent link can
wait on. The forked parent still returns at about the same time. In
separate edit histories, updates to a retained global continued to
patch in roughly 10 ms in Zed, while an unrecorded local-only input
forced a full link. All four programs matched across seven states
each for both types of edit, including reverting to the original data.

The table uses the initial 16-worker ceiling. Two no-fork diagnostic
pairs found 15%, 12% and 33% higher CPU time on Zed, Bevy and Mold
respectively. In an explicit incremental link with the same automatic
pool, a separate sweep of cache widths 4, 8, 12 and 16 found that eight
cut total CPU time by 11% on Zed, 10% on Bevy, 14% on Mold and 13%
on rustc-driver relative to 16. Wall time changed by +2%, +1%, +3%
and −2% respectively. Four cost 14–21% on the large Rust links.
Use eight as the new ceiling when sampling load after release.

Repeating the second-link test with the eight-worker ceiling in two
pairs per link gave 3,294 → 1,419 ms for Zed, 2,901 → 1,572 ms for Bevy,
441 → 269 ms for Mold and 273 → 151 ms for rustc-driver at completion.
In two no-fork diagnostic pairs CPU time increased by 3% on Zed, 4% on
Bevy and 19% on Mold.

### Explicit worker limits during cache recording (Ryzen 9 7950X3D, 2026-12-21)

With an explicit worker count the scoped work outside Rayon could
still use all allowed CPUs. In particular, a one-worker incremental
Mold link started three batches of 15 cache helpers. Bound scoped work
by the explicit worker limit too. In a separate trace of the fresh
incremental link, total thread creations dropped from 49 to 3 with
`--threads=1` and from 60 to 24 with `--threads=4`.

Two order-balanced pairs per setting on the second Mold debug link,
warm ext4, `--no-fork`. With `--threads=1`, elapsed time went from
775 to 926 ms and CPU time from 1,902 to 1,181 ms. `BALD_THREADS=1`
gave 770 → 937 ms and 1,893 → 1,193 CPU ms. With `--threads=4` the
corresponding times were 366 → 378 ms and 2,128 → 1,491 CPU ms.
Limiting the cache writer saves CPU at a cost in elapsed time under
small thread budgets. Overlapping work elsewhere in the linker still
contributes to total CPU time.

### Local-only objects in incremental ELF links (Ryzen 9 7950X3D, 2026-12-21)

The parse cache skipped loose files without global names. This also
lost the placement record needed to prove an edit confined to a local
section. When recording incremental links, keep files with a symbol
table even if only the null entry is present. Use the same condition
for lookup and recording. All existing fingerprint, output and patch
validation still applies. Links without incremental recording keep
the old filter.

Added a small assembler object to each captured application link. Its
retained read-only section contains one local symbol and an eight-byte
value. Linked with `--incremental --stats`, changed that value, then
timed two order-balanced pairs of further changes including restoring
the original value. These are synthetic data edits in real links.
Median milliseconds on warm ext4, against the 16-worker automatic
cache prototype. All edited images matched the full-link control,
including their build IDs. Each following unchanged link had to
reuse the output without rewriting it.

| Application | Parent | Completion |
| --- | ---: | ---: |
| Zed debug | 849 → 9.2 | 1,135 → 19.9 |
| Bevy dylib | 1,151 → 42.6 | 1,511 → 53.5 |
| Mold debug | 157 → 5.3 | 238 → 15.2 |
| Mold with zlib output | 325 → 5.2 | 420 → 15.5 |
| rustc-driver | 98 → 7.3 | 180 → 17.9 |

The same edit with a hidden global already patched in both versions
(about 5 ms on Mold and 7 ms on rustc-driver). Separate histories for
the GNU and LLD drivers on x86-64, i386, AArch64, RV64 and big-endian
PPC64 matched 308 clean links. They included data and relocation edits,
growth, changed binding, garbage collection, stripping, compression,
CREL and reversions. Only some histories could patch.

Two more pairs on the version with the eight-worker ceiling gave
871 → 9.7 ms on Zed and 157 → 5.4 ms on Mold for the parent. Including
cache completion, the times were 1,165 → 19.8 ms and 241 → 15.4 ms.

### Section names in ELF fingerprints (Ryzen 9 7950X3D, 2026-12-21)

A profile of the Zed debug link attributed over half the cycle samples
in fingerprint recording's section walk to scanning section names for
NUL, including a second scan to check for text padding. Most of a long
mangled suffix never enters any decision. Check prefixes directly in
the validated name table and include the terminator for exact names.
The ELF view checks the final NUL. An out-of-range name offset still
matches nothing. There is no change to the bytes hashed or cached.

Fresh `--incremental --no-fork` links on warm ext4, against the build
with local-only records. Four order-balanced pairs each for Zed and
Bevy and two for the others. Zed debug took 1,346 → 1,269 ms (−5.7%,
paired interval −7.1% to −4.3%). That change cleared the 5% Holm test
for a gain above 1% across these five cases. The other intervals
included zero. Bevy dylib took 1,631 → 1,628 ms, Mold debug 252 → 250 ms,
rustc-driver 171 → 162 ms and Zed with two workers 4,405 → 4,141 ms.
Outputs matched between builds and subsequent unchanged links reused
the output. Two separate diagnostic pairs per application recording
the cache on a second no-fork link found 16%, 8% and 4% fewer
instructions on Zed, Bevy and Mold. Total CPU time fell by 4% on Zed
and changed little on Bevy and Mold.

### Reused ELF outputs on one cache domain (Ryzen 9 7950X3D, 2026-12-21)

The process inherits all 32 CPUs, but this linker's cache placement
can narrow a worker to 16 logical CPUs with two threads per core.
The comparison policy accepted 16 workers on the full SMT mask and
declined them after placement. Zed consequently prepared the output
for comparisons, then wrote the entire image. Use the existing bounded
comparison writer for 12 or 16 workers on the narrower mask too.
Check the inherited mask and the file length. A first incremental
recording can grow the output and move almost every contribution.

Warm ext4, cache off, relinking over the existing file. Same executable
or shared object bytes in each arm. Against the section-name change,
four order-balanced pairs per application in the first table with a
128 MiB lower cutoff. Milliseconds are medians, percentages are from
the paired ratios.

| Reused output | Parent | Parent change | Completion change |
| --- | ---: | ---: | ---: |
| Zed debug | 767 → 678 | −11.4% | −10.7% |
| Mold debug | 135 → 128 | −4.6% | −2.7% |
| Clang release | 96 → 86 | −9.5% | −9.2% |
| rustc-driver | 92 → 94 | +2.2% | −4.6% |

Two pairs each on Blender, Clang, Firefox and ClickHouse debug with
`--strip-debug` gave 7%, 7%, 3% and 8% lower foreground times.
Bevy dylib above 2 GiB and the kernel with 24 workers were controls.
Only Zed cleared the 5% Holm test for a gain above 1% on both clocks
across these ten cases. In two separate no-fork diagnostic pairs,
Zed's write phase fell from 321 to 246 ms and its write faults from
415,244 to 99,236. Total CPU time fell by 1% on Zed and rose by 2%
on Mold.

Keep the new route to 192 MiB through just under 2 GiB. The smaller
rustc-driver showed no foreground gain. Trying all worker counts
made the one-worker Mold link slower and offered little at two or
four. A second default link recording the cache grew the output on
Mold and Zed. The size check keeps the ordinary writer in those cases.

Two confirmation pairs at the final cutoff gave 767 → 702 ms for Zed,
129 → 123 ms for Mold and 93 → 85 ms for Clang release. Blender and
Clang with stripped debug were 8% and 6% quicker. These short checks
have wide intervals. Across 41 links on ext4 and tmpfs the output
matched a fresh control byte for byte, including changed relocations,
growth and shrinkage, and replacing every byte of the previous image
with a nonzero pattern before rebuilding on the same inode.

### Overlap single zlib streams with ELF layout (Ryzen 9 7950X3D, 2026-12-21)

A GNU ld kernel object has one long dependent stream for each compressed
debug section. With `--emit-relocs`, symbol resolution and the placement
of the retained relocation tables mostly need section sizes and alignment.
A trial that postponed only `.debug_info` still spent about 106 ms in
expansion. Include the other large streams and run them independently
from the start of preparation. Join through the existing per-section
cell on first use and check all original streams before writing, even
if the script discarded some. A serial decoder inside the cell avoids
waiting on the same pool from inside an initializer.

Use the overlap for a single standalone object at least 128 MiB with
at least four workers, for retained non-allocated `.debug_*` PROGBITS,
8 to 512 MiB decoded, at most 8× the compressed length. Exclude the
`78 01` header so Bald's sync-flushed streams keep their block parallelism.
A missing input or multiple pending inputs finish during expansion to
preserve the driver's collection of errors. A later bad header must
also leave an earlier bad stream first in the diagnostic.

Warm ext4, GNU Linux kernel link, fresh output, four balanced pairs
against the previous output comparison policy. The first three cases
disable the cache. Private empty caches and controls use two pairs.
All timed outputs matched byte for byte.

| Output | Parent ms | Paired change | Completion change |
| --- | ---: | ---: | ---: |
| zlib | 964 → 785 | −18.4% | −19.4% |
| uncompressed | 768 → 675 | −12.0% | −9.0% |
| zstd | 926 → 748 | −19.2% | −20.1% |
| zlib, private empty cache | 970 → 782 | −19.4% | −19.7% |
| zlib, four workers | 1317 → 1200 | −8.8% | −10.2% |
| zlib, two workers | 2110 → 2114 | +0.2% | −0.3% |

The first four cleared the 5% Holm test for more than 1% improvement
on both clocks across nine cases. The other three controls were within
1.4% on the foreground clock, with no clear change for stripped output,
a Bald zlib input, or dropping `--emit-relocs`. Two separate no-fork
diagnostic pairs put expansion at 371 → 11 ms for zlib output. Layout
includes the remaining wait, 243 → 420 ms. CPU time rose by 0.5% for
zlib and 2.8% for raw output.

Compared 144 small and large synthetic links across both driver modes,
including malformed streams, mixed headers, missing files, archives,
and discarded sections. Also corrupted six combinations of compressed
sections in the actual kernel object. The first diagnostic matched in
each case and failed kernel links produced no file.

### ELF recompression without retained relocations (Ryzen 9 7950X3D, 2026-12-21)

The same overlap pays when recompressing large zlib inputs even when
the final link drops the relocation tables. In a two-pair pilot on the
kernel replay without `--emit-relocs`, zlib and zstd output improved
10% and 12%. With raw output, expansion plus layout took 383 ms before
and 382 ms after in separate diagnostics. Keep that case on the ordinary
path. All other eligibility and validation rules above stay in place.

Against `0bf66a5080` on warm ext4 with fresh output. Four order-balanced
pairs with automatic workers and the cache disabled, two with a private
empty cache or four workers. Every timed output matched byte for byte.

| Kernel link without retained relocations | Parent ms | Paired change | Completion change |
| --- | ---: | ---: | ---: |
| zlib | 794 → 700 | −11.2% | −8.6% |
| zstd | 760 → 678 | −10.7% | −6.5% |
| raw control | 564 → 563 | −0.2% | −0.8% |
| zlib, private empty cache | 792 → 709 | −10.5% | −12.1% |
| zlib, four workers | 1055 → 961 | −8.9% | −5.8% |

Across seven comparisons, including stripped and retained-relocation
controls, automatic zlib and zstd cleared the 5% Holm test for more than
1% improvement on the parent clock. None cleared it on both clocks.
In two no-fork diagnostic pairs for zlib, expansion plus layout fell
from 457 to 377 ms with essentially unchanged total CPU time. The 144
synthetic comparisons and six corrupt kernel-object cases also matched
with compression requested and retained relocations disabled.

### Single-frame ELF zstd inputs (Ryzen 9 7950X3D, 2026-12-21)

The GNU objcopy kernel input has 225 MiB of `.debug_info` and 117 MiB
of `.debug_str` after decompression. The string table expands 10.3×.
Moving just the lower-ratio streams into layout serialized them behind
the string table. In four pairs that was 14% slower without retained
relocations. Changing just the decoder left expansion around 270 ms,
still waiting for the information stream.

With native zstd, overlap large streams up to 16× for at most 128 MiB
of output and up to 8× above that, under the same scheduling conditions
as zlib. A possible sequence of Bald frames stays in the parallel frame
decoder. Above 8× the native decoder grows the output incrementally
starting at 128 KiB, with an 8 MiB window limit. It must consume the
whole input, finish on a frame boundary and produce precisely the ELF
size. Other shapes and any error use the original decoder. The larger
scheduling range does not extend the allocation based only on the header.

In two direct pairs against just overlapping both streams, incremental
native decoding reduced foreground time by another 12% with zlib output
and 15% with raw output.

Against `1f534e1bb0` on warm ext4 with fresh output. Four balanced
pairs with automatic workers and the cache disabled, two for private
empty caches, explicit worker counts and controls. Timed outputs and
content IDs matched byte for byte.

| GNU objcopy zstd input | Parent ms | Paired change | Completion change |
| --- | ---: | ---: | ---: |
| kernel, zlib output | 842 → 691 | −17.9% | −15.6% |
| kernel, raw output | 714 → 589 | −17.3% | −14.8% |
| kernel, zlib without retained relocations | 685 → 595 | −12.6% | −11.8% |
| kernel, zlib and private empty cache | 830 → 690 | −16.9% | −16.4% |
| kernel, zlib and four workers | 1211 → 1140 | −5.9% | −5.8% |
| kernel, zlib and two workers | 1983 → 1991 | +0.4% | +0.4% |

Of eleven comparisons only raw kernel output cleared the 5% Holm test
for a gain above 1% on both clocks. The original zlib input, a Bald
multi-frame zstd input and a partial link moved by less than 3% on the
parent clock. Two separate no-fork diagnostic pairs for the first row
put expansion at 264 → 9 ms and layout including the wait at 214 → 313 ms.
Total CPU time rose 1.1% with zlib output and fell 1.7% with raw output.

Mean peak RSS fell from 2713 to 2472 MiB for zlib output and from 2469
to 2456 MiB for raw output in two additional no-fork pairs.

The 702 GNU objcopy zstd inputs from Mold also benefited in expansion.
A separate follow-up used four balanced pairs per driver with caching
off and two with private empty caches.

| Mold with zstd inputs | Parent ms | Paired change | Completion change |
| --- | ---: | ---: | ---: |
| GNU | 334 → 295 | −11.9% | −11.2% |
| LLD | 321 → 278 | −13.5% | −12.8% |
| GNU, private empty cache | 339 → 300 | −11.5% | −10.8% |
| LLD, private empty cache | 321 → 282 | −12.2% | −11.6% |

All four cleared the same Holm test on the parent clock and all except
GNU with a private empty cache on completion. Two diagnostic pairs
put expansion at 153 → 109 ms in GNU mode and 156 → 111 ms in LLD
mode, with 14% less total CPU time in both.

Cross-checks included 576 comparisons of single and multi-frame
inputs and high ratios, covering six architectures, both drivers,
malformed streams and ordering of errors. Six damaged kernel inputs
also kept the same diagnostics.

### Build IDs in compressed ELF partial links (Ryzen 9 7950X3D, 2026-12-21)

A partial link computes the build ID over its uncompressed image, with
the descriptor zeroed. It used to write every relocation table to that
image just to hash it, then write it again at its final offset. On
little-endian targets, keep native ELF64 RELA tables of at least 65,536
records as slices. Hash the bytes between them and the slices themselves
in file order. Only digest chunks spanning a boundary need a temporary
copy. Constant IDs need no hash, and SHA-256 retains the contiguous
path. This also lets a reused large compressed image on ext4 compare
tables at their final offsets.

Linux 6.8 vmlinux.o replay with `--build-id=sha1` added. Paired against
`1c92bfd015` on warm ext4 with automatic workers, four balanced pairs
for fresh and reused outputs with caching disabled, two for private
empty caches and controls. Outputs including build IDs matched exactly.

| Partial link | Parent ms | Paired change | Completion change |
| --- | ---: | ---: | ---: |
| GNU zlib, fresh | 622 → 552 | −11.8% | −9.8% |
| GNU zstd, fresh | 607 → 503 | −16.7% | −16.1% |
| LLD zlib, fresh | 671 → 614 | −9.3% | −8.9% |
| GNU zlib, reused | 605 → 438 | −27.7% | −28.1% |
| GNU zstd, reused | 574 → 385 | −32.5% | −31.5% |
| LLD zlib, reused | 647 → 499 | −22.6% | −21.8% |
| GNU zlib, private empty cache | 662 → 567 | −14.4% | −13.5% |
| GNU zstd, private empty cache | 613 → 504 | −17.7% | −16.3% |
| GNU zlib, two workers | 2226 → 2087 | −6.3% | −5.9% |
| GNU zlib, md5 | 650 → 563 | −13.4% | −13.1% |
| GNU zlib, explicit bytes | 628 → 542 | −13.7% | −13.2% |

Across 14 comparisons the three reused outputs and the shorter md5 ID
cleared a 5% Holm test for a gain above 1% on both clocks. Fresh GNU
zlib and zstd cleared it on the parent clock. Two-pair controls for
raw output (−0.3%), no ID (−5.4%) and LLD sha256 (+2.1%) were
inconclusive. In separate no-fork pairs, CPU time fell by 2.3% for
fresh GNU zlib and 4.7% for zstd. Mean peak RSS fell from 2578 to
2368 MiB and from 2696 to 2448 MiB respectively.

The large-table check compared 576 links across six targets, GNU and
LLD modes, one and four workers, raw, zlib and zstd output, and four
build ID choices (sha1, md5, explicit bytes and sha256). Each build ID
matched the corresponding raw partial link. Fifteen kernel relinks with
changed inputs, growing and shrinking relocation tables, changed IDs
and stale output bytes matched clean links.

### Reading compressed output for a debug index (Ryzen 9 7950X3D, 2026-12-21)

With `--gdb-index` and compressed debug sections the final pass inflated
the freshly encoded streams on one worker. On the zlib kernel link that
pass took 582 ms at 1.2 CPUs in a no-fork profile. About 505 ms fell
inside libdeflate's main loop. Use the same independent-block and
independent-frame decoders as ELF input expansion. Keep the existing
single-stream fallback, size and checksum checks, and section order.
The same section reader handles `--debug-names`.

Compared with `87d530f724` using fresh output on warm ext4 and automatic
workers. Kernel and Mold with caching off used four balanced pairs.
Other rows, private empty caches and controls used two. Timing includes
the whole link. The output bytes, build IDs and index diagnostics matched.

| With `--gdb-index` | Parent ms | Paired change | Completion change |
| --- | ---: | ---: | ---: |
| kernel, zlib | 1380 → 951 | −31.1% | −30.5% |
| kernel, zstd | 1117 → 855 | −23.0% | −22.0% |
| Mold, zlib | 832 → 475 | −41.8% | −40.1% |
| Mold, zstd | 665 → 389 | −41.0% | −39.2% |
| Zed, zlib | 1239 → 957 | −22.7% | −21.7% |
| Zed, zstd | 1177 → 905 | −23.1% | −21.9% |
| Clang, zlib | 11111 → 5888 | −47.0% | −46.2% |
| Clang, zstd | 8227 → 4666 | −43.3% | −42.2% |
| Bevy, zlib | 6163 → 4834 | −21.6% | −20.7% |
| Bevy, zstd | 5734 → 4647 | −19.0% | −18.1% |
| kernel, zlib and private empty cache | 1382 → 958 | −30.7% | −29.8% |
| Mold, zlib and private empty cache | 857 → 493 | −42.4% | −41.2% |

Across 16 comparisons both codecs on the kernel and Mold, Clang zlib
and Bevy zstd cleared the 5% Holm test for a gain above 1% on both
clocks with caching off. The remaining rows are descriptive. Two
kernel workers left zlib nearly level (+0.9%) and saved 5% with zstd.
Raw kernel and Mold controls moved by +1.3% and −0.3%.

Two diagnostic pairs per codec put the kernel's final debug pass at
583 → 171 ms for zlib and 367 → 112 ms for zstd. Separate no-fork
measurements put total CPU time up 7.8% and 3.4% respectively. On
Mold the same phase went from 527 to 171 ms and 393 to 142 ms, with
13.1% and 10.5% more CPU time.

Bevy produced a 1,444,481,260-byte index including its symbol table.
Zed, Clang and the kernel produced unit and address tables without
symbol entries. The kernel still warned about missing GNU pubnames.
The Mold inputs mix covered and uncovered units. Both builds warned
and omitted their incomplete index, so these rows measure the work
needed to reach that decision.

A further 144 links checked GNU and LLD modes, one and eight workers,
ELF32 and ELF64, both endiannesses, and six targets. Each had a large
range section and GNU pubnames. Both compressed formats yielded the
raw link's index, including its symbol entries.
Another 144 links exercised `--debug-names` with a large string
section. GDB itself read a type, initialized data and source location
from twelve x86-64 links covering embedded and separate debug data,
both drivers and both codecs plus uncompressed output.

### Retaining allocated bytes during debug splitting (Ryzen 9 7950X3D, 2026-12-21)

With `--separate-debug-file` a Zed trace showed a 1.41 GB read and
a 1.03 GB program write on top of the original link and 870 MB debug
file write. Stripping leaves allocated sections at their original
offsets. For a regular working image of at least 8 MiB, read through
a temporary mapping and skip that unchanged interval between the
headers and the new non-allocated sections. Count it for offsets and
alignment, then set the exact file length after writing the new tail.
Index requests and a failed mapping still use the buffered rewriter.

Compared with the code in `fb74af3457` on warm ext4, two pairs in
opposite orders per workload. These are descriptive whole-link times.
Automatic workers, fresh output and disabled caches unless indicated.
Every program and debug file matched the original byte for byte.

| With `--separate-debug-file` | Parent ms | Paired change | Completion change |
| --- | ---: | ---: | ---: |
| Mold | 1276 → 1041 | −18.4% | −19.1% |
| rustc-driver | 564 → 196 | −65.3% | −64.0% |
| Zed | 4713 → 2447 | −48.1% | −47.6% |
| Bevy | 6533 → 4273 | −34.6% | −34.5% |
| Clang | 11342 → 8921 | −21.4% | −21.1% |
| kernel, final | 2437 → 2102 | −13.7% | −15.7% |
| kernel, partial | 2789 → 2140 | −23.3% | −23.1% |
| Mold, private empty cache | 1376 → 1080 | −21.5% | −24.8% |
| Zed, private empty cache | 4959 → 2604 | −47.5% | −47.1% |
| Mold, replace prior output | 1363 → 1142 | −16.2% | −20.0% |
| Zed, replace prior output | 5054 → 2572 | −49.1% | −47.0% |
| Mold, zlib | 827 → 693 | −16.2% | −15.7% |
| Mold, two workers | 1712 → 1439 | −15.9% | −17.4% |
| Mold, also request a GDB index | 1380 → 1367 | −1.0% | +5.2% |

In two separate no-fork diagnostic runs per build Zed's debug pass
went from 3,979 to 1,738 ms. Peak RSS fell from 9,113 to 7,644 MiB and
total CPU time from 15.97 to 14.78 seconds. Mold used 301 MiB less
at peak and 8% less CPU time. The kernel partial link saved 281 MiB
and 8% CPU time.

A further 432 links covered six targets, GNU and LLD modes, both
byte orders, both ELF classes and one and eight workers. They checked
both files, diagnostics and the debuglink CRC against an independent
calculation for raw, zlib and zstd output, including retained relocations,
partial links and GDB indexes. GDB read a source line, type and value
via the debuglink with both drivers and all three encodings.

### Rust name discovery for `--gdb-index` (Ryzen 9 7950X3D, 2026-12-21)

A Rust unit usually resolves a name through parents in the same unit.
Keep parent indices local, translate only the ones the index needs and
read local entries directly. A foreign origin still uses the global
offset index and the referenced unit's scope. Use a slot per local
entry for memoization and store resolved values only as needed. Derive
the unit from the batch and keep the parent and origin in one word each,
with the origin presence flag alongside the other flags.

Fresh links on warm ext4 with caching disabled compared with the
index path in `fb74af3457`. Four balanced pairs for the uncompressed
Bevy link at automatic width, two for each other row. Whole program
bytes matched, including Bevy's 1,444,481,260-byte symbol index.

| With `--gdb-index` | Parent ms | Paired change | Completion change |
| --- | ---: | ---: | ---: |
| Bevy, raw DWARF | 3667 → 3130 | −14.6% | −14.8% |
| Bevy, zlib | 4773 → 4260 | −10.8% | −11.7% |
| Bevy, zstd | 4543 → 4034 | −11.2% | −11.4% |
| Bevy, raw DWARF and four workers | 6928 → 5562 | −19.7% | −19.4% |
| rustc-driver | 111 → 110 | −1.3% | −1.6% |
| Zed | 782 → 778 | −0.4% | −0.7% |

The automatic raw and zstd rows cleared 5% Holm for gains above 1%
on both clocks across six comparisons. The four-worker estimate had
a wide interval (−56% to +45%). The last two controls lacked the large
Rust symbol table and their intervals included zero.

Two separate no-fork diagnostic runs per build on Bevy put the final
debug pass at 2,669 → 2,094 ms, peak RSS at 24,370 → 21,827 MiB and
whole-link CPU time at 56.38 → 47.59 seconds. Local indexing and the
slot cache alone gave 2,250 ms, 23,559 MiB and 49.53 CPU seconds.
The remainder came from the smaller nodes and removing the per-entry
unit lookup.

### Reading debug sections directly for a split file (Ryzen 9 7950X3D, 2026-12-21)

The mapped split still assembled one large second image. Keep the
headers, rewritten tables, small body bytes and padding together.
For unmodified non-allocated sections of 64 KiB or more, record a
slice of the input and its position among the owned bytes. Feed the
same ordered pieces to the CRC and to the side-file writer, then
drop the mapping before updating the program. The contiguous
`split` API used by other callers still returns the complete files.

Compared with the split in `442649ac77`, two fresh pairs in opposite
orders per row on warm ext4. Automatic workers and caching off unless
indicated. These whole-link estimates are descriptive. All links
matched both program and debug file bytes.

| With `--separate-debug-file` | Parent ms | Paired change | Completion change |
| --- | ---: | ---: | ---: |
| Mold | 1018 → 609 | −40.1% | −40.3% |
| rustc-driver | 192 → 171 | −11.1% | −13.6% |
| Zed | 2451 → 1752 | −28.5% | −28.0% |
| Bevy | 4279 → 2554 | −40.3% | −40.0% |
| Clang | 8787 → 5070 | −42.3% | −41.4% |
| kernel, final | 1992 → 1969 | −1.2% | +0.6% |
| kernel, partial | 1977 → 1562 | −21.0% | −20.8% |
| Mold, private empty cache | 1017 → 619 | −39.1% | −40.5% |
| Zed, private empty cache | 2449 → 1749 | −28.6% | −28.2% |
| Mold, replace prior output | 1030 → 622 | −39.6% | −35.9% |
| Zed, replace prior output | 2468 → 1755 | −28.9% | −26.2% |
| Mold, zlib | 648 → 513 | −20.8% | −20.1% |
| Mold, two workers | 1337 → 948 | −29.1% | −29.9% |
| Mold, also request a GDB index | 1265 → 1262 | −0.2% | +4.5% |

Across two no-fork diagnostic runs per build, the debug pass on Mold
went from 904 to 481 ms. Its minor page faults fell from 276,000 to
14,000 and peak RSS from 2,490 to 1,932 MiB. On Zed the pass went from
1,725 to 1,046 ms, minor faults from 703,000 to 245,000 and peak RSS
from 7,649 to 6,922 MiB. The compared builds came from adjacent
diagnostic sweeps. A separate prototype that distributed only the CRC
across workers, while retaining the complete copy, left Mold and Zed
within 2% of their original times.

In the kernel final link 343 MiB of the input belonged to a single
`.rela.debug_info` table. It still went through symbol renumbering,
so the borrowed slices skipped much less of this file.

### Unchanged relocation tables in a debug file (Ryzen 9 7950X3D, 2026-12-21)

Splitting still allocated a new copy of each non-allocated RELA table
and rewrote every record, even when the symbol indices did not change.
Symbols stay in order as sections are stripped. If the count is equal,
the index map is the identity. Check ELF64 RELA symbol bounds directly
in the input and keep a valid table as a slice. Invalid indices still
take the full pass that substitutes symbol zero. This also applies to
the debug file, which retains nearly all sections and symbols.

Two balanced pairs per workload with `--separate-debug-file` against
the preceding split implementation, fresh warm ext4 links without
caching. The estimates are descriptive. All programs and side files
matched byte for byte.

| With `--separate-debug-file` | Parent ms | Paired change | Completion change |
| --- | ---: | ---: | ---: |
| kernel, final | 1978 → 1325 | −33.0% | −34.1% |
| kernel, final with raw DWARF | 1913 → 1305 | −31.8% | −29.7% |
| kernel, partial | 1584 → 1139 | −28.1% | −27.8% |
| Mold, retain relocations | 906 → 786 | −13.2% | −13.0% |
| Mold, retain relocations and compress | 783 → 631 | −19.4% | −19.0% |
| Mold, default | 609 → 613 | +0.8% | +0.7% |
| kernel, final with two workers | 3276 → 2616 | −20.2% | −20.5% |

Two no-fork diagnostic runs per build put the kernel's final debug pass
at 1,226 → 563 ms. Peak RSS fell from 3,965 to 2,726 MiB and whole-link
CPU time from 9.06 to 8.42 seconds. On the partial link the same phase
went from 1,087 to 626 ms and peak RSS from 2,966 to 2,365 MiB.

### Splitting after an index pass (Ryzen 9 7950X3D, 2026-12-21)

Indexing can change allocated bytes, including the build ID.
Start with a borrowed view of the working image and switch to an
owned one when an index actually changes it. Stream the debug file
from the result. For a transformed image, retain a suffix of the
allocated prefix only after comparing it exactly with the working
file, in 64 KiB chunks from the end. Write any differing chunk and
everything before it. If the image was never changed, no comparison
is needed.

Two fresh pairs per workload in opposite orders on warm ext4, automatic
workers and caching off. Whole-link times compare with the split
implementation in `c75d9d1ed3`. Both files were byte-identical.
The row labels indicate requested options. Mold omitted the incomplete
GDB index and had no `.debug_names` to merge. The estimates for the
compressed Mold link and kernel partial link include zero.

| With `--separate-debug-file` | Parent ms | Paired change | Completion change |
| --- | ---: | ---: | ---: |
| Mold, GDB | 1357 → 654 | −51.8% | −51.2% |
| Mold, zlib and GDB | 1084 → 976 | −10.0% | −9.1% |
| Mold, DWARF names | 1328 → 645 | −51.4% | −50.7% |
| Zed, GDB | 6109 → 2996 | −50.9% | −50.7% |
| kernel, final and GDB | 2717 → 2128 | −21.7% | −23.3% |
| kernel, partial and GDB | 1196 → 1173 | −1.9% | −1.9% |

The 432 additional index-and-split checks used more than 8 MiB of
allocated content to exercise the mapped path even with compressed
output. They covered both ELF classes and byte orders, six targets,
one and eight workers and both GNU and LLD modes. The GDB tests also
requested both indexes together. The DWARF 5 fixtures included real
name contributions to merge. Program and debug bytes, diagnostics
and debuglink CRCs matched the prior implementation.

### Reusing relocated bytes for a compressed GDB index (Ryzen 9 7950X3D, 2026-12-21)

With `--gdb-index` alone, keep the relocated input to a fresh,
multi-shard compression until the index pass can borrow it. Match
the decoded length and every encoded byte, including the header,
against the section in the completed image. This also covers
duplicate names, script placement and late writes. Any mismatch
takes the ordinary decoding path. Exclude explicit incremental
compression, single streams and sections beyond the decoder's
size limit. Keep at most one buffer per index input. Name discovery
may skip the optional string and line tables, so limit each of those
to 512 MiB. An uncapped trial kept Bevy's 805 MiB string table with
no clear elapsed-time benefit.

Whole-link times against `ce3a350dc3` on warm ext4 with fresh output,
automatic workers and caching off unless shown. Kernel and Mold used
four balanced pairs with caching off. Other rows used two.

| With `--gdb-index` | Parent ms | Paired change | Completion change |
| --- | ---: | ---: | ---: |
| kernel, zlib | 959 → 852 | −10.8% | −11.8% |
| kernel, zstd | 865 → 822 | −4.8% | −6.0% |
| Mold, zlib | 475 → 349 | −27.2% | −26.6% |
| Mold, zstd | 402 → 306 | −23.6% | −22.6% |
| Zed, zlib | 948 → 936 | −1.2% | +0.3% |
| Zed, zstd | 908 → 889 | −2.1% | −2.2% |
| Clang, zlib | 5759 → 4580 | −20.5% | −19.8% |
| Clang, zstd | 4549 → 3941 | −13.4% | −12.4% |
| Bevy, zlib | 4453 → 4036 | −9.4% | −7.8% |
| Bevy, zstd | 4115 → 3739 | −9.1% | −7.2% |
| kernel, zlib and private empty cache | 972 → 868 | −10.7% | −7.3% |
| Mold, zlib and private empty cache | 528 → 348 | −34.0% | −32.9% |

Across 17 timings, both Mold codecs and the zlib kernel with caching
off cleared the 1% margin on both clocks with Holm correction.
Treat the other changes as descriptive. Zed was close either way.
At two workers the zlib kernel took 2686 → 2156 ms and Mold took
1706 → 1181 ms. The raw controls and the combined split-file path
do not retain compression inputs.

Separate stats and no-fork counter runs put the zlib index pass at
161 → 54 ms on the kernel and 170 → 13 ms on Mold. Total CPU fell
13% and 21% respectively. With zstd the CPU reductions were 6% and 14%.
Retaining original bytes can increase peak RSS. Two opposite-order
no-fork zlib runs measured 2615 → 2851 MiB on the kernel,
2211 → 2223 MiB on Mold, 22680 → 23148 MiB on Bevy and
32049 → 32281 MiB on Clang.

All output bytes matched. Bevy still had a full symbol table.
Clang, Zed and the kernel had unit and address tables only. The
kernel warning and Mold's warning and omission of the incomplete
index persisted. Cross-checks covered 144 links with caching off
and 144 explicit incremental links, both ELF drivers, one and eight
workers, six targets, both byte orders and both codecs plus raw
DWARF. GDB read types, values and functions from 48 Rust DWARF 4/5
links and read data and source locations from twelve C links.

### Writing a separate debug file on Linux ext4 (Ryzen 9 7950X3D, 2026-12-21)

Only on a fresh regular staging file for `--separate-debug-file`, reserve
the output extent before mapping it for disjoint writes. Process up to
128 MiB at a time with at most eight writers per window. For small files
(below 16 MiB), one worker, direct destinations and other filesystems,
continue writing in order. A failed reservation or mapping also falls
back. Mapped writes leave the file cursor at zero even if earlier windows
succeeded.

Two pairs, opposite orders, warm ext4, caching off and automatic workers
unless shown. Compare the whole link against `ce3a350dc3`. Both files
matched byte for byte, including their build IDs and the debuglink CRC.

| Split file | Parent ms | Paired change | Completion change |
| --- | ---: | ---: | ---: |
| Mold | 617 → 444 | −28.1% | −27.3% |
| rustc-driver | 172 → 164 | −4.6% | −4.4% |
| Zed | 1749 → 1488 | −14.9% | −14.6% |
| Bevy | 2588 → 2021 | −21.9% | −21.5% |
| Clang | 5407 → 4027 | −25.5% | −23.9% |
| kernel, final | 1407 → 1202 | −14.6% | −11.0% |
| kernel, partial | 1236 → 1026 | −16.9% | −16.8% |
| Mold, private empty cache | 646 → 462 | −28.6% | −27.8% |
| Zed, private empty cache | 1823 → 1567 | −14.1% | −13.8% |
| Mold, replace prior output | 652 → 471 | −27.8% | −23.1% |
| Zed, replace prior output | 1827 → 1590 | −13.0% | −11.5% |
| Mold, zlib | 535 → 496 | −7.3% | −7.1% |
| Mold, two workers | 970 → 917 | −5.5% | −5.5% |
| Mold, also request a GDB index | 654 → 466 | −28.8% | −28.1% |
| Mold, zlib and GDB index requested | 966 → 860 | −11.0% | −9.9% |
| Zed, two workers | 3842 → 3807 | −0.9% | −0.8% |
| kernel, partial, two workers | 2736 → 2657 | −2.9% | −2.7% |
| Mold, four workers | 731 → 607 | −17.0% | −16.7% |
| Zed, four workers | 2322 → 2108 | −9.2% | −9.3% |
| kernel, partial, four workers | 1746 → 1489 | −14.6% | −14.4% |

These are short comparisons. Only the Mold replacement cleared
the 1% margin on the parent clock after Holm correction across
20 comparisons. None cleared it on the completion clock. Mold still
warned and omitted the incomplete GDB index. Both kernel commands
request zlib compression.

Two opposite-order no-fork diagnostic runs put Clang's split phase
at 3131 → 1908 ms. Mapping its complete 3928 MiB debug file in a
four-writer trial raised peak RSS by 3867 MiB. The bounded version
raised it by 86 MiB. It took 6% more CPU overall. The partial
kernel's peak rose 104 MiB at 9% extra CPU, and Mold's rose
127 MiB at 15% extra CPU. A trial without the writer cap took
about 60% more CPU on the partial kernel.

Two sets of 432 cross-target links compared both files and checked
the CRC independently. The larger fixture used a 20.8 MB uncompressed
range list. Additional checks covered 144 links with DWARF 5 name
contributions, twelve GDB reads and 156 file-handling runs, including
standard output, aliases, missing directories and `/dev/full`.
A system-call trace confirmed that eight workers used the mapped path
on ext4, while one worker and tmpfs used the sequential path. Forcing
the side file's reservation to fail with `ENOSPC` or `EOPNOTSUPP`,
and separately failing the third mapping with `ENOMEM` after the first
128 MiB of a section, all yielded both original files byte for byte.

### Rejected candidates in ELF identical code folding (Ryzen 9 7950X3D, 2026-12-21)

A section can pass the initial filter and then fail the exact candidate
builder. For example, LLD mode excludes functions with language-specific
exception data. Their IDs must stay distinct so relocations in callers
can still identify them. The old code gave every rejection the same
seed. Partitioning had to walk one collision chain, comparing every
pair on one worker. On Zed, 259,085 out of 1,660,060 candidates were
rejected. That gives about 33.6 billion comparisons. A sample during
the stall found all 795 user-mode cycle samples in partitioning and the
candidate equality closure.

Use the rejected section's index as the input to the existing hash
mixer. It spreads indices across shards. Eligible sections keep their
seeds. Hashes only select candidates for the exact comparison. Neither
the eligibility rules nor the final class IDs change.

Whole-link times against `7ff77f3728`, two opposite-order pairs on warm
ext4, fresh outputs, automatic workers and caching off. Both Chrome
captures request ICF. The other rows add `--icf=all` to the given link.
Counts come from separate diagnostic runs.

| Link | Rejected | Parent ms | Paired change | Completion change |
| --- | ---: | ---: | ---: | ---: |
| Zed | 259,085 | 94367 → 1219 | −98.7% | −98.7% |
| ClickHouse release | 153,781 | 33815 → 805 | −97.6% | −97.5% |
| Bevy | 87,340 | 11915 → 1246 | −89.5% | −89.2% |
| rustc-driver | 26,548 | 1145 → 122 | −89.3% | −88.0% |
| Blender release | 18,125 | 613 → 196 | −68.1% | −65.8% |
| PyTorch release | 18,913 | 672 → 153 | −77.3% | −74.2% |
| Mold debug | 103 | 174 → 165 | −5.3% | −2.7% |
| Godot release | 583 | 111 → 115 | +3.6% | +1.9% |
| Clang release | 0 | 125 → 124 | −0.7% | −0.8% |
| Firefox release | 17 | 229 → 229 | −0.1% | +0.4% |
| Chrome x86-64 | 413 | 1022 → 988 | −3.3% | −3.4% |
| Chrome AArch64 | 394 | 1233 → 1229 | −0.4% | −0.4% |

| Additional links | Parent ms | Paired change | Completion change |
| --- | ---: | ---: | ---: |
| rustc-driver, ICF all, private empty cache | 1156 → 122 | −89.4% | −88.1% |
| rustc-driver, ICF all, four workers | 1162 → 187 | −83.9% | −82.6% |
| rustc-driver, ICF safe | 103 → 104 | +0.7% | +0.1% |
| rustc-driver, original command | 93 → 94 | +1.0% | +1.6% |
| Blender release, ICF all, private empty cache | 612 → 201 | −67.1% | −65.6% |
| Blender release, ICF all, four workers | 702 → 309 | −56.0% | −54.6% |
| Blender release, ICF safe | 184 → 181 | −2.0% | −1.9% |
| Blender release, original command | 168 → 170 | +1.6% | +1.1% |
| Zed, original command | 753 → 758 | +0.7% | +0.8% |

All output bytes matched. These are short measurements of a scaling
problem. Of 21 comparisons, ClickHouse, the three `--icf=all` cases on
rustc-driver and four-worker Blender cleared a 1% margin on both clocks
after Holm correction. Zed's individual pairs were 94.37 → 1.16 s and
94.37 → 1.28 s. Its original command does not select this mode.

An x86-64 input with one identical function per section and an LSDA
on every function reproduced the growth in the LLD driver. Mean ICF
phase in ms for two runs in opposite order with eight workers, stats
and no fork. Every excluded function kept a distinct address.

| Functions | Before | After |
| ---: | ---: | ---: |
| 4,096 | 22.8 | 1.0 |
| 8,192 | 87.2 | 1.5 |
| 16,384 | 322.2 | 1.8 |
| 32,768 | 1282.1 | 3.3 |
| 65,540 | 5937.0 | 7.7 |

Another 108 checks compared exact bytes and diagnostics across GNU
and LLD modes, safe and all ICF, one and eight workers and six ELF
targets. The large x86-64 cases exercised both partition algorithms.
Callers of different rejected functions stayed distinct. Callers with
the same target could still fold.

### First refinement of ICF classes (Ryzen 9 7950X3D, 2026-12-21)

The first refinement used to find shared classes, hash all their members
and write them all back. The initial comparison has already established
exact static equality. Each class keeps its earliest member and all
members that still match it. Only the rest need hashing and partitioning
within their old class. Exactly these nodes change ID, including any
that become singletons. Keep the reverse dependency worklist for later
rounds. This also removes the first pass's unsafe parallel writeback.
The partition code is shared with Mach-O and PE.

Against 58cbe83fcb, two opposite-order diagnostics with
`--stats --no-fork` put ICF at 208 -> 197 ms and 219 -> 208 ms on
Chrome release x86-64 and AArch64 respectively. With `--icf=all`
added, Zed debug went from 375 to 357 ms in ICF, Bevy from 203 to
191 ms and rustc-driver from 27 to 26 ms. In four balanced pairs of
ordinary cache-off links, the eight whole-link estimates ranged from
0.6% to 2.1% faster. Only ClickHouse release with `--icf=all` had a
paired 95% interval excluding zero before multiple comparisons
(0.8–3.3% faster). Treat these as small effects. Four-worker controls
were inconclusive. Outputs matched byte for byte, including GNU and
LLD tests on six ELF targets with rejected functions and references
to them.

### Earlier exception-table exclusions in ELF ICF (Ryzen 9 7950X3D, 2026-12-21)

LLD folding excludes functions with an LSDA in any CIE augmentation.
Test that before allocating the targets and resolving the function's
relocations. Keep the candidate ID so references to an excluded function
still identify that exact function. Only GNU folding looks up named
exception tables by function suffix. Keep the bare-table check in both
modes and compare the remaining call frame information as before.

Against the first-pass change (4100757292), two opposite-order
`--stats --no-fork` diagnostics with `--icf=all` put ICF at 333 -> 306 ms
for Zed debug, 152 -> 138 ms for ClickHouse release, 192 -> 183 ms for
Bevy and 26 -> 23 ms for rustc-driver. Overall CPU time was mixed.
In four paired cache-off links, whole-link estimates for the first two
were 2.8% and 4.3% faster, both intervals spanning zero. Blender release
with the same option measured 3.5% faster (unadjusted paired 95% interval
0.2–6.6% faster). Bevy and Chrome release x86-64 and AArch64 were within
1% either way. Treat the whole-link figures as descriptive. Output
bytes matched, including six-target GNU and LLD comparisons with
functions referring to rejected candidates.

### Probing a rebuilt archive twice during one ELF relink (Ryzen 9 7950X3D, 2026-12-21)

A Rust edit rewrites its crate's rlib even when one member changes. A
null or in-place probe can hash the archive, decline the edit and then
the ELF re-placing proof opens and hashes it again. Pass the original
digest and member hashes through the link's existing digest store.
Reuse is limited to complete raw mappings of the same opened Linux file
generation. Conflicting hashes, an unverified clock, recent writes or a
different file at the path still require hashing. The next invocation
starts without these hints.

Captured the inputs at the first 24 edits plus the base of each pinned
December Cargo series, then replayed them without compilation, on warm
ext4. Restored the Rust name changes, including empty raw-dylib search
directories, and rotated the two incremental links each step. Reversed
the order in a second pass starting with fresh private caches. The
baseline was 58cbe83fcb, the candidate also included the two subsequent
ICF changes (neither command folds). All 96 paired edit outputs matched
byte for byte. Each passed its commit's Ruff fixture checks or
rust-analyzer highlight and parse checks against the full build.

In Ruff 15 of 24 edits each time took the small patch route with a
17 MiB archive. Across both passes their proof time was 219 -> 193 ms,
parent 336 -> 315 ms (24 of 30 faster) and completion 616 -> 595 ms.
Including all edits, parent totals were 1397 -> 1368 ms and completion
2427 -> 2418 ms. Rust-analyzer's analogous archive was 108 MiB, already
past the 64 MiB limit of the first probe. Its 48 relinks took
5792 -> 5757 ms through parent exit and 7583 -> 7530 ms to completion.
Treat these totals as descriptive. They exclude the starting link and
include recording the cache on the first relink.

### Computing the ELF debuglink CRC (Ryzen 9 7950X3D, 2026-12-21)

With `--separate-debug-file`, compute the CRC of large borrowed pieces
using the link's workers. Each right branch starts from an empty CRC.
Combining with the left prefix in order includes all earlier pieces
exactly once. Keep the serial path for pieces up to 1 MiB, a single
worker and the standalone split API.

Whole links against `58cbe83fcb`, warm ext4, caching off, automatic
workers unless shown. Four pairs, two each for Clang and two-worker
controls. Both output files matched byte for byte.

| Split file | Parent ms | Paired change | Completion change |
| --- | ---: | ---: | ---: |
| Mold | 460 → 417 | −10.0% | −9.5% |
| rustc-driver | 159 → 154 | −2.9% | −3.0% |
| Bevy | 2127 → 2043 | −4.5% | −3.7% |
| Zed | 1530 → 1475 | −3.3% | −3.9% |
| Clang | 4189 → 3984 | −4.9% | −4.8% |
| kernel, final | 1209 → 1183 | −1.9% | −3.9% |
| kernel, partial | 971 → 1004 | +1.0% | +1.4% |
| Mold, two workers | 934 → 920 | −1.6% | −1.7% |
| Zed, two workers | 3749 → 3689 | −1.6% | −1.6% |
| kernel, partial, two workers | 2684 → 2658 | −1.0% | −0.9% |

Only Mold with automatic workers cleared a 1% margin on both clocks
after Holm correction across these ten comparisons. The paired change
uses the geometric mean of the per-pair ratios.

In two additional runs per arm with stats and no fork, mean split
time fell from 303 to 265 ms for Mold, 826 to 731 ms for Zed and
1990 to 1809 ms for Clang. Total CPU changed by +4%, −2% and +3%
respectively. The partial kernel was a poor case, with split time
406 → 445 ms and 11% more CPU in those runs. Peak RSS stayed within
11 MiB in all four cases.

Limiting each piece to eight readers in a separate experiment gave
Mold a 6.9% gain, Zed 1.6% and Clang 4.4%. This lowered the extra CPU
in the partial kernel diagnostic to 4% but raised Clang's to 7%. Leave
the split depth up to the size of the piece and the existing worker
pool. The eight-writer limit on the subsequent file copy is unchanged.

## ELF linker maps on a Ryzen 9 7950X3D (2026-12-21)

### Rendering directly after the archive report

For a final or partial link, append the map to the buffer containing
the archive member report. Append any cross-reference table last.
The old concatenation copied the entire map even when neither of the
other two reports was present.

Whole-link times against `d9f23e8ba0` with `-Map`, warm ext4, caching
off and automatic workers. The map and ELF file were byte-identical
in each comparison. Four order-balanced pairs, two each for Chrome
and Zed. The applications use the LLD map format unless marked GNU.

| Map | Map MiB | Parent ms | Paired change | Completion change |
| --- | ---: | ---: | ---: | ---: |
| rustc-driver | 233 | 900 → 852 | −5.0% | −4.9% |
| rustc-driver, no demangling | 235 | 639 → 575 | −10.0% | −8.8% |
| rustc-driver, GNU | 212 | 1089 → 991 | −9.1% | −8.9% |
| Mold | 68 | 549 → 518 | −5.7% | −5.6% |
| Mold with `--cref` | 112 | 848 → 857 | +0.8% | +0.6% |
| Mold, GNU | 59 | 560 → 507 | −9.6% | −9.3% |
| Blender release | 152 | 1028 → 954 | −7.3% | −7.4% |
| Zed | 1837 | 7999 → 7316 | −8.5% | −8.4% |
| Zed, GNU | 1714 | 10045 → 8793 | −12.5% | −12.4% |
| Chrome release x86-64 | 732 | 5122 → 4710 | −8.0% | −7.8% |
| kernel, partial, GNU | 13 | 615 → 583 | −5.1% | −4.7% |

Blender, Mold without other flags, rustc-driver without demangling,
GNU rustc-driver and GNU Zed cleared a 1% improvement on both clocks
after Holm correction across the 11 comparisons. The other results
are descriptive.

Two more links per arm with stats and no fork put mean peak RSS at
10,201 → 9,744 MiB on Zed, 11,481 → 10,622 MiB on GNU Zed and
6,673 → 6,569 MiB on Chrome. Zed's phase containing the report
incurred about 490,000 fewer minor faults with LLD formatting and
670,000 fewer with GNU formatting. Whole-link CPU time fell by
1% and 5% respectively.

### Locating input contributions in LLD maps

Give each placement a row number, using zero for inputs omitted from
the map. Reuse that row's location for local values. Gather only
folded sections for the additional address lookup. A reverse merge
uses the last nonempty contribution with matching section and offset,
preserving the old choice for equal addresses. Folded globals still
appear under that row and the folded locals stay out of the map.

Same protocol as above against `e589741414`, with the LLD driver for
the partial link as well. Four pairs, two each for Chrome and Zed.
All ELF and map bytes matched.

| Map | Map MiB | Parent ms | Paired change | Completion change |
| --- | ---: | ---: | ---: | ---: |
| rustc-driver | 233 | 859 → 843 | −1.9% | −1.9% |
| rustc-driver, no demangling | 235 | 581 → 557 | −3.4% | −1.8% |
| Mold | 68 | 520 → 518 | −0.8% | −0.9% |
| Blender release | 152 | 946 → 958 | +1.1% | +1.4% |
| Zed | 1837 | 7223 → 7014 | −2.9% | −2.9% |
| Chrome release x86-64 | 732 | 4759 → 4654 | −2.2% | −2.4% |
| kernel, partial, LLD | 23 | 662 → 643 | −2.7% | −2.4% |

Only Zed's completion time cleared the 1% margin after Holm correction
over the seven comparisons. Treat the whole-link estimates as
descriptive.

Two more no-fork runs with stats in opposite orders showed lower mean
peak RSS for Zed (9,744 → 9,550 MiB) and Chrome (6,584 → 6,464 MiB).
Total CPU changed by +1.4% and −1.8% respectively. Synthetic maps with
up to 65,540 functions matched with and without folding and with
one and eight workers.

### Sorting and formatting large LLD maps with the existing pool

Sort the contribution and symbol lists in parallel from 16,384
entries, keeping equal-valued symbol rows stable. For an output
section containing at least 2,048 input contributions, format groups
of 1,024 at a time. Each group locates its own symbol range. Assemble
the chunks in order every 65,536 inputs to limit temporary storage.
Keep headers, synthetic symbols, thunks and script assignments in
their original positions.

Compare against `615f06eb62` with the previous seven cases and the same
pair counts. All map and ELF bytes matched.

| Map | Map MiB | Parent ms | Paired change | Completion change |
| --- | ---: | ---: | ---: | ---: |
| rustc-driver | 233 | 836 → 538 | −35.1% | −35.4% |
| rustc-driver, no demangling | 235 | 555 → 505 | −9.4% | −11.6% |
| Mold | 68 | 515 → 335 | −34.9% | −33.7% |
| Blender release | 152 | 947 → 521 | −45.1% | −44.0% |
| Zed | 1837 | 7047 → 4296 | −39.0% | −38.8% |
| Chrome release x86-64 | 732 | 4729 → 2748 | −41.9% | −41.5% |
| kernel, partial, LLD | 23 | 656 → 618 | −5.5% | −4.7% |

Both rustc-driver cases, Mold, Blender and Zed cleared a 1% improvement
on both clocks after Holm correction across these seven cases.

The extra work is visible in two more runs per arm with stats and no
fork. Whole-link CPU time rose by 15% for rustc-driver, 7% for Mold,
12% for Zed and 11% for Chrome. Mean peak RSS changed by +93, −6,
+177 and +171 MiB respectively. Parallel work only runs when a map is
requested and the link has multiple workers.

### Formatting GNU maps in parallel

Reuse the LLD formatter's ordered batching for large output sections
in GNU maps. Each chunk starts at the first matching input in that
output's sorted symbol list. Unplaced symbols still follow the
contributions. Sort large lists in the worker pool as well.

Against `75cccc600d`, otherwise the same setup, four pairs except two
for Zed. The ELF and the map matched in all cases.

| Map | Map MiB | Parent ms | Paired change | Completion change |
| --- | ---: | ---: | ---: | ---: |
| rustc-driver, GNU | 212 | 984 → 617 | −37.4% | −36.7% |
| Mold, GNU | 59 | 511 → 348 | −31.8% | −30.3% |
| Blender release, GNU | 82 | 877 → 611 | −30.3% | −29.5% |
| Zed, GNU | 1714 | 9069 → 5410 | −40.3% | −40.3% |
| kernel, partial, GNU | 13 | 609 → 602 | −3.0% | −3.0% |
| kernel, final, GNU | 6 | 830 → 818 | −0.0% | +0.0% |

The rustc-driver, Mold and Blender links cleared a 1% improvement on both
clocks after Holm correction across these six cases. Zed's two pairs
are descriptive. The two small kernel maps showed no clear change.

Two more no-fork runs with stats in opposite orders showed the cost
of the extra workers. Mean peak RSS rose by 88 MiB for rustc-driver,
79 MiB for Mold and 156 MiB for Zed. Whole-link CPU time rose by
11%, 7% and 9% respectively.

### Writing large maps on ext4

Use the separate debug file writer for link maps. A fresh staging file
on ext4, at least 16 MiB of data and at least two workers qualify for
parallel copying into 128 MiB windows. Keep the same sequential writer
for smaller maps, stdout, other filesystems and failed preallocation
or mapping.

Compared to the preceding GNU map change on the same host, four
pairs except two each for Zed and Chrome. All programs and maps were
byte-identical across versions.

| Map | Map MiB | Parent ms | Paired change | Completion change |
| --- | ---: | ---: | ---: | ---: |
| rustc-driver | 233 | 526 → 455 | −14.0% | −13.2% |
| rustc-driver, GNU | 212 | 626 → 538 | −13.8% | −9.4% |
| Mold | 68 | 335 → 307 | −8.0% | −7.5% |
| Mold with `--cref` | 112 | 664 → 625 | −6.1% | −6.0% |
| Mold, GNU | 59 | 351 → 333 | −5.9% | −5.5% |
| Blender release | 152 | 509 → 458 | −11.1% | −10.8% |
| Zed | 1837 | 4244 → 3703 | −12.7% | −12.7% |
| Zed, GNU | 1714 | 5444 → 4938 | −9.3% | −9.2% |
| Chrome release x86-64 | 732 | 2753 → 2535 | −7.9% | −7.5% |
| kernel, partial, GNU | 13 | 598 → 598 | +0.3% | +0.3% |

Both rustc-driver links and the LLD Mold link without `--cref` cleared
a 1% improvement on both clocks after Holm correction across these
ten cases. The partial kernel map stayed on the sequential path.
In two no-fork diagnostic runs per version, mean CPU time rose by 7%
for rustc-driver, 2% for Mold, 10% for Zed and 3% for Chrome. Mean
peak RSS rose by 134 and 75 MiB on the first two links and changed
by less than 20 MiB on the other two.

An injected failure mapping the second window of a 143,425,985-byte
map still produced the complete original bytes via the sequential
fallback. Checked failed preallocation, tmpfs, one worker and the
equivalent mid-write fallback on a separate debug file as well.

### Listing ELF cross references in LLD order

With `--cref`, the LLD formatter used to walk the list of previous
mentions again for each object naming a symbol. Build one row per
symbol in first-mention order, choose the definition while collecting
the row, then record the latest row number by displayed filename.
This preserves the original winner and first-use order even if
multiple paths have the same displayed spelling. Tracing no longer
builds an extra GNU table for an LLD report.

Compared with the preceding map writer using `-Map` and `--cref`.
The object counts below are a separate x86-64 scaling test. Each
input path is a hard link to one object with 64 undefined symbols,
followed by a single object defining all 64. Four pairs through
1,024 objects and for rustc-driver, Mold and Blender. Two pairs for
the larger cases. Programs and reports matched byte for byte.

| Map with `--cref` | Map MiB | Parent ms | Paired change | Completion change |
| --- | ---: | ---: | ---: | ---: |
| rustc-driver | 265 | 624 → 570 | −8.0% | −7.6% |
| Mold | 112 | 623 → 615 | −4.0% | −4.0% |
| Blender release | 248 | 1110 → 980 | −12.0% | −11.8% |
| Zed | 3093 | 12516 → 10576 | −15.5% | −15.5% |
| 1,024 objects | 4 | 89 → 13 | −85.4% | −77.1% |
| 2,048 objects | 8 | 314 → 23 | −92.8% | −90.2% |
| 4,096 objects | 15 | 1191 → 41 | −96.5% | −95.8% |
| 8,192 objects | 31 | 4632 → 81 | −98.3% | −98.1% |

The 1,024-, 4,096- and 8,192-object cases, rustc-driver and Blender
cleared a 1% improvement on both clocks after Holm correction across
the eight cases. Mold and Zed are inconclusive. The 4,096-object
no-fork diagnostic runs used 135 ms of CPU time on average, down
from 1,210 ms.
In the same two-run check for Zed, peak RSS fell by 968 MiB
and CPU time by 7%.

### Collecting ELF cross references in GNU order

For GNU `--cref`, use the same file IDs as in LLD mode, retaining the
GNU rule to collapse only adjacent duplicates on each side of the
definition/reference split. Borrow the original names except for
synthesized aliases, record the winner with its uses and sort the
finished table by raw symbol bytes before demangling.

The same workloads with GNU maps, against the LLD-only change. Four
pairs for rustc-driver, Mold, Blender and 1,024 objects. Two pairs for
the other three. All programs and maps were byte-identical.

| Map with `--cref` | Map MiB | Parent ms | Paired change | Completion change |
| --- | ---: | ---: | ---: | ---: |
| rustc-driver, GNU | 340 | 1341 → 1189 | −11.0% | −11.3% |
| Mold, GNU | 106 | 673 → 649 | −4.0% | −4.0% |
| Blender release, GNU | 192 | 1367 → 1189 | −13.3% | −13.1% |
| Zed, GNU | 3167 | 15446 → 13753 | −11.0% | −11.2% |
| 1,024 objects, GNU | 4 | 17 → 13 | −21.0% | −14.5% |
| 2,048 objects, GNU | 8 | 30 → 22 | −23.8% | −17.6% |
| 4,096 objects, GNU | 15 | 55 → 42 | −24.4% | −20.9% |

The 1,024-object, Blender and rustc-driver links cleared a 1%
improvement on both clocks after Holm correction across seven cases.
The other changes are descriptive.
In two no-fork diagnostic runs per version, Zed's mean peak RSS
fell from 15,158 to 13,369 MiB while CPU time fell by 1%. Mold
used 25 MiB less memory with 1% more CPU time.

### Preparing cross-reference names in batches

Formatting the names for `--cref` was still largely serial. With at
least 2,048 rows, demangling enabled and multiple workers, prepare
the labels of up to 16,384 rows at a time in the link pool. Keep
the driver-specific order in the final pass. LLD still filters out
local names and looks up missing definitions before demangling.

Same setup as the GNU table change. Four pairs except two for each
Zed case. Programs and maps matched byte for byte.

| Map with `--cref` | Map MiB | Parent ms | Paired change | Completion change |
| --- | ---: | ---: | ---: | ---: |
| rustc-driver, GNU | 340 | 1187 → 979 | −17.4% | −17.1% |
| rustc-driver | 265 | 569 → 556 | −2.1% | −2.1% |
| Mold, GNU | 106 | 636 → 502 | −21.4% | −20.7% |
| Mold | 112 | 599 → 471 | −21.3% | −20.6% |
| Blender release, GNU | 192 | 1171 → 961 | −18.7% | −18.4% |
| Blender release | 248 | 975 → 769 | −21.0% | −20.6% |
| Zed, GNU | 3167 | 13700 → 10945 | −20.1% | −20.0% |
| Zed | 3093 | 10590 → 8169 | −22.9% | −22.7% |
| 4,096 objects | 15 | 42 → 41 | −2.9% | −1.8% |

Both Mold and Blender drivers and GNU rustc-driver cleared a 1%
improvement on both clocks after Holm correction across these nine
cases. The Zed results are descriptive. Neither the 4,096-object case
with simple names nor LLD rustc-driver showed a clear change.
Two additional no-fork diagnostic runs showed increased memory
and CPU use. GNU Mold's mean peak RSS rose by 162 MiB and CPU time
by 8%. For LLD Zed the increases were 553 MiB and 5%. LLD
rustc-driver used 21 MiB less memory with little CPU change.

### Keeping the cross-reference table separate until writing

The link already owns both the map and its cross reference. Send
both pieces to the map writer, or to stdout under the same lock,
without first appending the second buffer to the first.

Against the preceding batched demangling change. Four pairs except
two for Zed. All programs and maps were byte-identical.

| Map with `--cref` | Map MiB | Parent ms | Paired change | Completion change |
| --- | ---: | ---: | ---: | ---: |
| rustc-driver, GNU | 340 | 987 → 800 | −19.0% | −18.5% |
| rustc-driver | 265 | 556 → 542 | −2.2% | −1.8% |
| Mold, GNU | 106 | 507 → 447 | −11.8% | −11.2% |
| Mold | 112 | 466 → 412 | −11.3% | −11.1% |
| Blender release, GNU | 192 | 966 → 855 | −12.5% | −11.9% |
| Blender release | 248 | 776 → 637 | −18.4% | −18.0% |
| Zed, GNU | 3167 | 11081 → 9226 | −16.7% | −16.7% |
| Zed | 3093 | 8315 → 6645 | −20.1% | −20.0% |

Mold and Blender with either driver and GNU rustc-driver cleared
a 1% improvement on both clocks after Holm correction across these
eight cases. The two-pair Zed results are descriptive. The smaller
LLD rustc-driver table showed little change.
In two no-fork diagnostic runs per version, mean peak RSS fell by
1,229 MiB on LLD Zed, 109 MiB on GNU Mold and 34 MiB on LLD
rustc-driver. CPU time fell by 7% on Zed and changed by less
than 2% on the other two.

### Keeping parallel map batches until the write

A parallel map had all its rows formatted in order, then one worker
copied every batch into a contiguous vector. Keep those buffers and
the serial pieces between them in order. Append the cross reference
by borrowing it. The public single-buffer rendering and dispatch paths
are still available. A failed file write still stops before stdout.

For the ext4 staging path, split the byte stream into 128 MiB windows
independent of fragment boundaries. Look up the first piece per worker
by cumulative offset and copy the requested range across subsequent
pieces. This keeps at most eight writers per window even with thousands
of short pieces. Sequential destinations walk the same list. This
also affects the separate debug file writer.

Compared with the preceding cross reference change on this Ryzen,
four order-balanced pairs except two each for Chrome and Zed. The
program and map bytes matched for every timed link.

| Map | Map MiB | Parent ms | Paired change | Completion change |
| --- | ---: | ---: | ---: | ---: |
| rustc-driver | 233 | 435 → 238 | −45.2% | −43.6% |
| rustc-driver, GNU | 212 | 529 → 305 | −42.5% | −42.2% |
| Mold | 68 | 304 → 253 | −16.7% | −15.8% |
| Mold with `--cref` | 112 | 415 → 370 | −8.9% | −8.7% |
| Mold, GNU | 59 | 333 → 269 | −19.4% | −18.4% |
| Blender release | 152 | 447 → 357 | −20.3% | −19.9% |
| Zed | 1837 | 3743 → 2141 | −42.8% | −41.7% |
| Zed, GNU | 1714 | 5005 → 3476 | −30.5% | −29.6% |
| Chrome release x86-64 | 732 | 2563 → 2073 | −19.1% | −19.4% |
| kernel, partial, GNU | 13 | 588 → 588 | −0.1% | −0.1% |

Both clocks cleared the 1% threshold after Holm correction for both
rustc-driver and both plain Mold maps and for Blender. Treat the other
rows as descriptive. In the separate two-order `--no-fork --stats`
runs for LLD maps, peak RSS fell by 235 MiB on rustc-driver and
1,079 MiB on Zed. CPU time fell by 7% and 4% respectively. The 13 MiB
partial-link map did not change detectably.

Forced allocation failures and a failed second mmap after a complete
128 MiB window reproduced the original map and debug file bytes with
sequential writes. Also compared tmpfs, single-thread links, both ELF
drivers and map sinks, duplicate symbols and cross references.

Two-order separate debug file controls with the same diagnostics
showed little change in elapsed time for Mold (424 → 425 ms),
Zed (1,547 → 1,550 ms), the final kernel (1,222 → 1,219 ms)
or partial kernel (990 → 1,013 ms). Using full windows can raise
peak RSS, by 106 MiB in that final kernel control.

### Packing raw binary output in the completed ELF

With `--oformat=binary`, the linker used to read the entire finished
ELF back from the staging file (debug data included), assemble a second
buffer, truncate the file and write the image back. Hand the mapping
and file to the conversion after the last ELF edit and build ID. If
the sorted load ranges are disjoint, move only left and fit inside
the ELF, validate them all before copying within the mapping and
zeroing gaps. Each destination then ends before every later source.
Otherwise keep the same sorted copy order into a zeroed buffer. In
both cases unmap before resizing. For the buffered path write over the
populated file pages before trimming the tail. Preserve the public
path-based writer and the diagnostic for unrepresentable LMA spans.

Fresh cache-disabled links on this Ryzen, four order-balanced pairs
except two for Zed, Bevy, Blender and Clang. Each application and
kernel replay added `--oformat=binary` as a conversion workload.
The four synthetic fixtures in the first rows have a 128 KiB + 1 byte
data section after the listed payload and a distinct virtual address
for that section. The 24 MiB fixture also has a 4,199-byte gap.
All raw images were byte-identical across versions.

| Binary output | Raw MiB | Parent ms | Paired change | Completion change |
| --- | ---: | ---: | ---: | ---: |
| 1 MiB text, 4 KiB gap | 1.1 | 6.5 → 4.4 | −34.3% | −15.2% |
| 24 MiB loaded, 256 MiB debug | 24.1 | 266 → 121 | −54.1% | −54.9% |
| 256 MiB loaded | 256.1 | 730 → 72 | −90.2% | −89.2% |
| 16 MiB loaded, 100 MiB gap | 116.1 | 247 → 107 | −56.4% | −52.5% |
| rustc-driver | 85.3 | 335 → 105 | −68.4% | −67.1% |
| kernel, final | 36.7 | 1195 → 911 | −23.9% | −23.9% |
| kernel, no retained relocations or compression | 36.7 | 794 → 619 | −21.8% | −21.5% |
| Mold | 23.0 | 566 → 286 | −49.2% | −47.8% |
| Zed | 485.3 | 2409 → 932 | −61.3% | −60.6% |
| Blender | 264.3 | 3255 → 1668 | −48.8% | −47.5% |
| Clang | 347.1 | 5525 → 2953 | −46.6% | −45.4% |
| Bevy | 235.1 | 2524 → 1247 | −50.6% | −49.7% |
| kernel, stripped | 36.7 | 230 → 131 | −42.8% | −42.6% |

Nine rows cleared the 1% Holm-adjusted threshold on both clocks.
Treat the 1 MiB fixture, Blender, Clang and Bevy as descriptive.
The 256 MiB dense image took about one tenth of the previous link
time. In separate two-order `--no-fork --stats` diagnostics, CPU time
fell from 960 to 475 ms and peak RSS from 784 to 528 MiB. Tracing
confirmed no readback and no second write for that case, the kernel,
rustc-driver, Mold and Zed. The large gap and debug fixtures used
one buffered write. The dense and gap cases also matched on tmpfs.

The four scripted fixtures matched GNU ld and explicit expectations
for the loaded bytes and zero fill. Also checked overlap and reversed
load order, empty and changing output, build IDs, retained links and
I/O failures. Both drivers agreed with the respective previous bytes
at one and eight workers across six ELF targets.

### ELF re-placement and renamed Rust callers

Replaying rust-analyzer through edit 9 (`91f2c17c5`) exposed two
different outputs from the same linker. Depending on the first parent
recorded by parallel section GC, the incremental link could replace all
111 bytes of `TypeLocation::complete_dyn` with traps and leave a call
pointing to the gap. A full link kept the function. The usual parse and
highlight checks passed for both images. Comparing output bytes caught
the problem.

The call was in an unchanged member of a rebuilt rlib. Rebuilding had
changed the seven-character rustc session component. When the old
parent chain crossed an edited object, looking up callers by exact
member name failed. The reverse search reported no live caller and a
placement retry dropped the definition. Recover the bytes by the same
codegen unit identity used to compare members, requiring a unique match.
A missing object, ambiguous match or exhausted search now makes the
linker decline re-placement before dropping names. The bounded search
still permits 256 distinct sections.

Two x86-64 executable tests in `elf_replace_gc_survivors.rs` exercise
the surviving call. On both `c26580ad43` and `a1d4bfb670` the renamed
member and the over-budget chain hit SIGTRAP. With the fix the rename
still re-places, the over-budget chain takes a full link and both return
the same status as fresh images. An instrumented replay also recovered
the rust-analyzer caller through a broken parent chain.

### Reading rebuilt archives once during bulk renames

The streaming repair path hashes ordinary file bytes. It rejects a
leading `!<` because archive digests need the mapped member boundaries.
During bulk renames it still read every byte of same-size archives below
64 MiB before that rejection. Share the repair check used by the other
inspection paths. A recorded regular or thin ELF archive goes directly
to the existing content checks. An unrecognized input still has the
streaming magic check.

Replayed 44 consecutive rust-analyzer edits and 24 Ruff edits on the
7950X3D twice in opposite orders, starting each pass with a fresh cache.
These are warm-input links with `--stats` and the normal fork. Disabled
timing-based refusal spacing in both arms to keep placement decisions
comparable. Timings exclude the initial build. Every pair had identical
output bytes and each executable passed the corresponding full build's
fixture. The timed prototype added the same archive guard to the bulk
loop. The final implementation shares the repair helper.

| Two passes | Input proof | Foreground | Through completion |
|---|---:|---:|---:|
| rust-analyzer | 1408 → 1195 ms | 12950 → 12606 ms | 17085 → 16714 ms |
| Ruff | 256 → 263 ms | 1399 → 1401 ms | 2469 → 2448 ms |

Rust-analyzer's 40 re-placements saved 16.6% in the proof and 2.7% in
foreground time. Ruff was flat overall. These are descriptive totals
over related edits. Individual steps can share the same rebuilt input.

On the final code, separate syscall traces of edits 2, 7, 9, 17 and
20 followed the 50 rebuilt same-size archives below the streaming
ceiling. The 72 file mappings remained. The 3192 additional reads
totalling 779 MiB disappeared. This counts bytes read through the
page cache, without implying any disk traffic. The replay through
edit 20 retained identical output and fixture results.

### Hashing rebuilt archives on the link pool

The candidate inspection already has permission to run other link work.
It was creating a separate set of threads per large archive, with more
threads for a member of at least 64 MiB. Use the existing pool for both
levels when running on it. Write each result to its own member or piece
slot and fold in input order. The digest, including all inter-member
bytes and the final padding, stays the same. Early probes stay off the
global pool. Callers without a `Par` keep independent threads because
yielding to link work while holding a lock can deadlock.

On the same 7950X3D replay, two passes in opposite orders over 44
rust-analyzer and 24 Ruff edits gave identical binaries and fixture
results. The timed prototype still held the offsets and digests in
separate arrays. The final implementation fills the member records
directly. The main effect was less thread creation.

| Two passes | Input proof | Foreground | Through completion |
|---|---:|---:|---:|
| rust-analyzer | 1210 → 1163 ms | 12762 → 12670 ms | 16957 → 16762 ms |
| Ruff | 254 → 251 ms | 1410 → 1400 ms | 2471 → 2456 ms |

Rust-analyzer's proof used 3.8% less CPU and took 4.6% fewer page
faults. Treat the roughly 1% overall timing differences as descriptive.
In separate `--no-fork` syscall traces, rust-analyzer edit 7 created
105 → 3 threads with `BALD_THREADS=1` and 111 → 9 with
`BALD_THREADS=4`. These counts include the entire process lifetime,
including successive pools and helper threads.

### Repeated symbol queries during ELF re-placement

Rust-analyzer's output has about 359,000 symbols. Several proofs query
different batches of names in one re-placement. The previous scan
repeatedly measured names that shared their first eight bytes with a
query. A long common prefix is typical in Rust. Keep a 16-bit tag per
output symbol for this attempt, computed once on demand. Zero excludes
unreadable and ineligible symbols. Every tag match still needs exact name
equality. The table is private to the output, including in overlapping
queries. No tag is saved to a subsequent link.

A disappearing hidden view can also require the names of plain local
definitions. Find the matching names on the pool from 65,536 symbols,
then apply the existing checks in symbol order. Once every hidden
reference has been accounted for, stop looking for more among the
visible global definitions.

Two opposite-order passes over the same edit histories on the 7950X3D,
warm inputs and timing-based refusal spacing disabled, compared both
changes with the worker change above. Binaries matched throughout and
each program passed the full build's fixture.

| Two passes | Successful re-placements, foreground | All edits, foreground | All edits through completion |
|---|---:|---:|---:|
| rust-analyzer | 3752 → 3554 ms | 12595 → 12377 ms | 16721 → 16532 ms |
| Ruff | 232 → 227 ms | 1374 → 1371 ms | 2442 → 2459 ms |

38 of 40 rust-analyzer re-placements finished sooner. Their scan fell
11.2% in wall time and 9.9% in CPU time. In a separate no-fork pass
over the first 17 edits, the nine re-placements averaged 821 → 822 MiB
peak RSS. Ruff was flat overall.

A separate growing and shrinking function in Mold, rustc-driver, Zed
and Bevy did re-place in all four pairs per application. None of the
foreground intervals excluded zero change. The Bevy shared library
still spent about 360 ms scanning for a single changed object.

### Shared-library exports during re-placement

On the Bevy case above, a no-fork diagnostic attributed 111 ms to
asking which of nine data bounds the library exported. Collecting
relocated exports and checking them against the changed object's old
names took another 163 ms. String lengths matter on this Rust shared
library. The longest of those nine names needs just 16 bytes including
the terminator.

Require a terminator within the longest possible match for a definition
query. Decode long tables on the link pool. For bindings, first find the
earliest surviving relocation for each symbol index, then look up its
name in parallel, in order. A bare name longer than every old spelling
cannot match one even with a version appended. Shorter candidates still
get both checks. The immutable image can reuse its import names across
the different proofs.

On the same Ryzen and ext4, four balanced pairs per case repeated the
small function growth and shrink edits, with separate incremental
caches, a warm-up and `--stats`. The two builds agreed byte for byte
after each edit and the unchanged retry took the null path each time.
These compare the change before folding two private forwarding methods
into their callers. Bevy and rustc-driver are shared libraries. Zed and Mold
link executables.

| Application | Median foreground | Through completion |
|---|---:|---:|
| Bevy | 499.6 → 224.2 ms | 526.6 → 258.0 ms |
| Zed | 103.7 → 101.2 ms | 122.2 → 127.3 ms |
| rustc-driver | 28.8 → 27.9 ms | 38.5 → 37.5 ms |
| Mold | 14.2 → 14.4 ms | 23.9 → 24.0 ms |

Bevy's mean scan fell from 357 to 77 ms and its estimated scan CPU
time from 715 to 607 ms. The paired foreground reduction was 55.3%
(95% interval 53.5–57.0%). A separate two-pair check with one
worker gave 609 → 380 ms in the foreground. This edit changes a
single small object. Larger edits can name many more exports.

A separate x86-64 shared library exported 66,000 long names and bound
each with a relocation. Edits grew a function and removed or restored
its call to another export. With the retry schedule fixed
(`BALD_INTERNAL_REPLACE_SPACING=0`), the before and after builds
produced identical bytes in 36 checks across GNU, SysV and dual hash
tables at one and eight workers. Each library returned the same values
as a fresh link. Twenty-four links re-placed. Both builds declined when
an edit dropped the last reference. With timing-based spacing, one
comparison after a refusal instead paired a full link with a
re-placement. Their bytes differed and the functions returned the same
values. A further 36 checks with normal spacing agreed on the route,
bytes and results.

### Turning hidden calls on and off in GNU PIE

When a hidden definition gains its first caller or loses its last, a
GNU PIE may need to move the entry between local and global symbols.
The old writer searched the entire source partition for each move.
Batch distinct names, remove the rows in a single pass and append in
request order. A repeated name starts another batch. Report ambiguity
in that same request order, regardless of which table was read first.
When finding the names of lost call targets, use the stored length to
skip irrelevant hashes and let the workers scan large symbol tables.

On this Ryzen, a synthetic x86-64 PIE had one object defining hidden
functions plus unrelated local or global symbols. A second object's
`main` alternately dropped all calls and restored them. Four balanced
pairs for each direction used warm private incremental caches,
`--stats`, a fixed retry schedule, and eight workers unless specified.
Each edit ran the executable, matched the affected bindings and
visibility against a fresh link, produced identical bytes across the
two builds, and took the null path on an immediate retry.

| Calls | Other rows | Direction | Before | After |
|---:|---|---|---:|---:|
| 64 | 65,536 locals | drop | 22.16 ms | 7.21 ms |
| 64 | 65,536 globals | restore | 22.16 ms | 7.43 ms |
| 256 | 131,072 locals | drop | 122.24 ms | 10.09 ms |
| 256 | 131,072 globals | restore | 120.90 ms | 10.78 ms |
| 64 | 65,536 locals, one worker | drop | 21.64 ms | 7.13 ms |

These are median foreground times on the paths that searched the large
partition. All five dropped by more than 1% on both clocks after Holm
correction over fourteen comparisons per clock. With one changed
target or with the unrelated entries in the opposite partition, the
foreground estimates ranged from 9.8% faster to 2.4% slower.

A further 216 links used GNU and LLD modes, x86-64, AArch64 and
RISC-V, one or eight workers, and 0 or 66,000 additional rows. The
edits removed, restored and interleaved calls, with duplicates. All
192 re-placements and 24 first links matched the previous build byte
for byte. The executables ran natively or under QEMU and all affected
symbol bindings and visibilities matched fresh links.

### Reading fewer names when retaining the old ELF symbol table

An ordinary symbol outside the edited address ranges needs no name
lookup to decide whether it was replaced, unless a folded input can
name it again or leave a shared definition behind. The shared and TLS
checks still precede this shortcut. Use the same range result to decide
whether to look up a section owner. Identify every `.eh_frame` section
once, including repeated section names, since symbols in those sections
also need their owner checked.

Four balanced pairs of the small function edits above, on either side
of this change before the independent hidden-call batching, gave the
following foreground medians and mean planning CPU times. The latter
use phase time multiplied by the concurrency reported by `--stats`.

| Application | Foreground | Planning CPU |
|---|---:|---:|
| Zed | 99.39 → 95.25 ms | 446 → 285 ms |
| Bevy | 224.38 → 215.51 ms | 307 → 202 ms |
| rustc-driver | 27.14 → 25.78 ms | 35 → 26 ms |
| Mold | 14.35 → 13.81 ms | 14 → 12 ms |

The foreground estimates were 3–5% faster. Bevy's interval included
zero and these runs gave little evidence of a change through completion.
All edit outputs and null retries matched. With hidden-call batching
present, the cross-target call cases, the large shared library and the
hidden visibility cases gave another 284 byte comparisons against the
previous build. All matched, including the 224 re-placements.

### Reading and emitting the dynamic relocation table on re-placement

Bevy's shared library has 1,384,743 dynamic relocations with the small
function edit. Only 362,398 are relative. The in-place writer handles
tables with at most 4,096 nonrelative records, so this edit takes the
full table rebuild. A diagnostic spent 18 ms decoding records and
14 ms encoding them. Use the section decoder for the complete rows at
the loaded address, including unaligned tables. Starting at 65,536
records the workers decode in order and write the rebuilt table into
disjoint slices. The ordering algorithm and the sparse path are
unchanged.

On the same Ryzen, four balanced pairs per edit gave these medians
for Bevy. The second fixture adds a pointer to the edited function.
That changes one relocation on each edit. Planning CPU time is the
mean from `--stats`.

| Changed input | Foreground | Through completion | Planning CPU |
|---|---:|---:|---:|
| Code only | 212 → 201 ms | 239 → 229 ms | 209 → 235 ms |
| Code and pointer | 208 → 189 ms | 231 → 207 ms | 201 → 239 ms |

This trades CPU for latency. Both fixtures also ran on Zed, Mold and
rustc-driver. The foreground estimates there ranged from 0.1% to
4.8% faster, though a diagnostic showed Zed using the existing sparse
path. No case cleared a Holm correction on both clocks over the eight
comparisons. All outputs matched and unchanged retries took the null
path.

An additional 72 x86-64 shared-library checks changed both relative and
symbolic relocations with 66,000 external bindings, GNU and LLD modes,
one and eight workers and three hash styles, including packed relatives
in the dual-hash case. The two builds agreed byte for byte and returned
the same values as fresh links. Forty cases re-placed. The native
RELR and RELA probes still matched their Lean contracts and rejected
all 87 mutations. The Rust test checks the new codec on either side of
the cutoff, including a partial final record.

### Keeping runs of surviving dynamic relocations on re-placement

Most of the large table above survives a small edit in wire order.
After a sparse edit declines, consider tables with at least 65,536
complete rows and up to 4,096 additions, with no symbol renumbering,
TLS template change or TLS slot edits. Check the loaded extent against
the saved area and verify every row against the relative prefix claimed
by `DT_RELACOUNT`. For each half the workers copy runs of surviving
bytes in order, then append the new rows of that kind. This gives
the same stable partition as rebuilding all the records. Queue all
the bytes, including unchanged runs, so a preceding write or image
move cannot change them. A missing count, an inconsistent partition
or a mismatched extent retains the general rebuild.

On the same Ryzen, four balanced pairs against the parallel rebuild
above gave these Bevy medians. CPU time is the mean planning time
from `--stats`.

| Changed input | Foreground | Through completion | Planning CPU |
|---|---:|---:|---:|
| Code only | 193 → 179 ms | 222 → 208 ms | 250 → 174 ms |
| Code and pointer | 209 → 180 ms | 236 → 200 ms | 256 → 181 ms |

Both Bevy edits cleared Holm correction on both clocks over the five
comparisons. The code-only controls for Mold, rustc-driver and Zed
did not clear both. All bytes matched and unchanged retries took the
null path. The timed prototype iterated over exact chunks. The final
loop uses fixed-size arrays for those same complete rows.

A differential test checks the full stable encoding across chunk and
partition boundaries, including duplicates, removals, signed addends,
inconsistent counts and a late relative record. The 72 shared-library
checks above and 36 more without the relative count agreed byte for
byte with the previous build and returned the expected values. The
existing Lean probes cover the general partition and sparse writer.
The Rust comparison exercises the new specialization.

### Reusing physical member digests on the first incremental cache write

A whole regular archive of at least 4 MiB already has an ordered
list of physical member digests when the note writer hashes its bytes.
The first incremental cache also needs hashes of the members that
contributed to the output. Index the proved views by address for this
write. Require the exact base, byte length and digest of the archive
and an exact offset and length in its physical member list. Skip racy
notes and the Mach-O mode that omits debug bytes. A converted object
or a BSD member sliced past an inline name still hashes separately.
The original backing-file checks and cache format stay in place.

On the first cache write in a replay of Typst the lookup covered
2,389 of 2,497 MB of selected member bytes. On a later full link
the record refresh had already supplied all of those digests. Measure
the first write separately. Four balanced pairs used an empty private
cache, `--incremental`, the first edited link command of each captured
history and the same Ryzen. Times are medians in milliseconds.

| Project | Foreground | Through completion | Paired completion change |
|---|---:|---:|---:|
| Typst | 338 → 336 | 661 → 608 | −7.0% |
| rust-analyzer | 213 → 211 | 364 → 340 | −7.2% |
| Ruff | 86 → 86 | 164 → 152 | −6.4% |

The saving was in background work. Only rust-analyzer cleared Holm
correction for completion across the three projects. Foreground
changes were inconclusive. Executable bytes, fixtures and unchanged
retries agreed. The timed prototype looked up the physical range
directly. The committed code shares the lookup with the patch reader.

Across the three projects with automatic, one and four workers, the
two builds agreed on all 36,489 selected member hashes and patch
checksums, and on the recorded archive identities. The comparison
used settled inputs since a freshly copied archive can still be marked
racy on the first invocation alone. All nine subsequent edits
re-placed with identical output and fixture results.

### Sharing fresh member reads with a rebuilt archive

The later full links above have the reverse problem. Refreshing patch
records already hashes the members of a rebuilt library to decide
which records still apply. The archive note can use those fresh reads
again. Index only members hashed in this recording that passed the
backing checks. Exclude hashes carried from a previous link. Match
the exact address and length of a physical member and keep hashing
everything else, including all header and padding bytes. Racy notes,
mismatched lengths and the Mach-O mode that excludes debug data use
the original probe. The final source checks still apply.

On the same Ryzen, two passes in opposite orders over 20 captured
Typst edits used private caches, `--stats` and
`BALD_INTERNAL_REPLACE_SPACING=0` for like-for-like decisions. Four
other revisions in the 24-edit history had no link. Totals exclude
the initial command. A repeated full link here excludes the first
cache write of each pass.

| Work over both passes | Before | With shared reads |
|---|---:|---:|
| All 40 edits, foreground | 9.77 s | 9.89 s |
| All 40 edits, through completion | 15.29 s | 14.88 s |
| 22 repeated full links, after foreground return | 4.20 s | 3.77 s |

The saving came after return, with less time there on 21 of the 22
repeated full links. The foreground totals were 1.2% higher, with
median paired changes of −0.08% and +0.47% in the two passes. Every
output matched and compiled the fixture to the same result.

Another 34 comparisons over Typst, rust-analyzer and Ruff with
automatic and four workers included 18 full links. Their complete
note manifests agreed byte for byte across 9,436 input notes. The
71,988 selected member hashes and patch checksums agreed, as did
the archive identities. The remaining 12 re-placements and four
in-place patches gave identical outputs. All 34 unchanged retries
took the null path.

### Checking the next edit during short pauses after large changes

An inspection refused because the changed inputs exceed a size or
count budget can be cheap. Its successors on Typst were much smaller.
After three such refusals the next four links still kept the incremental
records. After the fourth refusal the next eight did too. Four edits
in this second pause could have used the records.

If an input budget refusal starts one of those pauses and the check
takes less than the existing costly-attempt threshold, mark the high
bit of the remaining countdown. An older reader rejects a tagged count
as out of range and tries earlier. A new reader checks the remaining
count against the same bounds. This only changes whether to attempt
the normal proof for a new edit. The proof, budgets and size limits
stay in place. A further cheap refusal counts down the pause as usual.
An expensive check ends the extra probes. Preserve the previous
behavior for active re-placements, command churn, forced eager spacing
and the longer pauses that stop keeping the records.

Two passes in opposite orders over the 20 linked Typst edits on the
same Ryzen used the normal adaptive policy and `--stats`. The two
builds used the same placement rules, with the new short-pause check
enabled in one. Totals exclude the initial commands.

| Edits | Foreground | Through completion |
|---|---:|---:|
| All 40 | 11.49 → 9.68 s | 17.41 → 14.51 s |
| The eight that switched to re-placement | 2.68 → 0.87 s | 4.01 → 1.17 s |

Both passes switched edits 17 through 20. Each new executable matched
the corresponding forced-attempt run above. The other 32 edits
matched the baseline byte for byte. All compiled the fixture correctly.

A first version that only rechecked broad inspections also ran over
44 rust-analyzer and 24 Ruff edits. Every route and byte matched.
Ruff stayed within 0.2% on both clocks. A slow baseline rebuild on
rust-analyzer accounted for the apparent gain. The final version
also checks a small edit after a quick refusal. A regression test
compares that link with a fresh one. Alternating the size of a
72 MiB input over 24 one-worker links gave the same outputs, return
values and countdowns as the previous build. Both entered the
longer pause after the fifth counted refusal.

### Keep the worker budget while placing ELF edits before the first full link pool

A successful re-placement can run before the CLI creates its regular
pool. The replacement path used one worker per MiB of the old image,
switching to the default Rayon pool at the CPU count. On the 7950X3D a
40 MiB data contribution was enough to start all 32 threads even with
`--threads=1`. Substituting the requested width for the CPU count in
that comparison made *smaller* patches start all 32 as well. Limit
the worker count first, then compare it with Rayon's configured
default without starting the global pool. The default may exceed the
CPU count. Pinned to one CPU with `RAYON_NUM_THREADS=8`, this edit
started eight threads before the change and one afterwards. Reuse an
active pool and build a smaller one through the normal execution policy.

A GNU-style x86-64 PIE had an entry point reading a changing word
from an object whose data alternated between 100,000 and 104,000
padding bytes. A third object supplied the unchanged data below.
After a full link and two edits, four pairs per case alternated the
order on ext4 with `--incremental --stats --no-fork`. Both versions
re-placed every edit, ran with the expected changed status, matched
bytes and left the image untouched on an unchanged retry.

| Fixed data | Workers | Median foreground ms before → after | Paired change (95% interval) |
| --- | ---: | ---: | ---: |
| 40 MiB | 1 | 5.79 → 3.86 | −34.2% (−39.0 to −28.9) |
| 40 MiB | 4 | 5.59 → 4.33 | −23.5% (−28.7 to −18.0) |
| 14 MiB | 1 | 4.96 → 3.89 | −23.0% (−30.3 to −15.0) |
| 14 MiB | 4 | 5.07 → 4.12 | −18.9% (−20.7 to −17.1) |

All four rows cleared the 1% test on both clocks with Holm correction
over eight comparisons. Neither automatic setting, nor the one-worker
zero and 3 MiB controls, cleared it. For 40 MiB, the scan, plan and
write timers together averaged 20.4 → 1.0 CPU ms at one worker and
23.0 → 2.5 at four. In separate traces the first edit at one worker
went from 32 thread starts to one. These counts do not bound auxiliary
tasks elsewhere in the link.

In two-pair code-growth controls on rustc-driver, Mold, Bevy and Zed,
all eight foreground intervals included no change. At one and four
workers all estimates were within 3% except Zed at four workers,
116 → 125 ms (−7.9% to +24.2%). Both arms already ran its scan on
about four CPUs. All images and unchanged retries matched.

### Keep independent ELF input and cache batches within the requested width

Pricing long input lists, hashing large inputs outside the main pool
and indexing large relink caches each sized a separate team from the
host CPU count. On Linux the one-shot linker could also start 16
threads ahead of the pool even when the caller asked for one. Bound
those batches and let the caller do a share. Embedded calls keep
the independent work inline. Hashing through an active link pool
still uses that pool where the caller can yield to other link work.

On the 7950X3D, Linux clone traces during GNU-style x86-64 PIE links
gave these thread starts across each invocation. The first three
cases used `--incremental` with normal fork behavior. The long
command used `--no-fork` and 16,503 separately named inputs beside
the entry object. Its retry was the first unchanged link.

| Workload | One worker before → after | Four workers before → after |
| --- | ---: | ---: |
| 80 MiB direct object | 24 → 2 | 19 → 11 |
| Archive with 72 one-MiB members | 18 → 2 | 13 → 13 |
| Archive with one 80 MiB member | 26 → 2 | 31 → 15 |
| Long command, first link | 34 → 2 | 45 → 16 |
| Long command, unchanged retry | 46 → 0 | 49 → 12 |

These are thread starts over time, including separate stages and
background tasks. The limit applies per batch. A smaller requested
width can increase elapsed time. The executable bytes, exit statuses
and unchanged retry outcomes matched at one, four and automatic
widths, including tiny and mixed archive controls.

With the cache changes alone, 51 paired links from Typst, rust-analyzer
and Ruff matched at the same three widths. The 27 full links reproduced
14,154 cache notes byte for byte and 107,982 member digests and patch
checksums after ignoring per-run cache identities. The remaining links
included 18 re-placements and six in-place patches.

### Reading Intel HEX and S-record data from the completed ELF

Intel HEX, S-record and symbolsrec output can consume the same completed
mapping as binary output. Read loadable bytes from it directly, drop the
mapping and overwrite the populated file pages before trimming the ELF
tail. Symbolsrec appends the data records to its symbol prelude. The
path-based APIs remain available.

On the 7950X3D, compared the binary-output change alone with the
record conversion on fresh ext4 files, warm inputs, cache off and the
normal fork. Foreground medians in ms for GNU `--oformat` follow. Four
order-balanced pairs each, two for the dense 256 MiB image.

| Input | Intel HEX | S-record |
|---|---:|---:|
| 1 MiB load | 11 → 9 | 12 → 9 |
| 16 MiB load and 100 MiB address gap | 156 → 76 | 162 → 81 |
| 24 MiB load and 256 MiB debug | 412 → 209 | 426 → 220 |
| 256 MiB load | 2252 → 1278 | 2323 → 1362 |
| Mold debug | 705 → 402 | 722 → 404 |
| rustc-driver | 860 → 499 | 966 → 657 |

Nine of twelve reductions clear the one-percent margin on both clocks
after Holm correction. Treat the two-pair dense results and the smallest
HEX case as descriptive. Each timed output matched byte for byte.
Separate checks decoded records and checksums on six ELF targets,
compared x86-64 fixtures with GNU ld and covered symbolsrec, standard
output, aliases and incremental edits. Injected write and final truncate
failures discarded the staged files, and retries reproduced the output.

### Parallel writes of large raw images

A raw conversion that builds a replacement buffer can use the side
artifact writer on a staged ext4 file after the ELF mapping is dropped.
Reserve the whole extent before writing any mapped window. On failure,
rewind and write the complete buffer. Set the exact length on either
path. This also handles the binary packer's buffered fallback. An image
already packed in place only needs its existing final truncate.

Measured on the 7950X3D against conversion from the completed mapping,
warm inputs and fresh ext4 files, cache off. The prototype used the
side artifact threshold of 16 MiB. The replacements between 45 and
73 MiB saved little, so keep those on the simple path and start at
96 MiB. The 16 MiB threshold for new side artifacts is unchanged.

| Input and format | Output | Foreground ms | Through completion |
|---|---:|---:|---:|
| rustc-driver Intel HEX | 243 MiB | 509 → 469 | −7.6% |
| rustc-driver S-record | 260 MiB | 671 → 604 | −5.7% |
| 256 MiB load, Intel HEX | 720 MiB | 1370 → 1214 | −11.3% |
| 256 MiB load, S-record | 768 MiB | 1461 → 1317 | −9.8% |
| 100 MiB address gap, binary | 116 MiB | 105 → 82 | −13.3% |

Four balanced pairs per case, two for the dense load. All outputs were
byte-identical. Only the two rustc-driver cases cleared the one-percent
margin on both clocks after Holm correction across the 14 comparisons.

Two reversed `--no-fork --stats` diagnostics with the final cutoff showed
the cost of these writes. CPU rose 10–12% on rustc-driver and 25–26% on
the dense input. For the buffered binary with a gap, mean CPU rose from
155 to 220 ms and peak RSS from 196 to 280 MiB. Output on tmpfs and
with one worker used sequential writes. Forced reservation failures and
a failed fourth mapping after three 128 MiB windows all recovered the
original bytes for Intel HEX, S-record and symbolsrec. Forced final
truncate and sequential write failures rolled back and a retry succeeded.

### Encoding record runs with the link pool

Plan the stateful parts of GNU text output in order. An Intel HEX data
run stops at a piece boundary or the next 64 KiB address boundary.
S-records use the narrowest address width that fits all the pieces.
Split a long S-record piece only between full lines. Estimate work by
the exact encoded lengths, grouping about 512 KiB at a time. Each job
fills a separate buffer in order. Feed those parts to the existing writer
without copying all the records into another vector. The path-based
APIs and links with one worker or under 1 MiB of load data remain serial.

Foreground medians in ms on the 7950X3D, starting from the parallel
replacement writer, warm inputs, fresh ext4 files and cache off. Four
order-balanced pairs except two for the dense load.

| Input | Intel HEX | S-record |
|---|---:|---:|
| 1 MiB load | 9.2 → 5.9 | 9.7 → 6.2 |
| 16 MiB load and 100 MiB address gap | 75 → 25 | 82 → 28 |
| 24 MiB load and 256 MiB debug | 213 → 117 | 221 → 119 |
| 256 MiB load | 1169 → 249 | 1247 → 267 |
| Mold debug | 405 → 320 | 421 → 326 |
| rustc-driver | 470 → 228 | 603 → 236 |

Eleven of the twelve reductions clear the one-percent margin on both
clocks after Holm correction across these and four one-worker controls.
The smallest Intel HEX case clears it only on foreground time. The
one-worker controls showed no clear change. Every output matched the
serial version byte for byte. Additional checks covered six ELF targets,
the symbolsrec prelude, segment resets, a failed fourth mapping and a
complete fallback rewrite from byte zero.

Two reversed `--no-fork --stats` diagnostics of the batching prototype
showed peak RSS on the dense image falling from 1823 to 1255 MiB for
Intel HEX and 1824 to 1298 MiB for S-records. Mean CPU fell 12% and 10%
respectively. The smaller buffers avoid the growth and copying of a
single large vector.

## ELF relinks with a large version script (i9-14900K, 2026-12-20)

Even an unchanged Bevy link checks the 195 MiB export list. The existing
hash thread can run longer than the parallel parser on an efficiency
core. For mapped lists of at least 96 MiB on x86-64 Linux, prefer the
performance CPUs allowed to that thread. Leave the caller, embedded
links, worker budget and fingerprint unchanged. In the exact-name
index, fetch spellings only for equality checks and insert with the
same lookup. The first occurrence still owns a repeated name.

Plain release at dff762d30c on Linux 6.17 and NVMe ext4. After a first
link and a cache-building link per binary, 60 balanced rounds with
warm input files gave these median times for unchanged links.

| Multi-format `bald` | Median | Paired time change vs baseline |
| --- | ---: | ---: |
| Baseline | 53.26 ms | |
| Exact index only | 52.67 ms | −0.4% |
| Hash thread placement only | 44.31 ms | −15.5% |
| Both | 40.83 ms | −20.4% |

With thread placement, the index saved another 5.9% (paired 95%
interval 2.9–8.7%). Its effect alone was unresolved. Together the
changes also saved 20.9% with `bald-elf` and 16.5% with `--no-fork`
(24 pairs each). The 14 first-link pairs did not establish a gain
beyond 1% after Holm correction. Output digests matched at each check.

Shortened lists kept complete names and the runtime probe's symbol.
With the faster index, placing the hash thread at 64 MiB showed no
clear gain (108 pairs). It saved 6.5% at 96 MiB (60 pairs). The
full 195 MiB list takes the same path with either cutoff.

A separate plain release pair at 80c86be5eb with the final 96 MiB
cutoff confirmed the full list's speedup, 52.25 to 40.71 ms (−21.1%,
48 pairs). At 96 MiB the two changes together saved 9.9% (64 pairs).
At 64 MiB only the index changed and the result was inconclusive.

Splitting the fingerprint in two had cost 10–11% on two eight-CPU
sets. Keeping one hash thread and changing the index saved 7.9% on
CPUs 0–7 and 7.5% on one thread per performance core (20 pairs each).
Two simultaneous links finished 14.9% sooner. Evicting just the script
before each link reduced the observed saving to 3.8%, inconclusive
after correction. Each control used 20 balanced pairs.

## First ELF link with an empty cache (i9-14900K, 2026-12-20)

The default first link defers cache preparation. At 129 or more inputs
it used to record the input ledger and request a final output digest
for a compact unchanged-link proof. That proof needs a loaded primary
cache whose reuse keys the link withdrew. With no primary,
`bald_relink_null::prefer` cannot select it. A link of 129 small inputs
left a 17,584-byte `.null` file that the next link ignored.

In that case keep the `.linked` marker and skip the recording. A
subsequent full link still prepares the primary, and a link after an
output deletion can still leave a usable proof beside a disowned
primary. A named cache and explicit `--incremental` keep their routes.

Leaving the recorder off also avoids preparing archive closure keys.
The next full link could only read that plan with a primary already
loaded (`Session::open_derived`). Build-ID chunk digests for patching
can likewise wait until there is an output the linker can patch.
The requested build ID itself is still written.

Release `bald` against 5cf80d58d8, warm files on ext4, new outputs.
Median foreground milliseconds and changes in paired geometric means.
Each default run starts with an empty private cache (16 pairs). The
control uses scorecard layout with caching disabled (12 pairs).

| Input | Default | Change | Control | Change |
| --- | ---: | ---: | ---: | ---: |
| Ripgrep debug | 38.2 → 32.7 | -11.7% | 32.6 → 30.2 | -4.4% |
| rustc-driver | 104.0 → 97.4 | -6.2% | 93.5 → 96.4 | +1.6% |
| Bevy dylib | 941.4 → 884.2 | -5.7% | 872.4 → 875.6 | +0.2% |
| Zed debug | 637.2 → 621.6 | -2.1% | 614.9 → 608.7 | -0.5% |
| LibreOffice debug | 367.2 → 357.0 | -3.4% | 352.9 → 348.5 | -1.7% |
| Mold debug | 129.9 → 128.7 | -1.0% | 127.3 → 128.5 | +0.7% |

Only Bevy and rustc-driver consistently improved beyond 1% in the
default, standalone and `--no-fork` runs (Holm at 5% across both
directions for 42 comparisons). The short Ripgrep runs were especially
variable. The controls showed no clear change.

Ten more pairs timed the first two links together. Combined foreground
time fell 2.5% on Bevy and 2.6% on rustc-driver. The second link alone
was 1.3% slower on each, within the noise. Including all background
work there was no clear change over both links.

Compare corresponding outputs. A first link can omit relink space,
so its bytes can differ from the next full link's within either build.

### First reuse of the default ELF cache (i9-14900K, 2026-12-21)

For at least 64 ELF inputs estimated at 16 MiB or more, Bald can
measure all the file sizes to choose workers and memory policy. If the
link prepares the default cache, save that measurement in the
existing 56-byte `.input-bytes` record after cache publication. Only a
fresh measurement qualifies. A total read from an old cache cannot
follow a replacement, and missing cache identity still means repricing.
A deferred first link creates neither file.

On the first unchanged link of firedancer-dev, `statx` calls on objects
and archives fell from 1,384 to 768 (warm files on ext4, `442b191d24`).
To isolate the saving, the test kept the binary, output and primary
cache fixed. It removed just the size record before one link of each
pair and checked that its regenerated bytes matched. The table
gives median foreground milliseconds and paired geometric changes with
automatic workers (72 pairs each, release build with the change).

| Link | Missing | Present | Change |
| --- | ---: | ---: | ---: |
| firedancer-dev | 6.57 | 5.08 | -20.8% |
| Ripgrep debug (W10) | 4.94 | 4.36 | -13.6% |
| Rust `elf_gnu_resolution` test | 4.73 | 4.27 | -11.3% |
| Clang release | 5.48 | 5.55 | +1.8% |
| Mold debug | 7.36 | 5.80 | -17.1% |

Clang showed no clear change. Repeating the test with the unmodified
linker also saved time on firedancer-dev, Ripgrep and Mold. The cache
checks the linker's build identity, so each build used its own cache.

Separate trials started each build in a fresh directory and timed the
first link, cache preparation and two reuses. Across 338 pairs
using automatic, one or four workers, `--no-fork` or `bald-elf`, the first
reuse improved clearly for Ripgrep debug with defaults (13%) and
firedancer-dev with four workers (25%). The sum of all four calls and
the later reuse showed no clear change (Holm at 5% across both directions
and all three clocks). The extra write happens during teardown, which
`--no-fork` includes in the caller's time.

## Worker counts and allocation

- On an i9-14900K, 16 workers instead of 32 reduced wall time on six
  workloads (0.72–0.86): idle workers compete with serial work. Rejected pool
  routes: one global count, lower or blanket single-eight leaves, late
  relocation-count and retained-pool routes, and a per-archive two-lane split.
- A count-only estimate undersized a Rust link with 74 arguments but 58 MiB of
  archive contents; byte-aware estimation took it from 26.26 to 21.52 ms.
- A pure bump allocator reduced allocation instructions but lost reuse and
  touched more cold pages; the magazine allocator combines bump allocation
  with size-class free lists. Compare end-to-end links when changing it.

### Parking idle workers during concurrent ELF links (i9-14900K, 2026-12-22)

Idle workers can compete with other links during serial phases. This
experiment uses Rayon's short search if another Bald link is registered
at pool creation. It cuts the empty search rounds before parking from
32 to two on this machine. Worker counts and CPU placement stay the same.

This applies to the ordinary, automatically sized pool for one-shot
x86-64 ELF links on hybrid Linux with at least 64 inputs. The existing
size estimate must put the link below 256 MiB and the link must have
no active jobserver. A worker can take longer to wake after a short
pause, so keep the normal wait when a link starts alone.

Plain releases at `3f0e213a4b` with and without the change. Replayed
497 Firedancer links and 37 Rust test links with warm inputs, fresh
ext4 outputs, default caches and CPUs 0–31 available at both job
counts. Each row uses 12 balanced pairs after a warm-up pair. Wall
time ends at the last rename and CPU time includes the driver and
teardown. Times are medians and changes are geometric means of
paired ratios. Compilation is excluded.

| Batch | Jobs | Wall ms | CPU seconds |
|---|---:|---:|---:|
| Firedancer | 8 | 983 → 895 (-8.9%) | 14.79 → 12.89 (-13.0%) |
| Firedancer | 32 | 644 → 616 (-4.3%) | 11.24 → 10.74 (-4.5%) |
| Rust tests | 8 | 494 → 491 (-1.2%) | 7.43 → 7.27 (-1.9%) |
| Rust tests | 32 | 454 → 449 (-1.1%) | 6.98 → 6.93 (-0.8%) |

Firedancer wall time fell 2.5% with eight jobs confined to CPUs 0–7
(10 pairs). Neither Rust wall-time change was conclusive. The earlier
prototype, which also shortened waits for solo and large links, gained
6–7% on Rust. GNU Make 4.3 with jobserver tokens (eight pairs at each
job count) and seven solo links (20 pairs each) showed no clear change
in wall time with the narrower policy.

Both linkers produced byte-identical outputs at matching paths in
each replay. The local GCC 13 startup objects `crtbeginS.o` and
`crtendS.o` differed from the historical Firedancer capture and were
held fixed throughout.

The choice is made once, so a link that outlives its neighbors keeps the
short search. Measured at `29d68eb339`: 120 Firedancer links with one larger
link queued last (40 pairs, CPUs 0–31, outputs identical). The tails are
`firedancer-dev` and debug Mold cut to 400 objects (200 MiB) and to its 520
smallest (171 MiB), with unresolved names ignored.

| Last link | Jobs | Batch wall ms | Last link ms |
|---|---:|---:|---:|
| firedancer-dev | 8 | 259 → 240 (-7.4%) | 35.5 → 33.4 (-6.5%) |
| firedancer-dev | 32 | 194 → 178 (-4.6%) | 53.6 → 48.3 (inconclusive) |
| Mold, 400 objects | 8 | 274 → 254 (-8.7%) | 51.9 → 47.9 (-12.2%) |
| Mold, 400 objects | 32 | 220 → 192 (-9.1%) | 88.3 → 65.0 (-17.9%) |
| Mold, 520 objects | 8 | 268 → 251 (-7.0%) | 47.3 → 44.8 (-5.8%) |
| Mold, 520 objects | 32 | 201 → 205 (inconclusive) | 65.4 → 67.7 (inconclusive) |

The worst case is a link whose neighbors finish at once. With only a sleeping
process registered as its peer (120 pairs), the 520-object link took 3.3%
longer (95% interval 1.1–5.5%). The other two showed no clear change.

Links on the automatic two-stage route never reach this choice: ripgrep's
release link (75 inputs, 108 MiB) keeps the normal wait beside other links.
Check that a profile shows `wait_until_cold_short` before timing a link here.

### Concurrent ELF links on a hybrid CPU (i9-14900K, 2026-12-21)

At 32 jobs, 227 of 497 Firedancer links each requested 16 workers
during input pricing. At `b46c047fdc`, a trace showed that only 669 of
those 3,632 workers took any work. Several links sampling load at
startup can each count the same idle CPUs.

On a Linux hybrid host, a one-shot x86-64 ELF link with automatic
worker selection registers before pricing if it has at least 64 inputs.
With four or more other links registered, it skips speculative thread
starts during full pricing. The pool can still create workers as needed.

In that situation a short link can also limit its worker count when
the entire performance CPU set fits the affinity mask and CPU quota.
Skip this limit with an attached jobserver, cache confinement or over
512 inputs. A full price of 256 MiB or more rules it out too. Price
the remaining inputs if the startup sample left the total unknown.

Take the largest of one, logical performance CPUs divided by active
links (rounded down), one worker per 24 MiB of total estimated input
and one per 4 MiB of estimated file input (both rounded up). A library
search counts for 2 MiB in the total only. Any tighter limits still
apply. A full-capacity thread count already selects automatic sizing.
Explicit smaller counts keep their existing behavior.

Plain releases at `75cccc600d`, matching manifests, warm inputs,
fresh ext4 outputs with default caches. Medians and geometric mean
changes over 16 paired rounds, 12 with the GNU Make 4.3 jobserver.
Times cover the batch and its driver, excluding compilation. Wall time
in ms ends at the final rename. CPU seconds include teardown. The Rust
workload replays 37 Cargo test links with varied code generation and
debug settings. A 1% margin and Holm correction cover both directions
and all three clocks across 45 combinations of build, options, placement
and job count.

| Batch | Jobs | Wall ms | CPU seconds |
|---|---:|---:|---:|
| Firedancer | 8 | 1,131 → 1,011 (-10.5%) | 17.92 → 15.25 (-14.6%) |
| Firedancer | 32 | 712 → 671 (-5.9%) | 12.66 → 11.59 (-8.4%) |
| Firedancer, GNU Make | 8 | 1,013 → 978 (-3.8%) | 8.63 → 8.12 (-5.8%) |
| Firedancer, GNU Make | 32 | 633 → 627 (inconclusive) | 11.20 → 10.71 (-4.1%) |
| Rust | 8 | 490 → 476 (inconclusive) | 7.60 → 7.35 (inconclusive) |
| Rust | 32 | 438 → 434 (inconclusive) | 6.81 → 6.69 (inconclusive) |

At eight jobs with `--no-fork`, which already skips thread preparation,
Firedancer took 1,116 → 995 ms (-10.9%). Restricted to efficiency cores,
where the new cap cannot apply, 16 jobs took 956 → 730 ms (-23.8%).
All replays checked output hashes. Both releases used the same local
GCC 13 `crtbeginS.o` and `crtendS.o`, which differ from the capture.

Of the 45 comparisons, 20 showed faster builds and 25 showed lower
CPU use. None showed a slowdown after correction. Sampling
the build separately at 32 jobs found a median peak of 537 live
threads before and 260 after, including the driver and teardown.

A repeat at `6a5f21c4ed` gave similar results. Firedancer finished
10.1% sooner at eight jobs, 6.8% sooner at 32 and 22.6% sooner with
16 jobs on the efficiency cores. All 36 pairs favored the change.

The savings depend on how many links overlap. Rebuilding 90 Rust test
executables with Cargo at 8 and 32 jobs included recompilation of
the test roots. Both fresh and warm linker caches gave changes within
1% in elapsed time across 12 pairs per setting, all inconclusive. Each
linker kept its own output and cache directories in the warm trials.

Dividing a CPU partition by the system-wide count of links slowed
four simultaneous ripgrep links by 18% when they were split
between two disjoint groups of eight CPUs, and 30% with four groups of
four. A separate prototype also halved an already narrowed mask a
second time. That cost four concurrent W10 links 13%.

A prefix can miss the most expensive archives. Wild priced at 5.8 MiB
in the sample and 657.8 MiB in full. Using the sample slowed a group
of four programs by 9.5%. That group here took 141.7 → 141.6 (-0.3%) ms.

An uneven build can end with a long job still running on two workers.
Equal division slowed firedancer-dev alongside seven test_aes links
by 23%. Here the same group took 32.3 → 29.8 (-8.0%) ms in 48 pairs.
The limit on file count matters too. A 2,048-object link with seven
256-object neighbors took 17% longer with just the total price rule.
Here the group took 8.4 → 7.8 (-5.9%) ms over 128 pairs. Spreading
about a million relocations across 256 objects with the same neighbors
exposed a 41% loss with that rule. Allowing for the file bytes as well,
the group took 12.7 → 12.5 (-0.1%) ms in 72 pairs.

### CPU placement and worker count on an i9-14900K (2026-12-20)

An explicit `--threads=16` skips automatic pool selection and placement.
It does not specify which CPUs run the link. Compare against automatic
selection when tuning either setting. On this host CPUs 0–15 are the
eight performance cores with SMT, CPUs 16–31 the efficiency cores.

Multi-format `bald` at 6a10536a84, plain release, Linux 6.17, fresh
ext4 outputs, warm inputs, normal layout and a new private cache per link.
Median foreground milliseconds over 12 balanced four-way rounds. “All”
starts the linker with all CPUs available. “P” includes `taskset -c 0-15`
on the linker alone. Automatic width can change with the mask.

| Input | All, auto | All, 16 | P, auto | P, 16 |
| --- | ---: | ---: | ---: | ---: |
| Mold debug | 151 | 155 | 125 | 126 |
| rustc-driver | 104 | 135 | 95 | 96 |
| ripgrep debug | 38 | 61 | 35 | 36 |
| PyTorch release | 137 | 137 | 113 | 113 |
| Firefox release | 180 | 201 | 169 | 167 |
| Bevy dylib | 937 | 963 | 1,140 | 1,144 |
| Zed debug | 629 | 672 | 823 | 830 |

With automatic workers the P mask helped Mold, rustc-driver and
PyTorch and hurt Bevy and Zed, here and in eight further rounds with
the cache off and scorecard layout. Those directions cleared the 1%
margin with Holm correction across 70 paired comparisons, both
directions tested together. Keep the setting per target. Pinning Cargo
would affect the compilers as well.

In two separate CPU-clock profiles per setting, efficiency cores
accounted for 12 of 1,982 samples on rustc-driver with automatic
placement and 1,591 of 2,317 with 16 workers requested. Both started
with all CPUs available. No samples landed on efficiency cores in
any of the seven P-mask cases profiled at automatic width.

### Automatic placement after counting ELF inputs (i9-14900K, 2026-12-20)

The manual affinity measurements above predate this change. A full
input census can select a single pool before the builder runs. The
builder treated those 16 workers (12 for a fresh shared library like
Firefox) like an explicit request and skipped performance-core placement.

On Linux, automatic one-shot x86-64 ELF links now prefer performance
CPUs for those pools when the inherited mask allows at least one logical
CPU per worker. A busy machine, another registered link or a route that
uses both core types keeps the wider mask. This change left explicit
limits alone. See below for the subsequent measurements on small limits.
Requests for the full host capacity normalize to automatic sizing.

Plain release `bald` with warm inputs on ext4. Median foreground
milliseconds in balanced interleaved rounds. Against 08427f6188, the
default column uses a new output and empty private cache (14 pairs).
Fresh uses scorecard layout and cache off (12 pairs). Rewrite uses
the same settings with an existing output (12 pairs at 8762bedbbf).

| Input | Default | Fresh | Rewrite |
| --- | ---: | ---: | ---: |
| Clang release | 117.4 → 88.5 | 109.4 → 85.0 | 111.6 → 79.8 |
| Mold debug | 155.1 → 129.3 | 149.4 → 128.7 | 114.5 → 99.6 |
| PyTorch release | 138.5 → 113.0 | 130.5 → 109.8 | 124.9 → 103.0 |
| Firefox release | 184.5 → 172.1 | 176.2 → 166.8 | 191.0 → 161.8 |

All four also improved on fresh outputs in 18 rounds at 8762bedbbf
with an identical baseline copy. Firefox was the smallest and most
variable fresh gain. Bevy, Zed and Chrome kept both core types.

Register before counting inputs. Preferring the same CPUs unconditionally
cost a simultaneous Clang and PyTorch pair 19% to finish (10 rounds at
ea0985b781). Registering only after pricing let Clang take those CPUs in
11 of 12 simultaneous starts. At 08427f6188, early registration left both
on the full mask in 10 of 12 starts with defaults and 10 of 12 with
`BALD_THREADS=32`. Clang can still choose first while the other process
parses arguments. A separate 36-round timing on defaults at 8762bedbbf
gave 159.9 → 159.9 ms for the pair.

### Small explicit ELF worker limits (i9-14900K, 2026-12-22)

With `--threads=8`, 83% of W10 CPU samples ran on efficiency cores.
The automatic pool already preferred the performance cores. An explicit
width bypassed that choice. On a quiet host the one-shot driver can
place the calling thread before pricing, so the pool inherits its mask.
W10 then spent under 1% of samples on efficiency cores. The requested
number of workers stays the same.

Use this only on hybrid Linux hosts for x86-64 ELF, at least 64 inputs
and a limit of 1–8 from the command line or `BALD_THREADS`. Require the
whole online CPU set and enough quota to use it, no advertised jobserver,
at most two other runnable tasks at the first check and at least two
logical performance CPUs per requested worker. Register before checking
for other links and reuse the usual placement and load checks. As with
automatic placement, a later arrival can still start alongside the link.

Plain release `bald` at d119edb73c with identical manifests, 24 balanced
pairs per setting. Median foreground milliseconds on ext4 with warm
inputs, new outputs and empty private caches.

| Workers | Firedancer dev | W5 C++ debug | W10 Rust debug | rustc-driver |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 79.1 → 73.7 | 20.6 → 16.7 | 128.1 → 122.2 | 462.4 → 445.9 |
| 2 | 51.8 → 43.9 | 17.4 → 13.0 | 77.0 → 71.0 | 264.4 → 256.5 |
| 4 | 40.8 → 29.8 | 16.0 → 9.4 | 51.8 → 41.3 | 157.9 → 150.3 |
| 8 | 35.7 → 23.7 | 13.6 → 8.1 | 42.5 → 30.0 | 112.5 → 105.1 |

Across eight links at those four limits, 30 of 32 foreground times and
30 of 32 times through exit improved beyond 1% (paired log ratios, Holm
at 5% over both clocks, both directions and eight automatic controls).
The two smaller limits on rustc-driver were inconclusive for foreground
time. None of the automatic controls changed reliably.

At eight workers, Clang, Mold, PyTorch and Firefox improved 7–8% in
16 pairs each. Bevy and Zed were inconclusive. With the cache off and
private input copies evicted before each run, Firedancer dev improved
8.6% and Clang release 6.6% (12 pairs each).

Build throughput is a separate question. With Make or the Python
driver running 8 or 32 jobs, none of 24 settings showed a reliable
elapsed or CPU change on 497 Firedancer links and 37 Rust test links
(12 pairs each, fresh outputs). The two largest estimates of a
slowdown on two-worker Firedancer links got separate repeats. With
eight jobs under Python the change was +1.2% (95% interval −1.0 to
+3.3%, 48 pairs). With 32 jobs under Make it was +0.3% (−0.8 to
+1.4%, 40 pairs). This leaves room for small costs. Each pair used
the same local GCC 13 startup objects. Two of those differ from the
historical capture. All output hashes matched at a fixed path.

## Updating the x86-64 hot-function order (i9, 2026-12-20)

At 6a10536a84, five runs per personality of `scripts/symbol-order.py`
sampled 3,243 names. `scripts/link-ordered.sh` matched 3,012 for
`bald` and 2,990 for `bald-elf`, down from 3,778 and 3,714 with the
repository list. Appending the 191 missing names to the repository
order placed 3,968 and 3,902. For archive-01 that cut median minor
faults in the linker's executable mapping from 137 to 111 and 135
to 118 respectively (10 traces, one worker, no fork, CPU 2).

I relinked the same compiled objects with five lists and measured
eight inputs outside the training set (archive-01/25/100, shared-dso,
cxx-release, w7-fsections, rust-release and custom-sections). With
fresh ext4 outputs, warm inputs, cache off and automatic workers, the
191 additions changed geometric mean foreground time by +1.2% for
`bald` and +2.9% for `bald-elf` over 20 interleaved rounds. Timing
the eight links back to back with `--no-fork` gave −1.0% and +0.9%
over 80 rounds. All four 95% intervals included no change. Keep the
current list until fewer code faults translate into faster links.

## Chrome-scale links

Mold README corpus, 96-thread EPYC, ext4; ratios are candidate/current.

| Candidate | Observation | Decision |
|---|---|---|
| Read cutoff 512 KiB or 1 MiB instead of 256 KiB below 4 GiB of input | 512 KiB geomean 0.988, recheck 0.991-1.009; 1 MiB about 1.02 | Keep 256 KiB |
| Read cutoff 64, 16 or 4 KiB on Chrome release | 1.04, 1.10, 1.20 | Keep reading medium inputs |
| Read cutoff 64 or 256 KiB instead of 16 KiB at 4 GiB of input | Chrome debug x86-64 1.005 and 1.136, arm64 reused 1.079 and 1.224 | Keep 16 KiB |
| Explicit `--threads` 40/48/64 on Chrome release | 1.057-1.069 over 12 rounds (an 8-round run suggested the opposite) | Keep the automatic policy |
| 32 name shards instead of 16 | Chrome release x86-64 0.972-0.977, Chrome debug 1.068, seven other release links 1.004-1.025; nothing on the i9 | Keep 16 |
| Skip `lazy.retain` when no table is deferred | No change | Keep |
| A process-wide mutex around each input `mmap` | expand 418-438 ms against 250-288 ms | Keep the kernel's `mmap_lock` |

The name-shard loop is memory-latency bound, not short of threads: a Chrome
debug shard takes 76 ms with 4 threads and 105-117 with 16 or more.

`--stats`, `--time-trace` and route recording once made every arena
allocation update one shared atomic, overstating allocation-heavy phases
(relocation parsing about 5x on Chrome). Phase timings from that era are not
comparable.

Chrome debug's resolve phase allocates 2.9 GB. When the page cache holds most
memory, `/proc/buddyinfo` shows few free huge-page blocks, so
`bald-memory-advice` caps huge-page advice and resolve spends much of its
time in the kernel's LRU lock. Large-link timings on such hosts vary with
free high-order memory.

Deferring allocated COMDAT members' CREL tables to first use (a third of
Chrome debug's allocated relocations belong to discarded copies) saved 840 MB
and 35 ms in extract, but relocation scanning and the writer then decoded the
winners and layout rose by 110 ms. A separate parallel decode beside
resolution was worse. Decoding at parse reads the table while the object's
bytes are hot; later decoding re-reads cold tables and faults fresh arena
pages. Keep eager decoding.

## Output page dirtying on Linux 6.8 ext4

ext4 on Linux 6.8 dirties output pages one 4 KiB page at a time under one
per-file lock, peaking around 4.3 GB/s from 4 threads up. A reused output's
cost depends on whether its pages are still dirty from the previous link:
ClickHouse debug (6 GB) took 1.22 s a second after a previous link but 1.73 s
after `sync`. Back-to-back benchmark rounds see the dirty case; a relink after
the kernel's 30 s writeback sees the clean one.

- Building `.gdb_index`'s symbol table beside the write cut the post-write
  phase on Chrome debug arm64 from 400 to 270 ms but saved nothing end to
  end: the output's background unmap re-dirtied its pages under the same lock
  and the index tail's faults queued behind it.
- `pwrite` instead of a shared mapping (4.6 GB probe, write plus unmap):

  | Output | Shared mapping | `pwrite` |
  |---|---:|---:|
  | fresh | 2.39-2.45 s | 3.02-3.20 s |
  | reused, pages dirty | 1.10-1.13 s | 1.04-1.09 s |
  | reused, pages clean | 1.57-1.59 s | 1.32-1.41 s |

  A mapping pays the lock twice per page (dirtying, and unmapping re-marks
  it), but `pwrite` cannot start before the bytes exist, while the mapping is
  prepopulated beside the input phases. Fresh outputs lose outright, so it was
  not adopted.

## AArch64 range-extension thunks on Chrome

Thunk work beyond one address assignment is 33 ms (release arm64) and 176 ms
(debug arm64), against Mold's 56 ms on release. Only about 2.1M of 9.1M calls
need planning, but all are collected because routing re-checks every call
against the final layout.

- A sorted boundary list replacing `boundary_below`'s per-query scan (tried
  twice, per output section and per calling section) left layout unchanged:
  sorting costs what the scans did.
- A single-pass placement could remove at most the planning assignment (about
  2%); planning without symbol values would duplicate `resolve_general`'s
  IFUNC, `.eh_frame`-label and merge cases. Neither is worth the risk.

`--gc-sections` removes only 6% of `w8-gc`'s allocated sections, so building
GC edges lazily from the roots would save little.

## ICF

With both linkers at 32 CPUs, Bald's user CPU is close to Mold's; kernel time
accounts for most of the lead, so user-space wins decide CPU-bound hosts.

- ICF's `build_candidate` is memory-latency bound (dependent loads per
  relocation). Trusting the 64-bit seed instead of exact comparisons saved
  nothing on x86-64 and 25 ms on arm64, and changed outputs: the seed alone
  merges sections the exact comparison keeps apart.
- A dense per-global target table cut candidate building by 4-7 ms but cost
  2-5 ms to build, mostly for globals no candidate references; whole-ICF
  times overlapped the baseline.

## Scheduler time in profiles

In 40-worker pools, profiles put 16-20% of large release links in Rayon and
crossbeam. That is the wide pools' deliberate 256-round idle search (see
`third-party/rayon-core/BALD-PATCH.md`), not lost work. Holding one epoch pin
across a steal sweep, or `skip_empty_stealers` for ELF pools, did not change
wall time. Read this share as idle spinning before trying to remove it.

## Large-C++ candidates against Mold

| Candidate | Observation |
|---|---|
| Relocation prefetch; XXH3 merge hashing | All twelve comparisons inconclusive |
| Prefetch plus XXH3 together | Godot reused improves, Blender debug reused regresses |
| Select that bundle for a 2–8 GiB input census | Godot reuse regresses |
| Archive-scan sharing, 48-worker placement, stored-string prefetch (all combinations) | None passes the no-regression rule; archive sharing's ~0.9% aggregate gain hides a Blender release reuse/fork regression |

Selective distinct-count sizing of merge tables was kept: 492 MiB (3.30%) less
peak RSS on Blender debug with no clear latency change.

## Instruction counts versus wall time

Measure single-thread `instructions:u` pinned to one P-core (`taskset`,
`cpu_core` counter only: summing hybrid counters unpinned mis-scales by up to
20%), then confirm with paired wall time. Instruction cuts mostly did not
become time:

| Change (not shipped) | Instructions | Wall time |
|---|---|---|
| Plain-relocation fast loop in `apply_section`, inline section/relocation fast paths, `.eh_frame` cursor | Godot -2.7%, Clang -4.9%, Chrome debug arm64 -6.7% | Neutral to +1-3% |
| Merge scan: sampled sketch, inlined second hash, pointer scatter, sized radix | Godot -7.7% | Neutral |
| Inline short `memcmp`; dynamic-relocation and CREL tweaks | <0.1% or worse | Not run |
| Relocation-apply prefetching; page-indexed aarch64 veneer-route table | Halved apply-section stall samples | Neutral to +1% |
| ICF candidate, refinement and partition prefetches | Stalls -20-75% | Flat or higher cycles: that work already overlaps its misses |

Godot debug and Clang release are memory-latency bound and did not move for
anything; Clang release's A/A spread alone was 0.90-1.20.

Skipping the merge scan's second hash for pipelined links (archives of 1 GiB
or more) was neutral where the hash is unused and cost 15-26% on Godot debug,
ClickHouse debug and Firefox debug, which use it. A better predictor (merge
bytes per member byte) exists, but its best case is neutral, so the 1 GiB rule
stays.

Ranking functions by `cycle_activity.stalls_l2_miss` rather than cycles finds
loops waiting on scattered loads; prefetching those paid. Per-symbol stall
samples need `-c 1000003` or more on 16 threads (`perf_event_max_sample_rate`
is 5000); smaller periods throttle and track wall time instead.

## Component experiments

- C³: a stable-to-unstable sort (node IDs make stability unnecessary)
  regressed mixed graphs about 5%.
- APS2 length scanning: earlier bulk scans regressed 64-bit relocations or
  extreme-width values before the word-at-a-time SLEB counter.
- Build-ID digest: 256-bit VAES is faster in isolation, but full-link screens
  stayed inconclusive.

## LLD-order archive extraction

Chrome links run as `ld.lld`, whose order Bald replays on one thread
(`lld_order::settle`). What remains of that drain is `append_references`
(2.78M symbols, about 11 ns each, almost all doing work). Not kept:

| Candidate | Observation |
|---|---|
| Prefetch the state of the symbol eight ahead | No change; the 3 MB of states stay in L2 |
| Prefetch the provider record eight ahead | No change |
| Skip the unused-definition check for unresolved definitions | No change |

A per-member list of resolved definitions and references would shorten the
walk but costs 8 bytes a symbol for every lazy member, extracted or not.

Serial stretches left in that link:

| Where | Time | Why it is left |
|---|---:|---|
| Digest and discard of the output's last chunks (`write_parallel`) | 45-50 ms | Bound by the page-cache lock; executable chunks cannot be hashed before code fill ends |
| `gc_pre::precompute_pipelined` assembling per-file pieces | 10-15 ms | The other side of its join finishes first; a parallel version must scatter FDE vectors by file |
| Building the drain's read list | 5 ms | Order-dependent |

## Huge-page advice when free huge memory runs out

Advice budgets from one `/proc/buddyinfo` snapshot at startup outlived the
free blocks when a test suite ran beside the link: Chrome release's write
phase took 844 ms instead of 127 ms, with 5.3 CPU-seconds in
`__alloc_pages_direct_compact`. `bald_memory_advice::pressure` therefore
resamples (at most every 8 ms) and below 128 MiB grants no more advice and
marks the rest of the allocator's reservation `MADV_NOHUGEPAGE`. With no free
blocks at all, Chrome release takes about 1.05 s instead of 0.75 s (its 2 GiB
of input copies fault 600,000 small pages); smaller read cutoffs did not help
(64, 16, 4 KiB: 1.33, 1.05, 1.14).

The allocator can also advise its own mappings before the link has
priced any input. In particular, mimalloc's first arena retained its
advice even with zero free 2 MiB blocks. Lifting the process restriction
during symbol resolution let faults there compact memory synchronously.
A large ELF link now keeps the restriction when fewer than eight blocks
are free, the existing cutoff for Bald's heap advice. The pressure
watch also closes the metadata window when it withdraws the budgets.
An explicit allocator policy and the output mapping have separate controls.

On a Ryzen 7950X3D with Linux 6.8 and no free 2 MiB blocks in Normal,
the four measured Chromium release links went from 115 kernel
`mm_compaction_begin` events in the linker to zero (2027-01-01).
These are two reversed pairs per target at eight physical cores, with
the inputs and binaries locked in memory, a fresh tmpfs output,
`--no-fork --stats --build-id=none` and perf stat. Wall time includes
the counter wrapper. The output digests matched. Treat these times as
a test of fragmented memory only.

| Target | Resolution before (ms) | Resolution after (ms) | Total before (ms) | Total after (ms) |
| --- | ---: | ---: | ---: | ---: |
| x86-64 | 340 / 260 | 137 / 134 | 1308 / 1245 | 1085 / 1093 |
| Arm64 | 231 / 249 | 140 / 139 | 1458 / 1460 | 1345 / 1353 |

## Measurements behind the transparent huge-page policy

These results come from the original policy changes in
[`bald-memory-advice`](../crates/bald-memory-advice/src/lib.rs).
A 2 MiB fault saves up to 511 small faults. One thread has to clear the
whole page while other workers can be waiting. Partly freed pages can split.

* **ELF metadata (1722ad9a5c, Ryzen 7950X3D, 2026-12-17).** Lifting the
  process restriction from the end of startup through symbol resolution
  gave a 1.13× speedup for custom-sections and 1.01–1.02× for bevy-dylib
  and the archive cases compared with keeping it set. Every other
  scorecard row and all 21 README links were level or faster. Huge pages
  throughout made w10-rust-dbg 27% slower. Keeping them enabled from
  startup through layout made it 3% slower. The ext4 write window below
  addresses a separate effect on shared output files.
* **Large ELF links where huge pages are only for advised memory (EPYC
  9454P, 96 CPUs, Linux 6.8, `enabled` = `madvise`, 2026-12-26).** The window
  above did nothing for the bump heap here: Bald's own advice stayed off, so
  no fault there could take a huge page. Page faults of release links had
  risen by 22-42% between 14 and 19 December, and Firefox release's time by 17%.
  With 256 MiB of inputs or more, `advise_metadata` lets the advice through and the window stays
  open through layout. Paired medians of the time against the parent:

  | Release link | 4 threads (9 rounds) | default (20 rounds) |
  | --- | ---: | ---: |
  | Chrome arm64 | 0.932 [0.922, 0.953] | 0.936 [0.913, 0.955] |
  | Chrome x86-64 | 0.952 [0.948, 0.966] | 0.932 [0.921, 0.952] |
  | libmergedlo | 0.947 [0.929, 0.962] | |
  | Firefox | 0.953 [0.952, 0.959] | 0.892 [0.816, 0.999] |
  | Blender | 0.954 [0.933, 0.975] | 1.031 [0.948, 1.098] |
  | TensorFlow | 0.965 [0.944, 1.004] | |
  | Clang | 0.970 [0.967, 0.995] | |
  | ClickHouse | 0.972 [0.960, 0.986] | |
  | PyTorch | 0.976 [0.958, 1.014] | |
  | Godot | 1.002 [0.989, 1.013] | 1.038 [0.968, 1.082] |

  Debug links are level within noise. Peak anonymous memory grows by 3%
  (Chrome) to 6% (ClickHouse). At the default width, Blender, ClickHouse and
  TensorFlow lose in the write what the earlier phases gain: output pages are
  prepared beside layout, and a shorter layout leaves more of them to fault in
  the write. Six or eight preparation helpers instead of four did not change
  that. Not kept: a threshold of 16 MiB (w6-nogc 6% slower at 4 threads) and
  huge pages throughout (`MIMALLOC_ALLOW_THP`: Blender's write 52 to 80 ms).
  Without free huge pages, the advice given anyway cost Firefox, PyTorch and
  libmergedlo debug 2-4%, hence a bound. Not measured: a host whose
  `enabled` is `always`, where only the longer window is new.
* **Arenas of large ELF links, and part of the free pages (same host,
  2026-12-26).** The advice above left out the worker arenas, which on x86-64
  stayed on small pages because most links fill them only partly. A link of 256
  MiB of inputs reads them whole into the arenas: 218,000 of the 313,000 faults
  of Chrome's input phase were `pread` filling them. With the arenas advised from
  their first 2 MiB block, Chrome's page faults fall from 839,000 to 74,000 and
  that phase from 172 to 89 ms. Paired medians against the parent:

  | Release link | 1 thread (3 rounds) | 4 threads (7 rounds) | default (14 rounds) |
  | --- | ---: | ---: | ---: |
  | Chrome x86-64 | 0.879 [0.876, 0.879] | 0.884 [0.879, 0.887] | 0.848 [0.838, 0.863] |
  | Chrome arm64 | | 0.899 [0.889, 0.901] | 0.872 [0.865, 0.880] |
  | Firefox | 0.896 [0.884, 0.899] | 0.920 [0.910, 0.934] | 0.904 [0.796, 0.941] |
  | Blender | | 0.943 [0.936, 0.958] | 0.953 [0.913, 0.973] |
  | TensorFlow | | 0.921 [0.910, 0.940] | 0.971 [0.951, 1.007] |
  | libmergedlo | | 0.932 [0.923, 0.936] | 0.962 [0.918, 1.029] |
  | PyTorch | | 0.950 [0.938, 0.972] | 0.996 [0.930, 1.064] |
  | Clang | | 0.951 [0.950, 0.975] | 1.012 [0.972, 1.051] |
  | ClickHouse | | 0.968 [0.962, 0.990] | 0.998 [0.974, 1.046] |

  (The 4-thread column is from the prototype with the same policy.) Debug links
  take 0.93-0.97 at 4 threads and are level at the default count. Peak anonymous
  memory grows by 2-4% (Chrome), 8-12% (ClickHouse) and 6-13% (libmergedlo).

  Metadata that did not fit in a quarter of the free huge pages had none of them,
  and a page cache that fills the memory leaves few free. Such a link now has up
  to three quarters of what is free. With 4-5 GB free, ClickHouse takes 0.932
  [0.915, 0.944] and TensorFlow 0.879 [0.872, 0.901] of the time at 4 threads.
  With under 200 MB free, Firefox takes 0.97 and the others are level. Check
  orders 9 and 10 of `/proc/buddyinfo` before comparing timings: with none
  free, Chrome takes 723 ms where it otherwise takes 570.
* **PE (7b7cdacebb, Ryzen 7950X3D, 2026-12-18).** Restoring huge pages
  before worker startup cost tiny DLLs 5–7% compared with restoring them
  on the pool. Against disabling them throughout, the pool policy took
  0.72× the time on MinGW ripgrep, 0.82× on MSVC SQLite and 0.85× on
  MSVC zstd. Synthetic DLLs with 500, 2,000 and 8,000 objects took
  0.97×, 0.90× and 0.90× as long, respectively.
* **Wasm (3f33db8348, Ryzen 7950X3D, 2026-12-18).** The bump heap fills
  throughout the link. Restoring huge pages throughout gave 1.26–1.54×
  speedups on large-code cases, 1.11–1.25× on ripgrep and up to 1.49×
  on scaled core cases. Tiny links were level. Restoring them only through
  input loading, resolution or layout left 5–50% of the losses in place.
* **Mach-O (2026-12-18).** Small links, the majority on Apple targets,
  were 5–20% faster with huge pages disabled. None of the tested phase
  windows or size thresholds kept that gain while recovering the 5–10%
  benefit on larger links.
* **Mach-O by size (EPYC, 96 CPUs, Linux 6.8, 2026-12-25).** A threshold
  does work there. Clang took 88,600 faults, Mold 7,100. With huge pages from
  16 MiB of inputs (4 MiB on one worker, `bald_elf_estimate::macho_huge_pages`):

  | Inputs | 1 thread | 4 threads | default |
  | --- | ---: | ---: | ---: |
  | One 2 KB object, always on | 3.6 → 5.2 ms | 3.9 → 5.2 ms | 3.9 → 5.1 ms |
  | 6 MB of objects, always on | 18.5 → 14.6 ms | 11.7 → 11.4 ms | 12.1 → 13.3 ms |
  | 29 MB of objects | 80 → 53 ms | 40 → 34 ms | 36 → 28 ms |
  | Clang (215 MB) | 966 → 792 ms | 294 → 260 ms | 156 → 130 ms |
  | Bald debug | 5,839 → 4,645 ms | 1,792 → 1,431 ms | 810 → 636 ms |
* **Immediately filled buffers (a7cae29b80, i9, 2026-12-11).** The s390x
  CMake debug link transcoded 1.3 GB of objects. Huge pages saved 9% at
  eight workers and cost 3–6% at 16–24.
* **Worker arenas (f325b09832, 16-core Zen 4, free huge pages available).**
  Leaving heap and large-buffer advice unchanged and turning off arena
  advice saved 29 ms on Zed debug (3.2%), 13 ms on Bevy's dylib, 85 ms
  on Chrome debug and 143 ms on Clang debug (6.4%). No scorecard case
  slowed down.

## Let the ELF output use ext4 large folios (i9, 6.17, 2026-12-20)

The x86-64 `bald` launcher disables transparent huge pages for the heap.
It temporarily lifts that process restriction while reading and resolving
ELF inputs (1722ad9a5c). Restoring it before layout also blocked the
benefit of the writer's existing `MADV_HUGEPAGE`, even though the syscall
succeeded. Standalone `bald-elf` did not install this policy (it does since
2026-12-22).

Lift the restriction for mapping and parallel writes of outputs at least
2 MiB on large-folio ext4 (Linux 6.16 or later). The process flag must
stay clear through the faults. Keep Bald's own heap advice off and restore
the process flag even on an error. This still affects other allocations
while writing. Startup, layout, page preparation and embedded links keep
their existing policies.

Fresh outputs on a Core i9-14900K, NVMe ext4, plain release `bald` built
at b394ad5d70 with and without just this change. Medians in ms over ten
interleaved rounds with warm inputs, automatic threads, fork mode and
the linker cache disabled.

| Input | Stock | Allow large folios during writes |
| --- | ---: | ---: |
| Mold debug | 1,060 | 155 |
| rustc-driver | 291 | 105 |
| ripgrep debug | 94 | 47 |
| Bevy dylib | 1,294 | 1,156 |
| Zed debug | 621 | 615 |

On rustc-driver at 9ad778a50b a fresh-only prototype cut write-phase
faults from 41,225 to 4,256 and the write from 211 to 26 ms. In separate
CPU-clock profiles, `native_queued_spin_lock_slowpath` took 2,697 of
5,689 samples on stock and 11 of 2,045 with the prototype. The effect
also depends on how an existing file is populated. Over one retained
Mold debug inode, stock and the fresh-only prototype took 300 and 302 ms.
Extending the scope to retained outputs gave 122 ms. Over a retained
rustc-driver output the difference was within noise. Do not infer an
unchanged-cache speedup or skip preparation of very large outputs.

### Historical baselines for the ELF write and symbol changes

Most of the fresh-file speedup here recovered a regression in
bc3f858384 (same tree as 628743b67b in the Ryzen notes). The x86-64
heap policy also disabled large file pages. The older `v1.1.0` tag
still lifted the restriction after startup. All six builds below
report 1.1.0, so identify them by revision.

Multi-format `bald`, same i9 and kernel, medians in ms over 12 balanced
six-way rounds per input. Plain release builds, automatic workers,
fork mode, warm inputs, new ext4 files, scorecard layout and cache
off. Compare 59f73343c0 → bc3f858384 for the regression and
062476bd0b → d709f8b13f → 6a10536a84 for the two fixes.

| Input | v1.1.0 | Before policy | With policy | Before fixes | Output fix | Both |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Mold debug | 159 | 157 | 1,058 | 1,047 | 152 | 151 |
| rustc-driver | 103 | 103 | 286 | 279 | 99 | 96 |
| ripgrep debug | 31.8 | 30.5 | 77.9 | 79.1 | 32.8 | 30.9 |
| PyTorch release | 137 | 138 | 610 | 612 | 135 | 132 |
| Bevy dylib | 1,176 | 1,167 | 1,330 | 1,317 | 1,173 | 895 |
| Zed debug | 641 | 637 | 635 | 617 | 610 | 623 |

The ELF bytes matched within each chain. Only ripgrep and Zed differed
between chains, entirely in the TLS instruction bytes changed by
564e36a53f and the resulting build IDs.
Three separate `--stats` runs per build put rustc-driver's write at
27 → 216 ms across the regression and 214 → 26 ms across the fix.
A fresh ext4 output on a kernel with large folios makes a useful check
for changes to process memory policy, even if those changes save heap
work elsewhere.

## Preparing stripped ELF outputs (x86-64, 2026-12-20)

A debug input can predict a multi-GiB image even with `--strip-debug`.
Blender had 4.5 GiB of live copied sections, 4.2 GiB non-allocated.
Preparing 2 GiB for the 505.5 MiB output left `ftruncate` dropping dirty
pages for 195 ms in one trace. This ran beside the writes and often
finished last. Skipping preparation outright slowed stripped PyTorch
and TensorFlow by 17–19% in an exploratory six-pair run.

On x86-64 Linux with ext4, reserve the blocks
as before but initially prepare at most 256 MiB of a fresh, stripped
reservation of 2 GiB or more. Once COMDAT selection or GC identifies
the live bytes, drop non-allocated sections from that estimate. Keep
the existing margin on the rest and allow a third of the input symbol
and string tables unless stripping all symbols. These captures retained
34–60% of those tables with `--strip-debug`. Writers fault any shortfall.
This only schedules page faults. Layout still decides what to emit.
Keep the original lead time on unstripped images. The same initial
limit slowed unstripped Clang in the trial.

Plain release `bald` from `d2db7f17d9` with and without this scheduling
change. Automatic workers, Linux 6.17, fork mode, warm inputs, new
ext4 files, large C++ debug captures with `--strip-debug`. Foreground
medians in ms over 16 balanced pairs with the scorecard layout and
cache off, and 14 pairs with default layout and empty private caches.
Changes are geometric means of paired time ratios for cache-off links.

| Input | Output MiB | Cache off | Change | Default |
| --- | ---: | ---: | ---: | ---: |
| Blender | 505.5 | 561 → 435 | -23.0% | 565 → 425 |
| Clang | 612.6 | 474 → 387 | -18.0% | 477 → 384 |
| Firefox | 717.6 | 707 → 612 | -13.5% | 713 → 616 |
| ClickHouse | 939.2 | 712 → 633 | -10.6% | 715 → 639 |
| PyTorch | 1,099.1 | 391 → 391 | +0.2% | 391 → 387 |
| Chrome | 2,260.6 | 1,792 → 1,798 | +0.1% | — |
| TensorFlow | 2,502.2 | 2,182 → 2,197 | +0.7% | — |

Blender, Clang, Firefox and ClickHouse cleared a 1% gain in both
columns and when timed through exit of all descendants (Holm at 5%
over 24 comparisons in both directions for each clock). The other
three showed no clear change. Blender and Clang also improved with
eight threads, with `--no-fork` and with `bald-elf`. No speedup was
apparent rewriting existing files, which retain their previous limit.

The symbol table matters. With `--strip-all`, PyTorch's output fell
to 459 MiB and the new preparation saved 13.4% over 12 pairs. With
`--strip-debug` it kept 60% of its input tables and needed 1,099 MiB.
Independent `perf stat` runs of `--no-fork --strip-debug` counted 40.5%
fewer minor faults for Blender and 26% fewer for Clang. CPU time fell
15% and 11%, respectively.

Two release builds gave identical SHA-256 values for every input.
Poisoning each file and linking over it restored its bytes in place.
The 21 further checks included tmpfs, one worker, GC, retained
relocations, both stripping modes and two AArch64 outputs. Blender,
Clang, ClickHouse and Chromium ran their version commands, including
ARM64 Chromium under QEMU. Clang also compiled and ran a C program.
The shared libraries had structural and byte comparisons only.

### Ordinary ext4 pages on a Ryzen 9 7950X3D

The original policy required both hybrid cores and large ext4 folios.
On Linux 6.8 the Ryzen has neither, yet it also pays to avoid faulting
pages that the link will immediately discard. Use the existing filesystem
probe to select the same stripped estimate on both hosts. Reused files
still start from their previous length. The separate large-folio policy
for faulting pages at write time is unchanged.

Exploratory replay of the same C++ captures on `c26580ad43` with and
without this change. Plain release, automatic workers, fork mode, warm
inputs and fresh ext4 files. Each cell gives foreground medians in ms
from four order-balanced pairs after warm-up. Changes are geometric
means of paired time ratios with the cache off. Default uses a new
private cache per link. All links used `--strip-debug` except the
`--strip-all` row.

| Input | Cache off | Change | Default |
| --- | ---: | ---: | ---: |
| Blender | 607 → 484 | -19.0% | 691 → 483 |
| Clang | 564 → 477 | -16.2% | 541 → 489 |
| Firefox | 979 → 717 | -25.1% | 967 → 725 |
| ClickHouse | 943 → 763 | -17.9% | 977 → 744 |
| PyTorch | 509 → 507 | +1.0% | 513 → 511 |
| PyTorch, `--strip-all` | 450 → 385 | -13.0% | — |
| Chrome | 2,225 → 2,218 | +0.7% | — |
| TensorFlow | 2,491 → 2,409 | -3.1% | — |

Blender, Clang, Firefox and ClickHouse were faster in all 32 pairs
across the two modes. Only the cache-off Firefox and ClickHouse results
cleared the 1% margin after Holm correction over both directions of
the 13 comparisons. The same two cleared it when timing through exit
of all descendants. In two separate pairs running `bald --no-fork`,
`perf stat` counted 18%, 8%, 23% and 15% fewer minor faults. CPU time
fell 17%, 6%, 14% and 13%. PyTorch with `--strip-debug` was within
0.3% on both counters.

All output bytes matched. Overwriting each file with 0xa5 and relinking
restored the bytes on the same inode. This also passed on tmpfs with
one worker for Blender, Clang and both PyTorch links. Executables ran
their version probes and Clang compiled and ran a C program. The shared
libraries had structural and byte checks only.

## Fresh output preparation against large folios (i9, 6.17, 2026-12-10)

Wild 0.10.0 links ClickHouse release in ~500 ms to Bald's ~595 ms. Its GC
keeps more and it writes fewer locals, but the measurable difference was the
fresh output: Bald prepared its 1.3 GB, 4 KiB page by page during input
processing (`bald-output-populate`), 350k of the link's 600k faults and
memory bandwidth taken from the front end. Wild only advises
`MADV_HUGEPAGE` and lets its writers fault: ext4 from 6.16 maps up to 2 MiB
per fault. Huge-page advice on Bald's preparation map instead cut the faults
to Wild's level but ran preparation fast enough to slow expand and layout by
~30 ms. Skipping preparation and faulting at write time (the non-streaming
route already advises) took ClickHouse release to ~575 ms.

The catch is contiguous memory. With 60 GB in the page cache the i9 had
~350 MB in free 2 MiB blocks, and faulting a large output's folios stalled
in direct compaction and reclaim: ClickHouse debug (6.0 GB) +49%, PyTorch
debug (3.8 GB) +24%, Blender and Clang debug +4%, while TensorFlow release
(0.78 GB) gained 10% and Godot debug (1.09 GB) stayed level. Bald with
preparation beats Wild on ClickHouse debug there (1.62 against 1.85 s), so
Wild's way is the fragile one for big outputs on a lived-in machine. Fresh
estimates up to 1.5 GiB on large-folio ext4 are now not prepared
(`bald_large_folio_output::UNPREPARED_MAX_BYTES`); 17-workload sweep, 4
rounds: TensorFlow release -9%, ClickHouse release -4%, Clang and Firefox
release ~-5%, nothing beyond +-1.6% noise otherwise (Godot debug's median
+4% had a +1% minimum). Busy CPUs: ClickHouse release -11%, TensorFlow
release -8%; dirty backlog -4% and -7%.

Why more workers do not help (same day): the link is DRAM-bandwidth bound.
`perf stat` on ClickHouse release counted ~500M last-level misses for Bald
(about 32 GB, ~56 GB/s over the link) and ~450M for Wild (29 GB, ~58 GB/s).
From 16 to 32 workers Bald's instructions stay at ~50G while its cycles
double: P-core IPC 1.36 -> 0.70, E-core 0.73 -> 0.46, every function about
1.6-2x slower per unit (`clear_page_erms` 2.4x, the build-id digest 2x).
Wild runs 61G instructions at IPC 0.94 / 0.62. Wild's lead at full width is
its ~10% lower traffic, not its thread count. Bald's misses are spread over
many passes that each walk input data (GC precompute ~2%, relocation scan,
member and section scans, layout prepass, `.eh_frame`, local symbols, all
1-3%); there is no single pass to remove. Gains need fused passes.

Not reached by the 1.5 GiB limit: libmergedlo debug (0.80 GB output, -19%
unprepared) because its pre-layout estimate is the 2 GiB cap, as for the
2.5-6 GB debug outputs.

## GC cost on release links, and why GC from roots does not pay (i9, 2026-12-10)

Chrome release without ICF (Wild 0.10.0 has none), fork mode: Bald ~742 ms,
Wild ~598. Without `--gc-sections` the gap is still ~100 ms (707 vs 607),
so GC accounts for ~45 ms of it. By phase, GC on against off: extract +9 ms
(the per-file edge precompute is pipelined with archive member parsing, so
its ~400 CPU-ms mostly hides), a 14 ms gc phase, resolve -16 ms, layout
+38 ms: merge dedup needs liveness, so with GC it runs in layout (~630
CPU-ms of merge grouping) instead of overlapped in resolve.

Marking from the roots without the edge table (as Wild does) was assessed
and dropped: it would move the ~80% of the relocation walk that live
sections need from the overlapped precompute onto the critical path after
resolution (~20 ms at the drain's ~16 cores) to save ~9 ms, and the
`referenced` bitmap the full walk yields also feeds start/stop roots, dead
globals, GNU frame roots, merge dedup and the relink cache. Edges are
already deduplicated per section, and a relocation costs ~10 ns.

The rest of the gap: archive extraction plus resolution ~225 ms against
Wild's symbol load ~135 ms; the write (231-245 against ~157 ms that day)
partly compaction and reclaim for large output folios, with Bald holding
5.3 GB RSS against Wild's 4.1 GB (989k faults against 389k).

## Unprepared fresh outputs still reserve early (i9, 2026-12-10)

A fresh output left unprepared (the large-folio limit above, or the hybrid
host's sub-GiB route in `bald_elf_memory::start_layout_prepopulate`) had its
whole `fallocate` in `map_output`, serially between layout and the write:
15-32 ms for Chrome release's 703 MB with the disk 82% full (ext4 mballoc
scanning free-space groups). Wild overlaps its file creation too. Such an
output now has its estimate allocated on a thread during input processing
(`bald_output_prepopulate::reserve_fresh`, held by the link's
`bald_output_reservation::Reservation` until `open_staged` takes it); the
open's own `fallocate` then only extends past the estimate (512 MiB for
Chrome: 3-4 ms). 6-8 alternating rounds: Chrome release -14 ms min (with
ICF -5 min, -21 median), ClickHouse release -14 min / -36 median, Godot
debug -29, Blender and PyTorch release -3..-6; TensorFlow, Firefox,
libmergedlo level.

The command-line estimate misses both ways. Chrome's 512 MiB left 158 MiB
for the open to allocate, 8-56 ms with the disk 93% full; Blender's and
libmergedlo's 805 MiB were over twice their images, so
`bald_output_oversized` replaced the file and the open allocated the whole
image (14-20 ms). On ext4 here, allocation costs ~0.06 ms/MiB, while
cutting never-written extents costs 0.5-3 ms for 170-557 MiB, off the
critical path on the existing shrink thread. So a bare reservation (no
prepared pages) is now always kept and cut to size, and once resolution
knows the live bytes the reservation grows (`Reservation::grow`) to 4/3 of
`unmerged_image_lower_bound` (images ran 1.04-1.44x that bound). 8-10
alternating rounds: Blender release -10 ms min / -13 median, libmergedlo
-8 / -10, Chrome release -6 / -12 (ICF -4 / -12), Chrome arm64 -16 / -4,
Godot release level. The open's `fallocate` over the reserved range still
takes ~2 ms, waiting on the shrink's inode lock.

The shrink runs beside the writes only where that is safe. OpenZFS (2.4.5,
openzfs/zfs#20038) can lose bytes stored through a mapping while `ftruncate`
runs: under memory pressure, outputs came out with zeroed bytes (issue 88).
On ZFS, and on an overlay, which may have ZFS under it, the file is cut to
size before it is mapped and written
(`bald_output_policy::resize_loses_mapped_writes`).

## Low-width stretches of a Chrome release link (i9, 2026-12-10)

A frame-pointer profile counted ~150 ms below 12 busy CPUs. The split of
lazy members' symbols for the LLD-order drain ran on the drain pool's 8
workers while the link pool idled waiting for extractions (7 ms); on the
link pool it overlaps the last parses (8bb44e16ba, -9..-12 ms). The drain
then runs alone 5-6 ms before its first extractions reach the parsers,
spread over repeat checks, the initial read sort and first members.

Resolution's numbering and precedence walks run one task per name shard,
16 of them on 24 workers, so 8 workers idle and the slowest shard (16-22
ms) sets the end. 64 shards (with the `unkeyed` file mask widened past
u16, which otherwise wraps silently in release builds) was 9-17 ms slower
on Chrome release: per-file shard offsets and per-shard passes elsewhere
cost more than the balance saves. The shard count also orders `.symtab`'s
globals, so changing it changes the output bytes (not `.dynsym`).

## Remaining low-width stretches (i9, 2026-12-11)

After the fixes above, ~108 ms of a Chrome release link ran below 12
busy CPUs (from ~150). What the rest is:

- The LLD-order drain alone for 5-6 ms before parsing resumes: every
  queued member was scheduled for parsing before the drain, so the
  parsers are simply ahead; only a faster drain shortens it. Overlapping
  its setup with the walk split (4c6b02843c) cut the drain ~4 ms. Its loop
  (~35 ms, 23.8k members) ignores removed misses (no change from skipping
  the member view or the parse-scheduling file read, nor from prefetching
  states and metadata 8 ahead, all pinned to P-cores). Re-measured ceiling
  on 2026-12-11: replacing the drain with Wild's parallel closure (11.7 ms
  instead of ~43) left Chrome release level end to end (min 676 vs 666,
  median 682 both, 12 rounds): member parsing sets extraction's pace, so
  no drain algorithm, however fast, speeds this link.
- Resolution's last name shards, 5 ms at ~2 CPUs (see the 64-shard
  note). Splitting each shard into three walks over disjoint ranges of
  its globals (errors and displaced history merged back by occurrence
  position; output byte-identical on all 21 suite workloads) was 15 ms
  slower: a walk that skips an occurrence still reads it, and for a keyed
  name decodes its key through `word_bases`/`word_bits`, about 80% of the
  cost of resolving it (2.6x the CPU at three walks, lookahead prefetch
  off or on). Only a pass that buckets each shard's occurrences per walk
  avoids that, costing tens of MB of fresh memory for a ~6 ms ceiling.
- lld-order `.rela.dyn` (Chrome links in lld mode) sorts (category,
  symbol, offset): partitioning by category, then a stable sort per run,
  was slower (its relative run is not presorted, and the merge sort moves
  24-byte records rather than keys); the GNU-mode partition stays.
- Response-file expansion, 3.5 ms on one thread for a 1.9 MB file: the
  read's fresh pages (~1.5 ms), tokenizing (~1 ms) and the `@` scan; mapping
  the file would change the owned-buffer design for about a millisecond.
- `par_collect_ok`'s serial unwrap (1.5 ms after the relocation scan),
  GNU property counts and `.eh_frame` alignment are now parallel
  (8ef83dd525); level end to end.

## Bald's phases against Wild's on Chrome release (i9, 2026-12-11)

Wild's `--time` on the same link (no ICF), against Bald's `--stats`:
opening inputs 148 ms against expand 136-160; Wild's symbol load (52),
resolution (30 + 14 for alternative definitions) and section resolution
(37), 133 ms in all, against Bald's parse + extract + resolve, ~227 (9 +
121 + 97); layout with GC and string merging 140 against gc + layout
165; writing ~146 of real work (plus 66 waiting for output creation)
against 144. The gap is in symbol handling, and resolve (which also
holds COMDAT dedup, GC marking, unwind and layout's prepass) is the
largest single piece, at ~15 CPUs.

Extract itself is throughput-bound: 1.9 CPU-s with no dominant site.
21% of it is page faults (CREL rows, the lazy table's metadata and
provider arrays, the worklist, parse and GC precompute output), 40%
of them already huge pages. Advising huge pages from an arena's first
2 MiB block for wide pools left extract's faults at 136k (from 146k)
and the link level. A serial 14 ms walk grouping every file's FDEs in GC
precompute's assembly and a 5 ms imbalanced seed-definition pass were
made parallel (f7a059299e); the latter also fixed a racy load-then-store
raise of definition states.

## Learning from auld and yauld

The [eight-core tmpfs comparison](BENCHMARKS.md#auld-and-yauld)
on 2026-12-31 used newer revisions and a different host from the EPYC
study below. This time both versions of auld accepted the Arm64 capture
with a matching LLVM 24 plugin beside the executable.

- [auld propagates hashes along ICF dependencies](https://github.com/MaskRay/auld/blob/49b6d418eb7c0ab54016420e386beb2bc8b428e0/src/ICF.cpp#L414-L437).
  Bald’s refinement keeps the earliest candidate as representative after
  every split. A dependency on such a representative cannot change again.
  Keep edges to nonrepresentatives and to representatives that just changed
  in the first round. Fall back to the existing scan within a chunk if the
  list would exceed four edges per member. Exact equality still decides
  which sections fold.
- [yauld records the address-significance section while digesting headers](https://github.com/MaskRay/yauld/blob/9b07ac29c206ce5fcbe21899078419e9badf5fa6/src/Digest.cpp#L408).
  Bald’s candidate scan now saves the first such header in each file.
  Mark every referenced definition before filtering candidates, even when
  the referring file has no candidates. Number the survivors in file order.
- [auld](https://github.com/MaskRay/auld/blob/49b6d418eb7c0ab54016420e386beb2bc8b428e0/src/InputFiles.cpp#L504)
  and [yauld](https://github.com/MaskRay/yauld/blob/9b07ac29c206ce5fcbe21899078419e9badf5fa6/src/Names.cpp#L130-L137)
  prefetch for upcoming symbol names. Prefetching names in Bald sped up
  an isolated scan but failed to save time on whole links. Prefetching
  successive levels of the dynamic symbol writer’s lookup did pay.
  Fetch definitions and values twelve rows ahead, the defining symbol
  eight ahead and its section placement four ahead.
- Profiling the Chromium Arm64 link showed 1.47 million distinct branch
  redirections among 9.09 million branches. On Linux x86-64 hosts try
  the ranked bitmap for at least 1,048,576 pairs, even on a large cache.
  Each 32-byte rank row covers 192 instruction addresses. Requiring at
  least four pairs per row on average leaves eight bytes per pair for the
  targets. Sparse and unaligned sites still use the map.
- The Chromium PIEs use `--export-dynamic`, `--gc-sections` and a version
  script. On x86-64, input parsing classified 2,593,183 definitions by
  name. Later passes used just 2,629 of those answers. On Arm64 the
  counts were 2,542,470 and 2,640. GC already matches the resolved globals
  that can be exported and remembers the result for layout. Skip the
  per-object pass in this case, as for shared libraries. In a separate
  instrumented build the total calls to `VersionScript::classify_with`
  fell from 2,594,746 to 1,563 and from 2,544,050 to 1,580, respectively.
  The number of misses in the resolved-global cache stayed the same.
- Among 7,239,777 headers in the x86-64 Chromium release capture’s loose
  objects, 1,633,349 describe grouped executable code, 1,708,809 describe
  groups and 2,306,303 describe CREL tables. Group membership changes
  selection, but an ordinary `.text.*` section can still take the plain
  placement hint. For unloaded group and relocation tables with ordinary
  flags, stop classifying after recording any relocations targeting them.
  At layout, unnamed metadata contributes neither a placement nor a
  contract. Skip it before checking hints and prefetching names.
  On samples of 546,394 x86-64 and 498,761 Arm64 headers the old and new
  classification loops produced identical hints and section facts.
  Checking for empty relocation tables earlier in the GC walk increased
  sampled cycles on both targets, so that walk is unchanged.
- [auld distinguishes new mappings from reused ones](https://github.com/MaskRay/auld/blob/49b6d418eb7c0ab54016420e386beb2bc8b428e0/src/Writer.cpp#L2587-L2601).
  In Bald, let the writers fault fresh tmpfs pages themselves on Linux
  x86-64 when all 2–16 available CPUs are occupied by the pool, except
  on hybrid CPUs. For outputs of at least 128 MiB this avoids competing
  with a helper over the same pages. Skip size estimates when a worker
  has finished or the filesystem precludes early preparation.
- Reuse the distinct-count estimates collected during the string scan
  to size the largest set of merge shards when using compact offsets.
  This saves space probing repeated debug strings. Fill compact lookup
  slots directly for sections with at most 65,536 fragments. All the
  indices then fit in 16 bits and the per-block bases stay zero.
  The end marker has no index. Longer sections keep the existing
  incremental radix builder.

### What changed the amount of work

On Chromium x86-64 I sampled retired user instructions every 550,021
instructions at eight threads with `--no-fork`. I used the first
sample in an ICF function as a marker. The linkers overlap their
passes differently, so this is only an approximate comparison.
Bald reached that point after about 19.3 billion instructions. The
corresponding figures were 8.5 billion for auld (`49b6d41`) and
9.2 billion for yauld (`9b07ac2`).

Before the export and section changes, the same marker appeared
at 21.4 billion on Bald. Samples in version matching, section
classification and the layout prepass together accounted for
about 1.7 billion of the difference. Decoding compact relocations
still took about 2.7 billion user instructions. Special cases for
common CREL headers and symbol deltas gave inconsistent results
on the two Chromium architectures.

### Decode short CREL deltas directly

In a sample of 313,626 x86-64 Chromium CREL tables and 309,667
AArch64 tables, one or two bytes sufficed for 99.8% and 98.4% of
the LEB128 fields after the row control byte, respectively.
[yauld extends the last digit before shifting it into place](https://github.com/MaskRay/yauld/blob/9b07ac29c206ce5fcbe21899078419e9badf5fa6/src/Crel.cpp#L14-L30).
Bald can use this property to read those short values directly.
A miss leaves the cursor at the first byte so the general loop
still checks the tenth digit and reports the same errors.
`CrelLeb.leb_general` proves that the result and final cursor agree
with that loop for any input, including redundant sign bytes.

With eight workers in a release build, retired user instructions
for a whole Chromium link fell from 30.84 to 30.19 billion on
x86-64 and from 40.73 to 39.85 billion on AArch64. Both output
digests matched. These figures measure the amount of work.

### Recognize common input rows in one check

[yauld checks plain section indices before calling its general index resolver](https://github.com/MaskRay/yauld/blob/9b07ac29c206ce5fcbe21899078419e9badf5fa6/src/Digest.cpp#L877-L969).
Bald checks the symbol's binding, position in the table, type, value,
section and string offset together. A row that passes cannot set any
symbol feature bits. Its name can still affect merging. Reserved
indices, unrecognized bindings and types, large values and bad bounds
go through the full checks in the selected input mode.

The section walk also recognizes common names and flags that cannot
affect the feature summary or trigger an LTO or decompression check.
It still measures names, dispatches on section type and checks file
bounds. A single pass that also classified sections saved fewer
instructions, and required carrying unfinished classification across
the rest of parsing.

Against `9d58e1db42`, the eight-thread `--no-fork --stats` release
checks retired 32.21 → 31.05 billion user instructions on x86-64
Chromium, 42.15 → 41.03 on Arm64 Chromium, 2.94 → 2.84 on Clang
release and 22.32 → 21.82 on Godot debug. The four output digests
matched. Other jobs were running during these instruction counts.

### Skip empty GC work in .eh_frame

[yauld follows the relocations in each frame directly](https://github.com/MaskRay/yauld/blob/9b07ac29c206ce5fcbe21899078419e9badf5fa6/src/MarkLive.cpp#L243-L279).
Bald builds the GC graph while other workers resolve symbols. Reading
the original relocation tables during marking instead moved more work
onto the critical path on both Chromium links. Keeping the graph and
omitting FDEs that name only a local function helped. They have no
dependency to activate and no global to resolve. A global PC alone still
needs a record because GNU mode can root an undefined function through
it. A local PC with an LSDA or a CIE personality also keeps its record.
This changes only the GC graph. ICF and output still read the frames.

Against `a62852889a`, two short pairs per architecture on the same host
with eight threads and `--no-fork --stats` took 35.52 → 34.77 billion
user instructions on x86-64 Chromium and 53.96 → 53.22 billion on Arm64.
The outputs matched with the build ID disabled.

### Reuse unwind data during identical code folding

[yauld checks for exception tables through the CIE](https://github.com/MaskRay/yauld/blob/9b07ac29c206ce5fcbe21899078419e9badf5fa6/src/ICF.cpp#L136-L162).
Bald also checks that the code unwinds the same way, including in LLD
mode (gold PR 23482). On the Chromium captures every FDE of a surviving
candidate had a single PC relocation and no CIE relocations. There were
699,097 of these on x86-64 and 685,804 on Arm64.

The index now reads the CIE augmentation once. Where the relocation
overwrites the whole PC field, it saves the PC offset within the function,
the relocation kind and slices of the FDE instructions and CIE. Both
hashing and exact comparison can use those values directly. Other records
still go through the relocation-aware comparison. On the same short
release checks this and the candidate scan changes took Chromium from
34.78 to 34.00 billion user instructions on x86-64 and 53.22 to 52.45
billion on Arm64. Outputs matched.

I also tried filtering by size, relocation count and a sample of relocation
offsets and types ahead of the byte fingerprint. Even in the candidate
scan, the extra table and reads failed to save time consistently on this
host. Keep the byte fingerprint as the first filter.

### Walk a simple .eh_frame and its relocations together

[yauld splits the records with one relocation cursor](https://github.com/MaskRay/yauld/blob/9b07ac29c206ce5fcbe21899078419e9badf5fa6/src/EhFrame.cpp#L186-L222).
In the x86-64 Chromium release capture, 2,336,359 of the 2,337,768 FDEs
seen by ICF belonged to sections with one CIE and one local PC per FDE.
Bald can pair records and relocations in order in those sections.

- GC checks the PC position, its symbol and the end of each record while
  collecting the bounds for the cache. If both streams end together, it
  has already established that the rows are sorted and no edges or
  conditional words are needed. A terminator goes to the full scan too,
  since a relocation there can pin a section.
- ICF also checks that every FDE refers back to the first record and
  resolves the target even for discarded functions. For increasing
  retained section numbers it writes the final index directly. A second
  FDE for the same section or a change of order restarts the full walk.
  Both paths compare the PC's position in the function and the CFI.
- The common little-endian DWARF32 header takes one eight-byte read.
  The general reader handles other formats and diagnoses corrupt input.


### Hash AArch64 instruction bits once

[yauld hashes the original section contents](https://github.com/MaskRay/yauld/blob/9b07ac29c206ce5fcbe21899078419e9badf5fa6/src/ICF.cpp#L316-L326).
Bald can also fold functions whose input bytes differ in bits the
relocations overwrite. The first filter used to clear whole instruction
words, then read the surviving bits again when hashing targets.

For AArch64 sections up to 64 KiB, use the relocation decoder's mask in
the first filter. An instruction with an already clear immediate can
stay in the input mapping. When a copy is needed, apply each mask to
the current copy so overlapping writes can only clear bits. Exact
comparison still checks the surviving bits of every original site.
Sections beyond the copy limit keep the streaming path.

In short eight-thread release checks on the same host, the Arm64
Chromium link retired 45.32 → 44.53 billion user instructions with the
same output. The three pairs took 245 → 217, 226 → 217 and 264 → 214 ms
in ICF. Whole-link times varied while other checks ran.

### Hash code directly when the relocation fields are clear

In the whole-section filter on x86-64 and AArch64, dispatch on the
record format once. Hash the offsets and kinds as before and check
the destination bits of all four-byte sites with one accumulated OR.
If every site is already clear, hash the input bytes directly.
Otherwise restart with the masking pass, including for overlapping,
wide, unknown or incomplete fields. Keep the same hash on either path.

In short eight-thread release checks after the parser change, Chromium
retired 31.13 → 30.82 billion user instructions on x86-64 and
41.05 → 40.74 billion on Arm64. Both outputs matched. The machine was
also checking proofs, so these runs only measure work.

### Keep folding targets in one word

Surviving Chromium candidates had 5.81 million relocation targets on
x86-64 and 7.13 million on Arm64. Storing eight bytes per target instead
of sixteen saves about 46 MB and 57 MB in those arrays. These figures
exclude spare capacity and the fallback pool. The pool keeps every field
of targets outside the packed ranges. A separate tag for large candidate
offsets keeps their dependencies visible to class refinement.

Two adjacent Arm64 relocations with the same symbol and addend have
the same target, even when their sites and kinds differ. Resolve and
encode it once, recording both uses in order. Exact comparison still
checks both sites. On x86-64 keep the slot and size decisions out of
the loop for PC32, PLT32 and absolute 64-bit addresses. Indirect
functions still get the full check.

Against `d1b1f3b940`, the eight-thread Chromium checks with
`--no-fork --stats` retired 32.73 → 32.59 billion user instructions
on x86-64 and 44.38 → 43.85 billion on Arm64. The output digests
matched. After splitting the scan into a separate crate, keeping the
resolver closure inline saved about 140 million instructions on x86-64.

### AArch64 branches and address pairs

[yauld's AArch64 writer](https://github.com/MaskRay/yauld/blob/9b07ac29c206ce5fcbe21899078419e9badf5fa6/src/Arch/AArch64.cpp#L704-L740)
handles ordinary calls and address fields directly. In the release
Chromium capture on this host the thunk planner sees 9,086,080 branches.
In a shuffled sample of 6,000 objects, 933,674 of 933,676
ADD low relocations immediately followed an ADRP to the same symbol at
the preceding instruction.

- For an ordinary image-relative target, skip loader and IFUNC processing
  in the relocation scan. Keep the checks for absolute symbols, IFUNCs,
  imports, interposition and GNU hidden calls.
- During thunk planning, mark potential PLT targets with one bit per
  global. An ordinary nonzero global can use its assigned value directly.
  Zero still needs the checks for weak and unresolved references.
- The writer routes resolved B/BL through the existing veneer index and
  range check. When adjacent ADRP and ADD relocations have the same symbol
  and addend they can share the lookup, including for merged strings.
  Relaxation to NOP/ADR still requires the register, instruction, zero
  addend and distance checks.

On two short release pairs at eight threads with `--no-fork --stats`,
Arm64 Chromium took 45.84 billion user instructions against 52.46 billion
on `99bae5f475`. Outputs matched. Concurrent verification jobs made these
runs unsuitable for estimating elapsed time.

### Plan only the information an Arm64 branch needs

[yauld checks reach before saving each branch](https://github.com/MaskRay/yauld/blob/9b07ac29c206ce5fcbe21899078419e9badf5fa6/src/Thunks.cpp#L668-L700).
On Arm64 Chromium, Bald needs the order of 9,086,080 branches but the
origins of only 2,697,221. Count nearby B and BL instructions before
building the origin. Keep the existing margin. Trying yauld's 1 MiB
instead moved the first two islands and changed the final layout.

For a forward group with all earlier islands behind it and no landing
pads, one shift applies to every site. A target before the site moves
by at most that shift. Only backward branches close to their limit then
need the exact shift of the target. During routing a target strictly
inside the site's mapped output needs no search through other outputs.
Shared boundaries still use the full lookup.

Against `e889f52437` the eight-thread release check on Arm64 Chromium
retired 43.86 → 42.59 billion user instructions with identical output.


### Skip settled x86-64 PC-relative relocations during the scan

PC32 and PLT32 uses of a non-absolute symbol bound to the image
need neither an import nor a GOT slot. Check the same image-relative
flags as on AArch64 before looking up the class in position-independent
links and links with IFUNCs. The fixed-address path without IFUNCs
already has a cheap class lookup. GNU hidden calls, preemptible or
imported symbols, undefined weak references and IFUNCs keep the full
checks. The writer still checks and applies every field.

On the same short release checks the x86-64 Chromium link went from
33.16 to 32.93 billion user instructions and Clang from 2.98 to 2.95
billion. Arm64 was unchanged within 0.01 billion. All outputs matched.


### Reuse the COMDAT discard positions

After choosing owners in load order, Bald has one list of losing
groups per shard, sorted by file. Searching all 16 lists for each of
over 40,000 files in Chromium spent about 1.3% of the x86-64 link's
sampled user cycles on discard processing. Search at the start of
each batch and walk each list forward as long as files are consecutive.
The worker starts over on a gap or error. This leaves ownership,
validation of losing groups and the file order of results unchanged.

With the same eight-thread release checks, user instructions went
from 32.87 to 32.76 billion for x86-64 Chromium and 44.54 to 44.39
billion for Arm64. Both outputs matched, as did Clang release and
Godot debug. No elapsed time estimate from these concurrent runs.


### Look up debug string starts before checking for repeats

All 8,222,923 sampled x86-64 references into `.debug_str` in the Clang,
Godot, Blender, ClickHouse and PyTorch debug captures hit string starts.
The 32-entry memo caught 14% on Godot and 18% on Clang. Use the bucket
containing the byte before the addend plus the symbol value. The next
four starts cover over 99% of both samples. Compare the chosen offset
exactly. A miss can still use the memo and the full fragment search.
An ordinary debug address between string references can be applied
without leaving the string loop.

[yauld also steps past short runs without branching](https://github.com/MaskRay/yauld/blob/9b07ac29c206ce5fcbe21899078419e9badf5fa6/src/MergeSections.h#L12-L20).
The index builder here fills eight buckets at a time, letting later
starts overwrite the excess. Gaps longer than that get a separate fill.

Against `2fc81d8bbe`, the eight-thread release build retired
87.36 → 83.69 billion user instructions on Clang debug and
22.88 → 22.34 on Godot debug. Both outputs matched. The short runs
with proof checks on other cores did not establish a wall time gain.

A follow-up selects a pair of starts first and then one member of the
pair. This takes two comparisons to choose among four entries. For
tables with at most 65,536 strings the compact builder uses zero bases,
so the probe reads just the fine index. The fallback still consults the
full radix and handles interior references and end labels.

On this Ryzen 9 7950X3D, a single worker replayed 26,965,980 Godot debug
references in six alternating pairs. All answers matched, including
probe misses. Median thread CPU time per lookup fell from 5.73 ns to
5.06 ns. Against `c4f949ab66`, eight-thread release links with the cache
disabled retired 21.68 → 21.40 billion user instructions and produced
the same output. Whole-link times varied too much to resolve this change.

### Earlier experiments on this host

I measured the first ICF, dynamic symbol and branch changes separately
against `920e0cd47f` on this host. With `--stats --threads=8 --no-fork`
and 24 balanced pairs per link, median paired savings were
21 ms (x86-64) and 23 ms (Arm64) in Chromium ICF, 38 ms writing the Arm64
output and 6.5 ms writing Godot debug. The Clang write was level.
No full-link gain from scanning debug strings for NULs in 64-byte groups,
sampling the first few bytes for an extra ICF filter or shortening common
x86-64 relocation paths.

A later ICF change writes fingerprints and then surviving candidate IDs
directly into their final ranges. This avoids building two temporary lists
of file and section pairs. Hash at most 1,024 sections in a batch so that
workers can share even a single large file. Within one link per Chromium
capture, the two steps together saved about 2 ms on each architecture.
The comparison checked every fingerprint, candidate ID and position.

[yauld filters short functions too](https://github.com/MaskRay/yauld/blob/9b07ac29c206ce5fcbe21899078419e9badf5fa6/src/ICF.cpp#L267-L332).
In Chromium, fingerprinting sections of 16–63 bytes before building
candidates eliminated another 56,000 on x86-64 and 42,000 on Arm64.
Below 16 bytes at least 95% still passed the filter. Keep those on the
original path. With the new cutoff, all 439,685 x86-64 and 434,685 Arm64
folds and their representatives matched the old cutoff. In a short
comparison within each link, median folding time fell from 215 to 206 ms
and from 230 to 227 ms respectively. Both cutoffs use the same exact
comparison after filtering.

In that early study the 16-thread Godot run included long pauses.
Of 80 Bald links across the two builds, 49 coincided with compaction
stalls. Those links took a median 609 ms against 564 ms for the other
31. Neither rival coincided with a stall on this row. The Linux counters
are system-wide. No such stalls were recorded during the 144 measured
links in the final comparison.
[yauld's arena](https://github.com/MaskRay/yauld/blob/9b07ac29c206ce5fcbe21899078419e9badf5fa6/src/Support/Arena.cpp#L25-L74)
asks for huge pages with 256 free 2 MiB blocks across zones on its node.
In that study’s eight-thread comparison there were only 103–138 free.
Check free blocks and compaction when comparing results across runs.

## Against Auld (EPYC 9454P, 2026-12-14)

Auld (MaskRay's C++ rewrite of LLD's ELF port, output byte-identical to
LLD) at default threads, ext4 output, `fresh.fork`, 12 rounds, on the 19
Mold-corpus rows it links (it rejects the Chrome arm64 rows: `-mllvm`):
geomean Auld/Bald 2.01, Mold/Bald 1.64, Auld/Mold 1.23. Auld beat Mold
only on small release links (Blender, Clang, Firefox, Godot, PyTorch) and
was slowest of all on libmergedlo (4.4x Bald) and ClickHouse release.

Its published wins come from 8 threads with the output on tmpfs and its
`tools/bench.py` pinning the run to one CPU per physical core (8 CPUs).
There, Clang release: Auld 111-117 ms, Bald 125-128, Mold 150-157; Godot
release Auld 0.90-0.94x Bald. With the same 8 CPUs on ext4, or tmpfs with
more CPUs allowed, Bald wins (ext4: Auld 1.10-1.12x). With every CPU busy,
wall time follows CPU time, and Auld uses less: Godot release at
`--threads=8` 1.90 G user instructions against Bald's 3.20 G, 1.37 G user
cycles against 1.59 G (Clang release 801 against 868 ms of CPU). The
difference is input parsing and resolution: about 7.5k samples of Auld's
66k (`internSymbols`, `initializeSections/Symbols`, `postParse`) against
about 27k of Bald's 79k (input parse/scan/types, resolve shards, one-pass
extraction, classify prepass, COMDAT). Relocation scan and apply cost the
same. Auld does not scale: at 96 threads its load phase burns 19 s of CPU
on Chrome release, and 21% of its 8-thread Chrome samples are mmap-lock
spinning.

Measured and not kept:

| Candidate | Observation |
|---|---|
| No output population helpers when the workers fill the allowed CPUs (8 pinned) | Neutral pinned (0.98-1.02); unpinned 1.19-1.22x slower |
| Populate the output in parallel before writing, as Auld does | Pinned 1.01-1.03, unpinned 1.08-1.11 |

Landed (70300da7e1, a95376e02a): `.rela.dyn` records are stably partitioned
by category and each run is merge-sorted (Godot's 303k relative records
arrive as ~1,200 ascending runs), merge membership is read from a per-object
section bit set instead of each symbol's section header, the second ifunc
walk runs only when the symbol walk saw one, and misaligned `.group` tables
are copied in one arena allocation per object. Outputs byte-identical. Godot
user instructions -2.4%, cycles flat; together -0.7% (Godot) and -1.0%
(Clang) CPU in the throughput test below.

### Throughput: 8 concurrent links on the same 8 pinned CPUs

`/root/auld-eval/tp.py` (scratch) starts 8 links at once, each in its
default forking mode, and reads busy time of the pinned CPUs from
`/proc/stat` until they go idle (rusage misses forked workers and Auld's
`clone(CLONE_VM)` teardown helper; `perf stat` misses the latter too).
Medians of 6 batches:

| Link | Bald wall | Auld wall | Bald user / sys CPU-s | Auld user / sys |
|---|---:|---:|---:|---:|
| Godot release | 681 ms | 565 ms | 3.42 / 1.90 | 2.82 / 1.73 |
| Clang release | 753 ms | 665 ms | 3.61 / 2.28 | 3.19 / 2.08 |

So Auld does 14% less CPU work; three quarters of the gap is user time.
Kernel time is mostly page faults on both. Bald issues 993 MiB of
`MADV_DONTNEED` per Godot link (arena, heap and input discard at quick
exit) against Auld's 150 MiB (output only), but a build without the exit
discard used the same CPU: the kernel's exit teardown does the same work.

Per phase (Godot, 8 pinned CPUs, wall × CPUs from `--stats` against Auld's
`LLD_TIME=1`): Bald expand + extract + resolve 52 ms wall / ~355 ms CPU,
Auld `load` 23 ms / 156 ms; Bald layout + write 54 ms / ~360 ms, Auld's
remaining phases 72 ms / ~520 ms. Bald's back end leads; its front end is
2.3x Auld's.

### Auld's front end and a prototype of it

Auld loads every file, archive members included, on workers: it reads the
headers, and hashes each global name once (batches of 16, bucket prefetched)
into one lock-free table, leaving the file a `Symbol*` per global. The main
thread then resolves files in command-line order over those pointers (no
hashing, no lookups), extracting archive members as LLD does, while workers
set up sections of the files resolution keeps. Bald instead touches each
global in six passes: summary scan (hash), one-pass member selection (map
probe), full parse (symbol read again), phase-1 occurrences, shard
numbering (map insert), and the shard walk.

A standalone prototype (`/root/auld-eval/proto`, scratch) of that model on
the real inputs, 8 pinned CPUs: Godot (2,883 files, 618k globals, 211k
names) map + split 8 ms, parallel intern 8-9 ms, serial resolution with
lazy extraction 14 ms (not yet overlapped with loading): ~31 ms wall and
~0.1 CPU-s against Bald's 52 ms and ~0.35 CPU-s; Clang release ~36 ms.
The table must be sized from the symbol counts (sizing it from file bytes
made it 16M slots and tripled the time in page faults). Unlike the Wild-
shaped attempts above (keyed resolution, mapped resolution stage 2), the
interning happens inside the per-file load pass that Bald already makes,
and resolution reads per-file ID arrays in file order instead of probing a
shared map at random.

### Toward it: what was tried (2026-12-14)

Stage A (scratch patch `/root/auld-eval/stageA-interned.patch`): one
lock-free name table per shard, interned from the summary hashes in a pass
of its own, replacing phase 1 and shard numbering. Outputs byte-identical
on the corpus, but Godot resolve went from 19-20 ms to 33-40 ms: the
interning pass missed the cache on every probe (12.6 MB of slots spread
over the L3 domains) with nothing to overlap the misses with, and the walk,
now scanning every file's slots per shard, cost more than phase 1 had.
Bald's per-shard maps stay L2-sized; a shared table only pays if probing
it happens inside the pass that already reads the name strings (Auld's
`internSymbols` costs about what Bald's summary hashing alone does).

Single-threaded, the resolution core is not far from the prototype: Godot
walk 15 ms, phase 1 5 ms, COMDAT 4 ms for 618k occurrences (the
`resolve` phase's 95 ms also holds pre-layout classification and
`bin_core`, joined with it). The walk's time is misses on the ELF symbol
read: 16 shards each touch a sparse slice of every file's symbol table.

Landed the same day (byte-identical outputs): absolute words are no longer
reread for files that name no TLS target (4709955c1a; Godot user cycles
-1%); relative `.rela.dyn` runs sort by a stable scatter over offset
ranges (44360f02bc). The same commit sorted mid-size `.eh_frame_hdr`
tables with the one-thread position-range pass on any thread count: less
CPU (Godot user cycles -1.5%), but the sort sits on the write path and
Blender release lost 3-4% wall, so 8652b59ad0 keeps rayon's sort there
when several threads run. Full corpus, 10 paired rounds, against main
without the four commits: geomean wall 1.000, user instructions 0.993;
the single-link outliers (PyTorch, TensorFlow release) were within the
+-2% an A/A pair of identical binaries shows.

Pricing Auld's interning where Bald already reads the names: interning
every archive member's global into one shared 2^20-slot table inside the
summary scan (prefetched eight ahead, results unused) cost +1.6-2.0% of
Godot release user cycles and +2.2-2.7% of Clang's (all members, loaded or
not, as Auld does). What IDs could replace, phase 1 with shard numbering
and the one-pass map, is about 6.5% of user samples, so a front end built
on them nets 3-4% at best, before any renumbering pass that keeps the
global order deterministic.

Open, not done: the allocated-relocation range proof at parse streams all
of Godot's ~110 MB of RELA once more (about 1.5% of user CPU) before the
scan streams it again. GC links already defer it to the GC precompute,
which walks every table right after parse; without GC, layout
classification, merge prescans and ICF read tables before the scan, and
the appliers index unchecked, so moving the proof into the scan needs
those readers audited first.

## Startup input pricing is not a lever (i9, 2026-12-10)

Pricing Chrome's 19k command-line inputs (`prime_input_sizes`) takes ~4 ms
of wall time on ~32 threads, ~1.5 ms above a C loop doing the same work
(serial spawns at ~40 us each, then ~0.6 ms before each thread runs; the
stats themselves run at the C rate). Fewer threads did not help (1024
inputs per worker level, 2048 slower), nor did delaying heap huge-page
advice past it. Wild spends its first 20+ ms on one CPU; Bald is wide from
~14 ms. Moving `@` scanning after the length filter in
`bald_layout_version_checks::expected_definitions` cut that pass from 1.7%
to 0.25% of user cycles.

For a relink it is a lever: the pricing runs before the relink cache can
answer, serially below 512 inputs, and it was 1.2 ms of a 9 ms
Firedancer test relink (380 inputs) and 2.4 ms of an 11 ms
firedancer-dev one (680). Spreading it over threads of 64 inputs did
not pay on the EPYC: each new thread's first allocation faulted a huge
page in (clear_page_erms), and the stats contended. Since 2026-12-11 the
total is kept beside the relink cache (`bald-priced-inputs`), for the
same inputs and cache file, and a relink prices nothing.

## ELF re-placing relinks (EPYC 9454P, 2026-12-11)

Measured on Firedancer edits (`fdrep.py`-style loops alternating two
compiled versions of one object). What did not pay: starting the state
staging on Rayon instead of its own thread (paired 1.002), and not
advising the heap's huge pages for relinks (no difference in 6 pairs).
A full re-place's write phase is mostly the build ID's 1 MiB chunks
digested again (12-19 per patch: the object's contributions land in
every debug section, each in its own chunk) and unmapping the image
(zapping the pages the digest read), which must finish before the build
is released (a writable mapping makes `exec` fail with ETXTBSY).

## LLD-order extraction drain on Chrome release (i9, 2026-12-10)

The longest serial stretch of a Chrome release link (no ICF) is the
LLD-order archive drain (`bald_resolve_extract_drain::lld_order::settle`):
23.8k members extracted, 2.78M of their symbols walked (1.45M definitions
raised, 1.10M undefined references with a lazy entry, 305k references
queued), 58-76 ms on one thread while the 23 other workers parse what it
extracts and idle about a third of the time. About half of it is
`append_references`, a quarter `settle` itself. Tried, no change to the
drain or the link: prefetching each member's symbol, metadata and entry
arrays whole plus lazy states 8 symbols ahead; pinning the drain to the
P-cores (its time is bimodal, ~60 or ~72 ms, on E-cores and on P-cores
whose SMT sibling is busy alike). The drain is order-dependent and runs at
~12 ns per symbol; shortening it needs less serial work per symbol, not
placement or prefetching.

Why prefetching did nothing: only ~110k of the walk's loads missed L2. It
was branch-bound, ~28 cycles per symbol, about 10 of them mispredictions
(one per two symbols) as definitions and references interleave. Splitting
each member's symbols by kind ahead of the drain (`bald-resolve-extract-
walks`: definitions to raise, then references to check, names without an
entry dropped) cut `append_references`' cycles ~5x and the drain under perf
from 68 to 41 ms. Raising a member's definitions first only drops
references to names it defines itself, which popping would settle anyway;
the drain equivalence tests compare both walks with and without commons.
The lists cost ~0.5% of the link's cycles to build for every member: built
in the link pool at the drain's start they queued behind member parsing
and took the whole gain, so they are built on the drain's own pool.
Chrome release -8 ms median over 16 alternating rounds (~1%), outputs of
nine release links byte-identical; it applies only when no extraction
causes are reported.

Smaller serial pieces fixed the same day: `gc_relocation_candidates` walked
every global on one core (~5 ms), and the Arm CMSE veneer object was
searched for by name in every link (e28fa3d587).
`resolve_mid_exclusions`' tail runs on ~8 of 16 shards for ~20 ms; finer
sharding was measured before (32/64 shards: noise or slower).

## Shared references to earlier archives in the LLD driver (2026-12-31)

The one-pass planner used to reject an entire link when any library
referred to an archive name. In the Chromium release capture on x86-64,
165 of 167 matching strong references were already satisfied. The other
two pulled a FreeType member. On AArch64 the same two names were left
out of 120 matches.

Look the references up in the completed archive map alongside the object
roots. LLD can pull an earlier provider even under `--as-needed`. A weak
reference to an archive name, a later provider, or a reference and shared
definition at the same input time can depend on earlier bindings or on
which dynamic symbol LLD sees first. Leave those to the ordered engine.

Checking just the live set missed an observable difference. On x86-64,
1,743 member positions in 247 groups differed with the right members
selected at the right times. For links that used to take the ordered
path, feed the matching roots to the depth-first walk in dynamic symbol
order and visit all tied groups. After that change both Chromium outputs
matched the ordered engine. Other links initially kept their old order.

## Ordering strong archive definitions in the one-pass planner (2027-01-01)

A shared weak name is only one way to observe the order of tied members.
When the last of three members references the first two, all three can
load together. A section contributed by each member then has bytes
3, 1, 2 in LLD's output and 1, 2, 3 in archive order.

Walk every tied group in reference order. This removes the weak
definition flags, per-bucket lists and global set of times to check.
On Clang release this changed 24 member positions and on Godot debug
it changed 400. Both files now match the ordered engine byte for byte.
Neither Chromium release file changed. The absolute change in user
instruction count was below 0.3% on each of the four captures on the
Ryzen 9 7950X3D.

## Parallel LLD-order selection on Chrome release, re-measured (i9, 2026-12-10)

`bald_resolve_extract_unordered` refused Chrome release twice: at its
shared-library gate (167 reference events from libraries, all strong) and
at `exposed_drain`. The first gate is stricter than lld needs: only a weak
binding (a weak library reference, or a weak reference in a loaded member)
skips later library references, so strong events with no loaded weak
reference are plain references. With that narrowed and `exposed_drain`
bypassed, the plan matched the ordered drain exactly (23,821 members, with
and without ICF; `BALD_INTERNAL_VERIFY_UNORDERED=1`), but the link was
12 ms slower (724 vs 712 median, 12 rounds). The plan's own costs: the
definers index 20 ms (C++ archives' millions of repeated definitions defeat
the table's 2^18 record, so every member's definitions are walked on the
8-thread plan pool), roots 12 ms (512k root references, scattered state
and definer lookups; no faster on the plan pool), relaxation 26 ms,
committing 10 ms: ~70 ms against the ordered drain's 41. The narrowed gate
is kept as a patch (`~/bald-patches/unordered-strong-dso-references.patch`
on the i9) until a link that passes `exposed_drain` shows it pays.

## What lld-exact member selection costs (i9, 2026-12-10)

Measured by replacing the LLD-order drain with Wild's rule (a parallel
closure: a strong reference to a name nothing defines yet loads its
provider, in any order; experiment only, patch
`~/bald-patches/wild-rule-selection-experiment.patch`). Chrome release
without ICF: selection 8-11 ms instead of the drain's ~40, 23,763 members
loaded instead of lld's 23,821, extract 111-123 ms against 115-122, link
min 686 both, median 696 against 712 (12 rounds). Member parsing, which
overlaps the drain, sets extract's pace either way. Matching lld's selection
costs at most ~2% here; the ~100 ms gap to Wild is elsewhere.

## Extraction setup on Chrome release (i9, 2026-12-10)

Selection's steps before the drain, measured from `select_live_inputs`'
entry: lazy table ~15 ms (12 since `4afa27d978`'s per-shard definition
records), seeds ~5.5, member resolution ~6.5, queue setup in `extract` ~6-7
(filter 2.1, splitting per-file results 0.9, copying 512k queue entries 1.9
and their causes 1.0), the drain ~40-45 (since `d0b1457744`), and member
parsing outlasting the drain by 2-10 ms. Tried and not kept:
- reserving each file's kept seeds up front: 6.35 vs 6.46 ms, noise;
- recording each definition row's entry while building the table, so member
  resolution probes only references (patch
  `~/bald-patches/recorded-definition-entries.patch`, i9): resolution
  6.4 -> 5.4 ms, but the build 16.5 -> 25.3 ms (2.9M scattered row writes
  from 16 shards and a pass over 1.5M entries to map slots to final
  ordinals). As with merge dedup's direct tables, scattered writes cost more
  than the lookups they save.
The seed scan already reads names' hashes from the parse metadata; nothing
left there to remove.

## Input copies against mappings, again (i9, 2026-12-10)

On Chrome release (no ICF, fragmented memory, ~670 MB of free 2 MiB
blocks) 24.6% of the link's busy CPU samples are in page-fault handling;
the largest share, ~10% of all busy CPU, is `pread` copying inputs below the
read cutoff into fresh arena pages (only 29% of fault time is zeroing).
Mapping instead, 6 alternating rounds: every input mapped (cutoff 0) 720 ms
against 706; every input mapped with `MAP_POPULATE` 884; populate above
16 KiB or 64 KiB 827 and 751. Populating synchronously under the mapping
lock costs far more than the copy's faults. The copy stays; expand already
matches Wild's input opening (~150 ms) on this host.

## File reads when ELF starts the expansion pool late (i9-14900K, 2026-12-22)

The input context sometimes had no initial worker count and still copied
files up to 256 KiB in an eventual pool of 16 workers or fewer. On Linux
x86-64 the actual expansion pool can lower that cutoff to the usual 16 KiB.
A link already limited by its size keeps the lower limit.

Changing the cutoff alone regressed cold links. For a 300-member C++ thin
archive with one worker, a speculative read followed by a mapping added
300 voluntary context switches and 300 major faults. With the file data
evicted, 84 ms became 102 ms. Linux already checks the opened file's
metadata to share mappings. When a regular file matches a size hint above
the cutoff, skip the speculative read. Stale hints and streams still take
the fallback. With both changes, two lazy archive links were 7.9% and
8.6% faster on cold data with automatic workers (48 pairs each).

Paired release builds at de5446b696 replayed 497 Firedancer links on ext4
under GNU Make. Wall time fell 2.9% at eight jobs and 3.8% at 32 (20 pairs).
A second replay replaced 2,700 lazy object groups with 23 LLVM thin
archives in the same member order. On this input, wall time fell 27.7%
and 27.2% (14 pairs). All 497 outputs matched across both forms at fixed
paths. Two local GCC 13 startup objects differed from the recorded
checksums and stayed the same across comparisons.

## Overlapping reads of cold ELF thin archive members (i9-14900K, 2026-12-22)

Checking for LLVM bitcode immediately after mapping each external member
made the opener wait on its first page. In the Linux x86-64 ELF expansion
path, a cold sample or a bitcode member moves registration to a parallel
pass after opening the archive members, before the symbol scan. Keep each
member paired with its physical header offset, even when names repeat.

Sample at most 16 regular mapped members per link with a one-byte
`RWF_NOWAIT` read at offset zero. A would-block result enables read-ahead
on the open descriptors. Require the actual size to match the archive
hint and be at most 1 MiB. Request up to 128 KiB at the start and up to
64 KiB at the end, skipping overlap. These ranges often cover the ELF
header and the section table. Unsupported hints leave demand paging in
place. A whole-file request alone had missed the section table and cost
7% with eight workers pulling 299 of 300 objects with 280 KiB of padding
each. With the two ranges the slowdown disappeared (40 pairs on ext4).

Always delaying the check hurt when only the last 32 of 300 members
were cold. At eight workers this cost 6–9%. Check warm members as they
open until the archive needs the second pass. Let that pass split short
runs of cold members. Three repeats of 104 pairs each showed no clear
change from the original implementation in this case.

Plain releases at 50393a4dfe linked private copies after eviction and a
residency check. With default settings and a fresh output, two 300-member
lazy C++ links took 46.1% and 46.5% less time (38 pairs each). Whole-archive
links saved 22% and 23%. With `--no-fork` and the cache disabled, three
Firedancer commands repacked as LLVM thin archives saved 25.9–36.5%. No
median input byte count rose in that 22-case comparison. Warm builds and
Chromium showed no clear benefit.

## Fully cold inputs

`bench-cold-inputs.py` evicts file data, but dentries and inodes stay cached.
A loop-mounted ext4 copy (`losetup --direct-io=on`, remounted before every
link) makes all three cold: Chrome release then takes 1.26-1.91 s against
Mold's 3.96-4.27 s, and reading every file with 48 `cat` processes takes
0.54 s, so the input phases are near what the device allows. Without direct
I/O the loop device itself serializes reads, which says nothing about a disk.

## Windows full-PDB links on 8 cores (Ryzen 7700X, 16 threads)

Clang's link waits on its type merge, which runs from comdat planning to
past section planning in the background pool (two thirds of the threads,
below normal priority): `pe-sections` is mostly that wait. Ratios are
candidate/main paired medians over 15 alternating runs.

| Candidate | Observation | Decision |
|---|---|---|
| Merge pool at full width, below normal priority | Clang 0.98, LLD 0.97, Godot 1.03-1.05 | Keep two thirds |
| Full width, the last third held at a gate until planning returns | Clang 1.04, Blender 1.03 | Keep two thirds: at 10 threads the merge already fills the 8 cores |
| CodeView GUID input hashing (0.8 CPU-s on Clang) moved from planning into the merge wait, on the threads the merge pool leaves idle | Clang 1.05; `pe-sections` unchanged | Keep it in planning: it never delayed the merge |
| COMMON chunks: skip references and dropped COMDAT copies before hashing names | `pe-symbol-plan` unchanged within noise | Not kept |
| Previous outputs deleted by a detached helper after the link exits | Blender 0.995, O3DE 1.00 over 25 runs | Not kept |

Clang's merge by phase (wall, 10 threads): parse 240-260 ms, group 160-200,
map 32-38, remap 24-28, check 64-70. Parse is throughput-bound, not skewed:
2,216 sources, the longest 20-60 ms, 2.4-2.8 CPU-s in all. Within it,
fingerprint hashing is about a quarter, the record walk a fifth, and
`parse_record` with its name scans a sixth. Hashing each record's
fingerprint input in one call (its normalized bytes with reference fields
replaced by kind codes, then the targets' identities) instead of one per
span and field cut parse CPU only about 3% (2,314 to 2,235 ms, minimums
overlapping) and left whole links within noise (Clang 1.01, O3DE 0.99), so
it was not kept: rustc-hash's bulk `write` was already cheap. Page faults are a fifth of
Clang's traced CPU: first touches of mapped archive members, mostly in type
parsing and CodeView GUID hashing. Reading archives of 8-512 MiB into memory
instead of mapping them (as medium objects are read) made every link
slower: Clang 1.16, LLD 1.12, Godot 1.16, Blender 1.14. Archives are 95% of
these links' input bytes, and copying them costs more than the faults on
the pages actually used.

The deletion looked like 55 ms of Blender's exit in a WPR trace, purging the
old PDB's cached pages, but the trace's page-fault events inflate that
kernel work: untraced, a link's exit costs about 40 ms with either policy.
Check exit-time costs against untraced wall time before acting on a trace.

## PE `#include` relinks (Debug Clang replay, Ryzen 7700X)

`scripts/bench-incremental-windows.py --kinds print --steps 3
--edits-per-file 3`: an edit that changes archive selection, so the first
re-placing attempt declines and a retry selects archive members again.
Relinks went from about 1.27 s to about 0.88 s through selection replay
(`clanker-docs/pe-selection-replay-design.md`), handing the declined
attempt's reads to the retry, skipping the retained-map manifest on a
retry, PDB streams read with room to grow, and cheaper PDB hash edits.

What did not pay, or was set aside:

- The PDB view's unmap (~50 ms, for every page the patch read; the image
  view's is ~1.5 ms) now runs on a thread during the commit, joined after
  it: Windows lets a file with a mapped view grow and be renamed away and
  back (only shrinking fails, error 1224), and a PDB that shrinks drops its
  view first. About 30 ms off every step. Unmapping before the commit, on a
  thread joined before it, had gained nothing.
- Reading the PDB's large streams with positional reads (a `ReOpenFile`
  handle per thread, page hashes standing in for `write_back`'s compare)
  instead of through the map: no unmap cost. First measured ~90 ms slower
  on the first relink after a full link, but that was the write-back
  stall below; once the full link flushed its outputs in order it was
  faster on every step (#include ~0.88 -> ~0.85 s, body edits ~0.50 ->
  ~0.48 s), and is kept.
- A replayed member's light parse (`CoffObject::parse_light`) is about
  20 ns per section, ~0.35 CPU-s across Clang's 2,142 replayed members;
  reading the headers alone is 1.1 ms of its 30 ms on `clangSema.lib`, and
  allocating and filling the per-section vectors is about half. Only
  objects that parse their sections lazily would remove it.
- `pe-archive-index` (~73 ms) is name parsing and first touches of the
  archives' indexes, in parallel already; reusing it needs persistent name
  IDs.
- A step that removes many names from a globals-hash bucket still hashes
  each record's name there; comparing in place only pays for a few.
- Relinks of body, line and helper edits (~0.5 s) stalled 0.2-0.5 s, at no
  CPU, in roughly every other replay: closing a PDB handle (NTFS cleanup)
  waited for the file's paging lock while the mapped page writer wrote the
  PDB back, zero-filling on disk (`CcZeroDataOnDisk`). A full link creating
  the 1.1 GB PDB (or image) through a mapping leaves its valid data length
  at 0 for ~20-30 s, until Windows writes the pages back late and in no
  order. The early-exit worker now flushes those views in order after it
  releases the build (`bald_output_unmap::flush_after_release`): valid
  data is whole when the link returns, the worker lives ~1.5 s longer, and
  12 relinks in four replays showed no stall. Found with thread-time
  stacks (`scripts/windows-cpu-stacks.md`, `BaldWaits`).
  That flush holds the file's lock while it writes, and a link of the same
  output started within ~2 s opens the file to check its identity
  (`bald_output_stage::followed_identity`): flushed whole, cached full
  relinks run back to back waited 0.5-2 s (Clang 1.6x, Godot and Blender
  1.3x the build before the flush). Flushed in 16 MiB chunks, in order, an
  open waits for one chunk; back-to-back relinks matched or beat that build
  and replays showed no stall.
- Placement (`pe-replace-place`, ~46 ms) is serial and diffuse: `place`,
  selection, section and symbol keys, each a few milliseconds. A first-
  edited object's cold detail (127K symbols) runs its lookups in parallel,
  13 -> 7 ms.

Body, line and helper relinks later reached ~0.31 s: the DBI section
contributions merged in parallel parts, the ~1M-record exception table
rebuilt and mapped by runs instead of per record (tables ~17.5 -> 9.5 ms,
the PDB patch's start ~17 -> 3 ms), and the patch's disjoint mapped writes
copied in parallel (write ~14 -> 9 ms; its page faults were most of it).
Set aside then:

- Reading a rebuilt `clangSema.lib` (672 MB) whole is ~40 ms of every such
  relink, at ~17 GB/s from the cache: bandwidth-bound. Proving members
  unchanged without reading them would trust archive metadata.
- Reading PDB streams into uninitialized memory (`ReadFile` on a raw
  pointer) instead of zeroing ~600 MB first changed nothing measurable:
  the cache copy is the bound, not the zeroing.
- `write_back` hashes the 386 MB global-records stream (~7 ms) to find its
  few hundred changed pages; skipping that needs every writer of the stream
  (procedures, references, publics, reindexing) to record its ranges.
- The retained side-output map seals itself with a content digest of the
  image (~52 CPU-ms at startup). An identity seal is unsafe on Windows,
  where the mtime may move at write-back and the save can run in the
  early-exit worker.

## PE `#include` edits without the selection retry (Debug Clang, 2026-12-10)

An `#include <cstdio>` edit used to decline its first re-placing attempt
("archive selection dependencies changed") and retry with the archives'
selection worked out again (~0.65 s). The object's selection dependencies
(`bald_pe_incr_namespace::dependencies`, recorded per owner) had changed
only in ways the selection walk cannot see:

- New references to CRT imports. A name in `State::importable` has an
  import member as its first definer in the link's archives (patches keep
  that so: expand refuses a rebuilt archive that gains an earlier native
  definer); the walk fetching it, at any point, loads only that member,
  which defines nothing else and refers to nothing. Such references are
  not dependencies, unless the image resolves the name to an object's
  definition (an earlier fetch would duplicate it) or the image GUID
  hashes the imports in order (no PDB).
- New string literals: definitions of names the image neither defines nor
  refers to. A check passes when the dependencies without them match the
  recorded ones; the recorded row keeps them.
- Definitions and references reordered among each other: the walk adds an
  object's definitions, then follows its references
  (`bald_pe_extract_scan::queue`), so each list keeps its order but not
  their interleaving.
- `/FAILIFMISMATCH` moved among the directives: its values count, sorted,
  not its place.

The edit now patches on its first attempt: ~0.65 -> ~0.34 s, the same as a
body edit. Over three `#include` steps the image equals the retry path's but
for its fresh CodeView GUID; two ten-minute runs of
`fuzz-pe-relink-behavior.py` (17,900 edits) found nothing.

## PE edit replays on captured applications (2026-12-10)

`scripts/bench-incremental-windows-apps.py` replays the same edit kinds
through a captured application's own Ninja build (Blender, O3DE's launcher):
it edits a library source, rebuilds the link's inputs and relinks from the
captured command line, dropping `/OPT:REF`, which turns `/INCREMENTAL` off
as in lld-link. Run it after a full link has the inputs in the cache: a
link right after a rebuild reads them cold (4.7 s against 1.5 s on Blender).

Blender 4.5 (Release, clang-cl, RTTI) fell back to full links on every edit
at first, for reasons the Debug LLVM replay never meets:

- C++ vtables with RTTI are COMDATs selected by size (`largest`); placement
  refused any object holding a COMDAT selected by contents. It now keeps
  them when the object's copies (selection, key, size, bytes) are as the
  full link recorded (`bald_pe_incr_refs::policy::comdat_selection_digest`):
  with every other copy unchanged, so is every choice.
- Asserts embed `__FILE__:__LINE__` strings, so moving lines renames string
  literals: definitions of names only their object defines and uses are no
  longer selection dependencies (`namespace::dependencies`' `private`),
  decided alike when recorded and when a patch checks.
- Weak externals' auxiliary records hold their target's symbol index, which
  moves when an edit adds symbols before it: the target is hashed by name,
  and only the search mode of the record.

Every Blender edit kind then patches on its first attempt, 0.16-0.36 s
against 1.33-1.52 s full links; the patched image passes the capture's
Python fixture. Testing the private definitions costs two name lookups
each, so they run in parallel and once per patch (`SelectionDependencies`).

O3DE's launcher (MSVC `/Zi`) did not patch at all: its objects' types live
in compiler PDBs (LF_TYPESERVER2), one per library, which every recompile
appends to, and the patch refused a changed input it does not link. Each
compiler PDB's type map is now kept once, in a `/bald-type-servers` stream
of the linked PDB, with its record counts and a digest of them
(`bald_pdb_incremental_state::servers`); module states name the PDB. A
patch accepts a changed MSF input that a recorded entry names, checks that
its first records are the recorded ones (else it was written anew: full
link), merges only the appended records, and appends their indices to the
stream. Full links scan each compiler PDB's shared map once, not once per
module that names it.

First edits of an archive member then still linked in full, for two
reasons. The cold path (`bald_pe_incr_cold`), which rebuilds a member's
detail from where its contributions lie, wanted every COMDAT it provided at
a section start, but a COMDAT in an ordered group (`.tls$` of a
function-local `thread_local`, `.rdata$r` RTTI) has its place in the
group's row; such a COMDAT now keeps that place. And the stream held only
the maps of modules the full link recorded in detail: it now holds every
compiler PDB's, and a module with no recorded state finds its map by the
GUID its LF_TYPESERVER2 names. Each chunk holds its indices as zigzag LEB128
differences: O3DE's 28 million take 32 MB, not 113 MB, and a patch reads
them in 6-26 ms. Every edit of the replay now patches, 0.26-0.51 s against
2.6-2.7 s full links.

A warm `/INCREMENTAL` full link of the launcher takes 2.97 s against 2.38 s
without the cache (medians of 5). The use counts counted every module's
copy of a shared compiler-PDB map, hundreds of millions of increments: each
map is now counted once, weighted by its modules (2.84 s). What remains is
spread thin (CPU stacks, `scripts/windows-cpu-stacks.md`): recording the
state (~1.0 CPU-s), input fingerprints (0.65), archive digests (0.35) and a
dozen smaller records, and large-page allocation landing beside
`comdat_info`, which then runs on half the CPUs. Neither moving the compiler
PDBs' stream buffers to ordinary pages (2.84 s against 2.77 s, 7 rounds)
nor turning large pages off for the whole link measured better beyond the
incremental arm's noise (2.76-3.24 s across rounds): kept as they are.

That attribution was wrong: the input cache costs nothing (a cache-on link
without `/INCREMENTAL`: 2.35 s against 2.37 s), and the incremental link's
worker uses only 2.6 CPU-s more before it releases the build. Its threads
waited. Before linking, the input cache read every compiler PDB (1.9 GB)
into memory to note its content, which the type merge then read from its
file again: 400,000 page faults on the critical path, counted in
`pe-comdat-info`. Like archives, compiler PDBs are now mapped
(`bald_input_io::is_mapped_file`); the cache digests them after the
release, and drops a digest whose file changed meanwhile. Then, of what
only the next patch needs, the PDB's module type states and use-count
tables are worked out after the release (`bald_pe_pdb::Incremental`), the
data-CRC positions are gathered in parallel, and the reserve's passes over
every placement run in parallel. Warm `/INCREMENTAL` full links, medians
of 7: 2.48 s against 2.37 s without `/INCREMENTAL`, from 2.76 s. What
remains is the incremental layout itself (interior code references while
relocating, slot sizes while sorting, a larger PDB), the compiler-PDB maps
stream, and the members' selection facts (24 ms, first links only: later
links rewrite only changed archives' records).

Those facts are now written after the release too: when extraction ends,
its name lookups and each member's (slot, offset, bytes) move to a
`bald_pe_selection_facts::Pending`, whose job finds each member's parse
among the link's objects by its bytes. (Keeping the extraction cache for
the job instead kept its shared objects alive past the point the link
takes them over whole: every link failed.) Relocation's interior-reference
proof collects a section's targets and takes its object's lock once, not
once per relocation, and the compiler-PDB maps are encoded beside the
module streams. Medians of 9: 2.49 s against 2.42 s without `/INCREMENTAL`;
the arms alternate, and a link right after its own arm's previous one runs
~0.15 s slower (that run's 1.5 GB of outputs were just deleted): counting
only the others, 2.40 s against 2.31 s. What remains is the incremental
layout: slots in every section, its reserve, interior references, a larger
image and PDB.

A patch then took 0.25-0.44 s. A module's type-server record changes as
its compiler PDB grows, which read the whole TPI (450 MB, 41 ms) on every
patch; the changed compiler PDBs are now checked first, and the TPI is read
only when one gained TPI records, as a new type adds (a body edit adds only
IPI records). Body and comment edits: 0.30-0.38 s -> 0.25 s. The replay's
`print` edits failed to compile in O3DE, whose warnings are errors (`getenv`
is deprecated, C4996): the harness silences that warning around its line.

Godot 4.4 (SCons, clang-cl, static CRT): every edit kind patches,
0.12-0.26 s against ~0.75 s full links, and the patched editor passes the
capture's GDScript fixture. Two fixes got edits of
`core/object/object.cpp` there:

- An inline variable's dynamic initializer is a `.CRT$XCU` COMDAT beside
  it. An object whose copies another object provided placed nothing in
  the CRT table, so the full link recorded no ordered owner for it; the
  patch then counted its grouped sections as new geometry and laid the
  whole table out again, libcmt's `guard_support.obj` (`.00cfg`, which
  re-placing refuses) with it. Such an object now stays out of the groups
  while its copies are still another's.
- A plain reference to a name an archive member loaded before the edited
  one defines is not a selection dependency: the walk meets it defined.
  Members load in image order; command-line objects do not, so only
  members count. `print`'s `getenv`/`fputs` still retry: the CRT members
  defining them load after the edited object.

## PE relinks of real commits (Debug Clang, 2026-12-11)

`scripts/bench-incremental-windows.py --commits A..B` replays a range of
real commits instead of synthetic edits: LLVM release/22.x from 22.1.1 to
22.1.8 (179 commits, every one of them rebuilding some of clang.exe's inputs)
through the Debug clang replay tree, `bald-incremental` against `bald-full`,
EPYC 9254. LLVM's default `LLVM_APPEND_VC_REV=ON` stamps the commit into
`VCSRevision.h`, so each commit rebuilds `Version.cpp`, `LTO.cpp`,
`AsmPrinter.cpp` and `IRSymtab.cpp`, which each hold a copy of one string
literal whose name hashes the revision.

At first none of the first five commits patched: the four copies rename the
literal together,
so the patch saw changed discarded COMDATs (`discarded_comdats` is only a
digest) and a member, `Version.cpp`'s, that might no longer be pulled in.
Each fallback cost ~1.8 s against a 1.37 s plain link. With the stamp off,
34 of 66 linked commits patched (0.33 s median); the rest of the C++ fixes
added or renamed inline functions and fell back the same way.

What changed, all commits replayed with the stamp on:

- A rebuilt member still pulled in by a plain definition something else
  refers to is not "no longer needed" (`bald_pe_incr_pull::drop`).
- The full link records which names it kept as ANY COMDATs, and those some
  copy of which selects by size or contents. A changed discarded set is
  accepted when every discarded copy and the kept one are ANY, the kept one
  comes earlier in input order and the section defines no other name
  (`place::discards_hold`). That check is linear: per discarded copy, it
  cost 6.2 s on `SemaTemplateInstantiate.cpp`'s object.
- The 4 GiB input budget is checked from the inputs' sizes before reading
  them (a version bump's fallback, 1.7 -> 1.4 s).
- Hot members are bounded by a sixteenth of the objects' bytes (at least
  64 MiB), not only by count: header edits had marked 445 members hot,
  doubling `.text` (157 -> 354 MB) and the state (60 -> 300 MB), so every
  later patch and full link slowed.

Result: 164 of 179 commits patch, 0.60 s median; all 179 links take 137.7 s
against 245.1 s for plain links. The 15 fallbacks: seven version bumps (budget),
six reselections or discarded-set changes the check cannot prove (a winner
after the object, or a section with other names), one "no longer defines the
name it had", and one header edit rebuilding ~300 members that runs out of
`.rdata` reserve only after 3 s of detail, reselection and placement work.

Profiles of that replay's patches and fallbacks (WPR, `scripts/windows-cpu-stacks.md`)
then found, in order of payoff:

- A patch walked the PDB's whole global symbol records (hundreds of MiB)
  once per changed module to repoint its S_PROCREF records, four walks per
  commit (~210 ms). The globals hash names each reference: they are now
  found in their names' buckets and patched in place, the hash parsed once
  and written again only if a module still re-adds its references.
- Retired publics were found by hashing every public's name on one thread
  (~1.5 M names, 75 ms): now across the pool.
- An incremental full link dropped each CodeView patch record a relocation
  overlaps by testing every record against every relocation of its
  section (`bald_pe_write_debug`): collecting PDB modules took 302 ms
  against a plain link's 40 ms. Now by bisection, so incremental full
  links cost ~0.1 s more than plain ones, not ~0.35 s.
- An earlier object newly instantiating a COMDAT a later one provides
  (inline functions, string literals) is alike, not a change of winner,
  when its copy relocated at the image's copy equals the bytes there
  (`bald_pe_incr_select::same_copy`, AMD64). References to names the
  object itself defines elsewhere resolve where the image has them: all
  three such commits now patch.

With these, 167 of 179 commits patch, 0.29 s median; all 179 links take
80.3 s against 247.5 s plain (3.1x), every output passing its checks, every
30th step's PDB and debugger checks too. The 12 fallbacks: seven version
bumps and one header edit the performance policy refuses, two reselections,
one copy unlike the image's, and one function a cold-recorded member gave
up: its debug records would have to move to the surviving copy's module.

After that run, commit 113 (ten rebuilt clangSema objects) patches too,
but in 2.0 s, slower than a full link: 0.5 s placing them (selection,
discarded-copy checks and name lookups, on one thread) and 0.2 s merging
their CodeView types, one module after another.

Leaving out of the selection dependencies the definitions of names
nothing refers to undefined nor roots ("inert": no reference fetches a
member for them, so their definitions select nothing) removed the retry
from the first patch after a full link, but was first reverted
(715458e9f0): the full link left such a name out of an object's row, while
a patch counted it in once an earlier patch had laid out another object
holding a copy, as `State::referenced` does not tell a COMDAT copy from an
undefined reference. Over the first 14 commits nine patches retried with
it, five without. Patches now record their objects' undefined references
apart (`State::undefined`), and a name stays inert until one refers to it.

Cold-object gaps (541edd2614) briefly cost four of these commits their
patch: a new section took a gap holding a pinned definition's old address,
where that definition's jump must go when it moves ("has no room for a
jump"). Such gaps are no longer offered (311782d17a).

llvm-lib's archive map names one member per symbol, the last that
defines it, so an edit that instantiates an inline function another member
holds moves that name's entry, and the unchanged member's index digest
changes: commit 113 moved two `std::` helpers' entries for
`TemplateArgumentLoc` from `SemaExprMember` to `SemaTemplateInstantiate`,
and the patch retried selection (~0.4 s). Member digests are now sums of
per-name shares, so a patch works out which names an unchanged linked
member gained or lost to the changed members (`bald-pe-incr-expand`'s
`moves`), checks the sum against the recorded digest, and accepts the move
when every such name is inert; a patch that also pulls in a member still
refuses. Commit 113 then patches in 1.6 s without retrying, against 1.75 s
for its full link: 0.52 s placing ten objects on one thread, 0.21 s
appending their types, 0.19 s rebuilding cold objects' details.
With both, none of the first 14 commits retries selection (five did):
their patches take 5.39 s against 7.32 s, the slowest 0.55 s against 0.95 s.

Then the per-section and per-symbol passes over commit 113's ten objects
went parallel: placement's COMDAT selection and discarded-copy checks
(`bald-pe-incr-select`, its `discards`), the discarded-COMDAT digest (its
sorts compare long mangled names), and `pull`'s passes over every symbol.
Layout fell from 0.44 s to 0.31-0.35 s and the patch to 1.37-1.44 s,
against 1.45 s for the full link from the same inputs. Hashing each
external's name once, in parallel (placement hashed some in three passes,
and one pass hashed every symbol, statics too), brought layout to 0.26 s
and the patch to 1.30-1.33 s against 1.46 s.

Commit 113's type append (0.2 s on one thread) merged each changed module's
whole graph: a full link records no module maps, so the first patch after
it reuses nothing in the type streams (1.3 million records for ten clangSema
objects, deduplicated only among themselves). With nothing to reuse, that
merge is the full link's from nothing with every new index shifted past
the streams' records, so `bald-pdb-incremental-fresh` runs the full link's
parallel merger and shifts its output: 0.06 s, the PDB and image byte for
byte as before. A later patch, whose modules have maps, first looks up in
parallel which records the tables hold already
(`bald_codeview_incremental::known`) and merges only the rest in module
order: 0.26 s to 0.13 s for a second patch of the same ten objects, again
byte for byte. The patch takes 1.17-1.21 s against 1.46 s for the full
link. Timing layout's steps with `--stats` phases and timers in `place`
then showed `scope::refer` (58 ms: every changed symbol's name hashed, the
references sorted, on one thread), `drop::dropped` scanning the full
link's whole referencer table, and the contents-selected COMDATs' digest,
hashed twice per object; with those parallel or done once the patch takes
1.12-1.18 s. To repeat it
without recompiling, stash the five libraries commit 113 changes
(clangSema, clangBasic and the three holding the revision string) at both
commits and swap them around a full link; a copied output directory does
not serve, as the relink proof checks the outputs' file identities.

## Chromium one-file edit (base/win/enum_variant.cc, 2026-12-12)

llvm/llvm-project#35265 timed touching `base/win/enum_variant.cc` in a debug
component build: 121.1 s, 98.3 weighted seconds of it linking, as LLD
rewrote unchanged import libraries and downstream DLLs relinked (since
fixed). Measured instead in `out\BaldPerf` (775573f259, release with full
symbols, static, no ThinLTO; `scripts/windows-perf.md`), 48 threads, by a
logging stand-in for `lld-link.exe` (ninja's commands unchanged), adding a
line to the file each step. The edit relinks `chrome.dll` and two V8 code
generators that link `base`, which run and regenerate sources: about 345
steps, 24-26 weighted seconds of compiles, whatever the linker.

| linker | rebuild | weighted link | chrome.dll | snapshot / code cache generators |
| --- | --- | --- | --- | --- |
| LLD (REF, ICF) | 75 s | 43.8 s | 26 s | 13-14 s each |
| LLD `/OPT:NOREF,NOICF` | 77 s | 45 s | 25 s | 14-16 s |
| bald full (REF, ICF) | 51-53 s | 16-21 s | 7-11 s | 4.7-5 s |
| bald `/INCREMENTAL` (NOREF, NOICF), patch | 42-44 s | 8-10 s | 1.4-1.6 s | 0.17-0.67 s |
| bald `/INCREMENTAL`, full fallback | 55-60 s | 22-27 s | 11-16 s | 6-7 s |

Using bald in Chromium's build found:
- Chromium's toolchain is no Visual Studio environment: `mt.exe` (merging
  `/MANIFESTINPUT`s, which lld-link does itself) is not on `PATH`. bald now
  falls back to the newest Windows SDK's (`bald_pe_msvc_dirs::output`).
- Windows would not run an executable written through a mapping for 2-5 s
  after the link, even after bald exited (`ERROR_SHARING_VIOLATION`; no
  handle had write access), and the build runs the generators it links at
  once. Executables are now written with WriteFile. A 65-300 MiB test
  image did not reproduce it; Chromium's 300 MiB generator did, every time.
- `<output>.bald-cache.d` beside `initialexe/chrome.exe` broke Chromium's
  `reorder-imports.py`, which copies every `chrome.exe.*` and cannot copy a
  directory. The default cache directory is now `.<output>.bald-cache.d`.
- Siso sets the times of a step's outputs after it: all to one time where
  the step left one as it was (a patch leaves an unchanged import library,
  a null link every output's bytes), even to the times they had. Setting a
  time moves the change time, which the output's recorded identity holds,
  so every other link of `chrome.dll` was full. An output whose change time
  alone moved (`OutputTimesChanged`) now goes to a re-placing patch, whose
  image digest proves its bytes, and never in place or null; side outputs
  whose change time alone moved pass too, a small one (an import library)
  only holding its kept bytes, the PDB on its metadata. `chrome.dll` then
  patches at every edit (1.45-2.2 s; rebuilds 44-47 s).
- Siso decides by bytes, not times: after a null link, which leaves every
  output's bytes as they were, it gave the image and the PDB one new
  modification time, ~20 ms after bald dated them both (touching the PDB on
  a null link, tried, changed nothing). The V8 generators, which the edit's
  archive changes do not reach, alternated between a null link (0.17 s) and
  a full one (6.5 s). An image of the recorded file and size whose times
  moved is now `OutputTimesChanged` too, its bytes proven by the re-placing
  patch's digest, and a side output whose modification time moved to the
  image's current one passes as drift (the PDB on its metadata, a kept
  artifact on its bytes). The generators now take 0.17 s, then 0.65 s at
  every later edit (the digest of their 300 MiB images); rebuilds 42-43 s,
  weighted link 8.9 s. A PDB whose times moved must also name the image
  (its info stream's GUID and age are the image's CodeView record's): a
  link that leaves debug info alone never reads it otherwise.

The historical report this followed (llvm/llvm-project#35265: a debug
component build, 121.1 s rebuild, 98.3 weighted seconds of links) no longer
reproduces. In a debug component build (`is_debug`, `is_component_build`,
`symbol_level = 2`; chrome.dll 405 MiB) at the same Chromium revision, the
edit compiles one object and relinks `base.dll` alone: its import library
comes out unchanged and the `solink` rule's restat stops there.

| linker | rebuild | `base.dll` link |
| --- | --- | --- |
| LLD | 6.1-6.2 s | 0.62-0.64 s |
| bald `/INCREMENTAL`, first (full) | 6.0 s | 0.32 s |
| bald `/INCREMENTAL`, patch | 5.7-5.8 s | 0.13-0.14 s |

Siso's own work is most of the 6 s; bald saves about 0.5 s of link per
edit. Bald's first link left the import library as LLD's had too: nothing
downstream relinked.

## Godot 4.1 header edit under MSVC (godotengine/godot#77968, 2026-12-11)

The report behind Godot disabling MSVC's incremental linking (PR 80482): at
4.1.dev 72b5932, `scons platform=windows dev_build=yes scu_build=dev`
(`/Zi /FS`, one shared `vc140.pdb`, `/DEBUG:FULL`, so `link.exe` links
incrementally), adding a line to `scene/main/node.h` rebuilt in 54.9 s
with MSVC 17.6.2, against 24.0 s once the old outputs were deleted.
Reproduced with MSVC 14.52 (Build Tools 18.12), 48 threads; the edit
recompiles 62 unity-build objects, 764 MiB of the link's 1.4 GiB:

| editor link | link | rebuild |
| --- | --- | --- |
| link.exe, incremental (default) | 6.8 s | 33.1 s |
| link.exe `/INCREMENTAL:NO` | 4.0 s | 30.3 s |
| bald full link | 0.86 s | 27.2 s |
| bald `/INCREMENTAL`, before | 26-27 s | 52-54 s |
| bald `/INCREMENTAL`, after | 1.15 s | |

Today's link.exe still relinks slower incrementally than from scratch, but
by 3 s, not 31. bald's patch hit four problems:
- Rebuilding first-edited objects' details (`pe-replace-cold`) took 20-24
  s on one thread: quadratic in sections and ordered rows (fixed in
  ac3af052df).
- The patch then ran out of `.rdata` reserve: first-edited objects' unwind
  records (62,000 `.xdata` of ~9 bytes) have no old slots, and refilling
  their old space took 25% slack each, rounded to 16 bytes, which the gaps
  (the objects' old footprint, with 3% to spare) cannot hold; the rest
  went to the reserve on the code slot ladder (96 bytes each). Gaps now
  give sections under 256 bytes their size, and the reserve gives small
  data its size.
- Taking gaps scanned every gap of every output for each section (5.6 s
  of a 4 s link's layout); they are now kept per output, searched from
  the first large enough.
- Even then, re-placing half the link's objects (4.2 s) loses to a full
  link (0.9 s). The cost model counted changed input files, and each
  library counts once however many members changed; after `expand`, a
  patch whose changed objects exceed `Costs::changed_budget` (the input
  bytes times an eighth of the full link's share beyond a patch's fixed
  cost: a patch re-places a byte about eight times slower than a full link
  links one) now declines as a performance decline and links in full:
  1.15 s in all. LLVM commit 113 (10 objects) still patches, in 1.13 s.

Afterwards, through SCons, three edits each (link, then rebuild):

| editor link | `node.h` edit | `node.cpp` edit (one unity object) |
| --- | --- | --- |
| link.exe, incremental | 6.8 s, 33.1 s | 1.5 s, 12.1 s |
| link.exe `/INCREMENTAL:NO` | 4.0 s, 30.3 s | 4.0 s, 14.6 s |
| bald full link | 0.86 s, 27.2 s | 0.85 s, 11.4 s |
| bald `/INCREMENTAL` | 1.1 s, 27.3 s | 0.36 s, 11.0 s |

## PE commit series (Godot 4.4, Ryzen 7700X, 2026-12-11)

Single edits say little about whether `/INCREMENTAL` pays: a developer's
links follow commits, some touching one file, some a header half the tree
includes. `bench-incremental-windows-apps.py --commits BASE..HEAD` replays a
branch's first-parent commits through the app's build, links each with both
arms (`bald-incremental`, and `bald-full` with `BALD_CACHE=0`) and prints a
`TOTAL` per arm; `--trace-step` records one step's incremental link with
WPR. On Godot's `4.4` branch from `49a5bc7b6` (38 commits, 1-72 changed
objects each) the incremental arm first lost, 58.9 s against 30.0 s: the
patches that touched dozens of objects cost seconds, not the full link's
0.8 s, from per-object work that scanned whole-link tables:

- `owner_of`/`note_placed` scanned the placed ranges per object (now a
  B-tree, `bald-pe-incr-placed`); `state.added` was a sorted `Vec` taking
  inserts (now a sorted base plus a B-tree of recent bindings);
- `cold::detail` walked every name per cold object (now an index by owner
  and address, built once);
- the PDB patch indexed the whole TPI and walked every global once per
  module, and re-ran the publics retire test once per change for each of
  465k publics (now one shared type table and each distinct retire test
  once; the one-pass procedure-reference patch fixed the walks);
- `live_users::users` sorted whole user lists to ask whether one object
  was among them (`live_users::uses`).

A 71-object patch went from 20 s to 4.5 s. A full link's cost is no bound
on a patch, so the link now keeps `.pe-cost` beside the cache: the last
full link's time and running estimates of a patch's base and per-input
cost. A patch predicted slower than a full link is declined (`Kind::
Performance`) once the changed inputs are read, before the patch state
is; until patches of several inputs have run, each is taken to cost a
32nd of the full link (Godot's cost about a 22nd), and links of under
100 ms, whose times are mostly noise, are always tried (the fuzzer's
links otherwise fell back 60% more often). The changed inputs are
read and hashed in parallel: 72 of them took 308 ms one at a time, 143 ms
so, and that is what a declined commit costs over the full link. Test
suites, which set `BALD_INTERNAL_REPLACE_SPACING=0`, have no policy: what
a link does must not follow from how long another took there. A
`.bss` growing in an object without a cold slot moves into
the `.data` reserve, which held only the slotted objects' growth: the
reserve's uninitialized room now fits the largest uninitialized
contribution of any object (capped at 16 MiB, virtual only).

The series then cost 20.6 s incremental against 29.7 s full (28 patched,
10 full links). The remaining full links: archive members that may select
differently (steps 6, 12), private boundary ordering residues (4, 16, 32),
COMDATs selected by contents (31), fixed bindings (34), the policy (23,
26), and step 2, whose 72 changed objects include an 18 MB `.rdata`
section no reserve holds. Its attempt took 2.9 s against a 0.87 s full
link; the policy's prior now declines it, and the link takes 0.91 s.

Then (series 6) 14.6 s against 30.3 s: patches had also got faster (one
changed object: 0.13 s, 121 ms of it in Bald, no phase above 12 ms). Of
the remaining full links:

- Two objects holding a C++ vtable (a COMDAT selected by size) changed
  their other discards; one digest covered both, so the patch refused.
  The content-selected copies now have their own digest
  (`contents_comdats`), and the other discards get `discards_hold`'s
  proof.
- An i18n sync grows `editor_translation.obj`'s 18 MiB `static` table by
  11%. No external name anchors it, so the cold object's patch moved it to
  the `.rdata` reserve (5 MiB). A full link now leaves a quarter more past
  a cold section of a MiB or more (`cold_slot_of`), and a section with no
  old slot takes its cold object's smallest freed gap that holds it. Both
  syncs patch (0.19 s); the patched editor passes the GDScript fixture,
  which `--validate` runs after every incremental link.
- Three commits refused with "private boundary ordering or alignment
  residues changed in .data". The CRT defines `memcpy_$fo$` and its kin
  in empty `.bss` and `.data` sections; a name in an empty section binds to
  whatever follows it, so every object's shape in those outputs was
  checked. Nothing relocates against these names, so the full link now
  records no boundary for a name in an empty section that no object
  relocates against, through any chain of aliases, and no entry point,
  export, forced symbol or local import pointer names.

Series 7 (before that last change): 13.8 s against 34.3 s, 30 patched.
Series 8: 11.5 s against 28.7 s, 32 patched, every patched editor passing
the fixture. The six full links: the policy (three commits of 71-72
objects), an archive reselection, and two mbedtls members whose
directives or fixed bindings changed.

Blender 4.5 (Release, 20 commits from `67807e18`): 7.2 s against 27.2 s,
18 patched (0.16-0.20 s against 1.3 s full links). A version bump changes
the `.res` input, which no patch handled ("not an object or archive of the
last link"; Godot's bump too). A full link that built its resources from
`.res` files alone (no resource object, no embedded manifest) now records
them (`<cache>.pe-resources`); a patch builds the resources again and lays
the `<resources>` object out as a changed object's, its `.rsrc` sections
with a quarter more room (`cold_slot_of`) and sharing their freed gap
(`bald-pe-incr-gaps`). Blender's bump then fails on a version-string
literal another object still names.
Blender's next 40 commits: 8.9 s against 53.7 s, 39 patched (one commit of
96 objects declined by the policy).

Godot series 9 (all of the above, on main at 020d13dbc9): 12.1 s against
29.9 s, 31 patched, every patched editor passing the fixture. Step 15 (26
objects) is now declined by the learned per-input cost (a patch took
0.99 s against a 0.91 s fallback). Step 7, which patched in series 8,
refused "changes discarded COMDAT definitions" once step 6 (the version
bump) patched too: a patch compared an object's COMDATs with the full
link's record, never with what the last patch laid out. A patch now
records each object's `discarded_comdats` and `contents_comdats` as it
lays it out; steps 6 and 7 both patch.

### Remaining fallbacks (series 13, Godot; Blender's next 60 commits)

Godot 32/38 patched, Blender 56/60. Left as they are: the cost policy's
large commits, and one capacity warm-up after a fresh full link (the
reserve doubles). Looked into:

- A new weak alias over a name an archive member defines (Blender's
  `??_E` deleting destructors). lld-link and Bald let an earlier
  object's `.weak` alias win even when the member is loaded for another
  name, so the refusal stands; a new weak external changes the object's
  invariants digest anyway.
- Archive members an edit newly calls. Every MSVC and clang-cl object
  has `/DEFAULTLIB` directives, so none was order-independent and each
  such edit took the selection retry, which takes no new member. Now the
  dependency comparison tolerates new references to names the image
  lacks or that a loose object or an earlier member defines, and `pull`
  appends a member only where its load position has no effect. A new
  reference to a later member still takes the retry: it would load
  sooner, ahead of other members' COMDAT copies and initializers (as does
  a pulled member referring to one). Godot's mbedtls update (step 32)
  pulls such a member and still links in full.
- Godot's step 34 adds `/DEFAULTLIB:uuid.lib` to an object: a patch keeps
  only a digest of the old directives, so it cannot tell a library was
  dropped. Not taken on.

### Large patches, the first patch's reserve, and version strings (2026-12-11)

- A 26-object Godot patch spent 83-117 ms in the PDB's procedure
  reference patching and module symbol streams, one module at a time.
  `bald-pdb-incremental` now builds the changed modules' streams, reads
  their old modules and finds procedure references in parallel, then
  applies them in module order (`bald-pdb-globals`): about 20 ms. That
  patch now takes 0.80-0.92 s inside Bald, against about 1.0 s before.
  Layout (about 150 ms, serial) is what remains.
- Blender's first patch after a fresh full link ran out of `.text` reserve
  (moved contributions). The reserve is now a sixteenth of `.text`, not a
  thirty-second.
- Blender's version bump renames a version-string literal (`??_C@...`)
  that another object still uses: the old copy stands for the changed
  object's (`State::stand_ins`). A stand-in moves its copy's debug records
  to another module, so with a PDB such a patch refused. String literals
  have no CodeView records, so a patch whose stand-ins are all such
  literals (`pull::provide::literals_only`) now keeps them, in a cold
  object's freed gap (`keys::keeps_copy`). The bump `67807e18..d3cfa9fd`
  patches in 0.49 s, and the patched Blender reports its new version.
  A copy that comes to stand for another object's must also be that
  object's copy, relocated where the image has it
  (`bald_pe_incr_same_copy`): a COMDAT's copies can differ (one inlined
  what its own object defined, or names its own private data), and a full
  link lays out the provider's. A literal passes at the cost of reading
  its provider once.

### O3DE commit series (MultiplayerSample launcher, profile, 2026-12-11)

The O3DE capture is of Release 26.10; the 40 `development` commits from
`d694dde9` need a capture made at that base
(`bench-incremental-windows-apps.py --capture`), and the O3DE profile and
package cache (`USERPROFILE`, `LY_3RDPARTY_PATH`) for commits that
reconfigure. 26 of the 40 changed nothing the launcher links. Of the
other 14, 5 patched (0.27-0.50 s against 2.5-3.0 s full links); 2 were
declined by the policy (over 4 GiB of changed inputs).

- Five incremental links took 18-41 s before falling back: a unity
  object's first edit spent 14-15 s per attempt in `pe-replace-cold`. It
  compared each of its tens of thousands of section keys with every row of
  its ordered groups (RTTI's `.rdata$r`). Rows are found by hash now, and
  freed slots by binary search: 2.4 s.
- Five steps refused "initialized .data would lie in the zero-filled tail
  of .data": placement took a freed `.bss` gap (or old slot) past `.data`'s
  file bytes for a now-initialized section. Such places are skipped; the
  reserve, which has file bytes, takes it.
- OpenParticleSystem's commit then changed the CRT initializer tables,
  which replays every contributor to them: 750 objects, the CRT's guard
  support among them, which re-placing refused (`.00cfg`). An unchanged
  object that keeps its guard pointers' slot may be replayed now. But the
  750-object patch ran 27 s before the `.rdata` reserve ran out: the
  learned cost now counts replayed inputs (`bald-pe-incr-budget`), and the
  step declines at once (4.4 s against a 2.8 s full link, the rest being
  the selection retry).
- In an image whose `.CRT` is not merged into `.rdata` (MSVC's CRT merges
  it), reflowing the table cannot grow `.CRT`: not taken on.
- A replay's budget is now checked before the users are read: reading
  750 from their archives took 1.2 s of each such fallback.
- A callbacks reflow now keeps unchanged contributors out of the patch
  (`bald_pe_incr_ordered::moved`): their rows are laid out from the
  ordered proof and copied where the projection puts them, with their base
  relocations. That holds for any row that stays put and for a CRT table
  entry, a pointer, wherever it goes. The group holds every registry, so
  on O3DE every C++ object's RTTI (`.rdata$r`, `.rdata$T`, `.rtc$*`) is in
  it: a changed object's row of unchanged size keeps its slot (projecting
  it at its raw size had shifted every row after it), and a CRT entry
  keeps its slot when it shrinks, as the CRT skips null pointers. When a
  non-CRT row would still move, or a name in a moving row (the table's
  end marker), the patch replays those objects (or the name's users and
  definer) first. The records follow: the owner's slot or, for a cold
  owner, its runs cut to the tables' extents; the proof's rows, as an
  update of the same shape; the PDB's section contributions
  (`Replacing::moved`, one list per section). Every kept-out row is
  written back, moved or not: the reflow clears the whole extent (the
  first version zeroed unmoved entries; the fuzzer found it).
  On O3DE (main at 62b57e6568, after 31a905b68e, which made `.text$mn` a
  registry and every code edit a 647,268-row reflow, was reverted):
  OpenParticleSystem's commit `2bffdd5081` patches in 1.27 s (it took
  40.9 s before the cold fix and fell back after). `bea48c72a7` grows the
  8 MiB `.data$r` RTTI table past its extent, which a reflow moves whole:
  the `.data` reserve is too small. `53c2867a48` now gets past the table
  and refuses a COMDAT stand-in whose copy differs from its provider's.
  Matching kept-out rows by scanning took 401 s with 647,268 rows: they
  are found by hash.
- A reflow now leaves a table whose rows are all the ones it had (same
  owner, section, name, size and alignment) where the full link put them,
  and re-lays only the tables a changed object reshapes. It had re-sorted
  every table in the group by name, then owner. That is not a GNU link's
  order: its script keeps `.xdata`/`.pdata` in input order and sorts
  `.idata$N` by file name. A MinGW edit that added a `.data$` global
  re-sorted `.idata`, putting the dlltool library's head (pulled after the
  entries that name it) behind its entries. Its descriptor then pointed past
  the import lookup and address tables, and the program crashed at its first
  import. A re-laid table now sorts by name only if the full link laid it
  out in name order, and by input order otherwise. It declines if entries no
  changed object reshaped would change order. Found by a MinGW x64 edit loop
  run under Wine. Over its 300 edits, sorting by name with the guard
  declined 24 (GNU `.xdata`); with the full link's order, 256 patch.

Regression check of Godot (38 commits) and Blender (60) on this: Blender
57 patched (was 56). Godot's version bump `07e41850ef` linked in full:
routing cold given-up COMDATs to stand-ins (for literals) sent Godot's
`"stable"`, which a changed member still has, there too, and a stand-in
refuses a changed object's copy. A name a changed object defines goes the
plain way again (its copy takes it over); a kept literal's provider may
change and keep it, its copy being the image's by name.

Again with all of the above (main at 93cdbb7d36): the 15 linking steps
after the base take 28.6 s against 41.1 s of full links, 7 patched
(0.25-0.54 s, both mimalloc updates among them). The losers: three
commits whose CRT tables change replay 713-750 objects and decline after
3.7-4.4 s (the selection retry and the first attempt), and an AzFramework
member a full link may select differently (3.9 s), against 2.7 s.

## Degraded machines (i9, 32 CPUs, 2026-12-09)

Full links (`BALD_CACHE=0`, no jobserver) of Mold README captures, median of
3 alternating rounds, against Mold 3.0.0 (PGO), Wild 0.10.0 and LLD 23.
`dirty`: a writer keeps ~8 GB of dirty page cache during the link. `cold`:
inputs evicted (`bench-cold-inputs.py`'s method). `cpu`: one busy loop per
CPU. Slowdown is against each linker's own warm time.

| Clang debug | Bald | Mold | Wild | LLD |
|---|---|---|---|---|
| warm | 1.67 s | 2.14 s | 2.04 s | 5.31 s |
| cold inputs | x2.3 | x1.8 | x2.0 | x1.5 |
| dirty backlog | x1.1 | x1.3 | x1.1 | x1.2 |
| busy CPUs, before the fair share | x9.2 | x2.0 | x2.8 | x2.0 |

Godot debug and Firefox release were alike: Bald x9-11 on busy CPUs, the
others x2-4. The load gate (`bald-jobserver/src/load.rs`) gave a link only
the CPUs other runnable tasks left idle: one worker beside 32 busy threads.
Mold and Wild start their whole pool and get the scheduler's share. The gate
now never budgets below that share (`fair_share`): busy-CPU Clang debug
16.6 -> 4.2 s (Mold 6.2, Wild 6.1), Godot debug 5.1 -> 1.7 s (2.6, 2.5),
Firefox release 1.85 -> 1.2 s (Mold 1.1, Wild 0.8). Firefox still lost:
under load its gc and layout phases ran at 0.4-0.7 CPUs with 15 tokens held,
and every worker count (1 to 32) took 1.1-1.3 s. Its idle workers yielded
between searches, and each yield gave a busy loop the CPU for a whole time
slice. Workers now spin instead for a while after a yield is descheduled
(`third-party/rayon-core/BALD-PATCH.md`): busy-CPU Firefox release 1.18 ->
0.47 s (Wild 0.74), Godot debug 1.79 -> 1.21 s (Wild 1.74), Clang debug
3.90 -> 3.59 s (Wild 5.73), idle links neutral.

A short link (< 256 MiB, ripgrep debug, 32 ms idle) sized itself by idle
CPUs alone and ran on one worker beside busy CPUs: 0.26 s, Wild 0.27, LLD
0.19 (one Bald worker takes 129 ms idle against LLD's 205 ms on one thread;
LLD only degraded less). Once workers spin rather than yield, more help
(8 workers: 0.12 s), so a short link beside other programs' work also takes
the fair share: 0.11 s. Links of one build keep to the idle CPUs: each
registers in a per-user table (`bald_exiting::register_linking`), and one
that finds another live link sizes as before (32 concurrent ripgrep links:
0.52 s either way). Incremental relinks of
Bald's own debug build slow by x2-3 (patches 0.4 s, null links 0.33 s) and
full links by x4 under the same load.

On Windows (48-CPU EPYC 9254, 24 cores), measured 2026-12-10:

- **Idle links spun.** A pool as wide as the machine, beside the link's
  helpers, deschedules its own idle workers, so the spin above ran through
  most of every idle link and took the cores' second hardware threads from
  the work (twice the CPU: Clang release 27.9 against 14.0 CPU-s). There a
  descheduled yield now starts the spin only while other programs' busy
  time comes to a quarter of the CPUs (`rayon_core::others_busy`). Idle,
  against the spin: Clang release 0.71 -> 0.58 s, LLD 0.50 -> 0.37 s, Godot
  0.74 -> 0.68 s, Chrome 5.85 -> 5.55 s; Blender and CPython unchanged. A
  pool capped at 32 workers timed about the same, so worker count was not
  the cause.
- **Below-normal helpers starved.** Work beside the critical path (the
  GUID identity, the PDB type merge, the PDB's early-map faulting) runs below
  normal priority, which idle links need: at normal priority Clang took 8.6%
  longer and Chrome 5.1%. Windows runs no below-normal thread while normal
  ones keep every CPU busy, beyond a starvation boost every few seconds, and
  beside a busy loop per CPU Clang waited 34 s for its GUID identity (41 s
  in all; Godot 24 s). Threads are no longer lowered while other programs
  are busy, and a link about to wait on lowered work raises it to normal for
  the rest of the process (`bald_execution::raise_lowered_threads`): busy
  Clang 4.3 s, Godot 4.8 s. Raising at the wait alone left 8-9 s: helpers
  that started later lowered themselves again, and the PDB writers stalled
  4.9 s faulting pages that the early map's starved helpers had begun to.
- **Where Chrome's kernel time goes.** 56 of its ~160 CPU-s are kernel, 45 of
  them first-touch faults on mapped inputs (COFF parsing 9.4, CodeView type
  records 9.3, the GUID hash 8.5), about 6.2 million faults in all. Reading
  more inputs instead (the PDB-link floor lowered from 8 MiB to 1 MiB or 64
  KiB) cut faults to 5.0 and 4.1 million but took 6.06 and 6.84 s against
  5.42: copying through the file cache costs more than the faults. Keep 8
  MiB. The GUID hash's faults are not waste: with each object's digest taken
  from its name and length instead, Chrome linked in 5.72 s against 5.49 (8
  rounds). Worked out beside COMDAT, GC and ICF planning, it faults inputs in
  on spare threads ahead of the phases that read them.
  Touching every object's non-debug sections first, before that hash, only
  moved faults between phases (gc-targets -45 ms, icf-refine -115 ms,
  icf-base +60-140 ms; Chrome 5.55 s against 5.50, 10 rounds): the process
  faults at one rate, and Chrome faults about 25 GB of input, nearly all of
  it debug information the PDB must read. Phase fault counts are the whole
  process's: icf-base's 1.1 million are mostly that hash's, not ICF's.
- **Not adopted: large pages acquired ahead.** The local branch
  `large-page-ahead` has a helper acquire the magazines' next large pages
  above the allocator's top once a link has carved 256 MiB. Rebased onto
  c67a46b1e5 (2026-12-10, 200 GiB free and zeroed): Chrome's threads spent
  0.85 s acquiring large pages instead of 1.61 (23 GiB of 39.7 ahead), yet
  it linked in 5.538 s against 5.526 (10 rounds, identical DLLs); Clang,
  Godot, LLD, Blender and O3DE 0.984-1.010, noise. Acquisition is off the
  critical path already. As on 2026-12-09, keep it for a workload that
  shows a need.
- **Not adopted.** PDB writers 12 and 16 instead of 8 (Chrome 6.00 and 5.91 s
  against 5.92, noise). Writing the type streams (35% of Chrome's PDB) early
  would compete with the PDB prefault, which already faults at the process's
  limit from the type merge to the write.
- **Small serial pieces, measured 2026-12-10.** Resolving PDB object names
  in parallel and reading each member header once per load: Chrome 5.586 ->
  5.513 s (10 rounds; pe-comdat-info ~104 -> ~78 ms), apps unchanged. Not
  adopted: ICF folds written in parallel in placement (pe-section-layout
  188 -> 185 ms, Chrome 5.535 -> 5.575 s, noise; the serial loop is not
  where layout's time goes), and classifying `next_pe_default_library`'s
  inputs into one flat array (54 -> 45 ms over the whole link).
- **Without large pages, the cost is the kernel's, not the TLB's.** Clang
  links in 0.76 s without large pages against 0.56 (Godot 0.90 against
  0.69). Its process tree took 12.5 kernel CPU-s against 7.0 and the same
  user time (12.2 against 11.8), for 1.07 million more faults (1.89 million
  against 0.82): about 5 µs a fault, though one thread faults fresh memory
  at 14 GiB/s (0.27 µs a page) and 48 at 88 GiB/s on their own. In the
  link, fault handling took 10.2 kernel CPU-s against 4.5: working-set
  inserts (`MiAddWorkingSetEntries`) 3.6 against 1.6, page-table locks
  (`MiFastLockLeafPageTable` under `MiResolvePageTablePage`) 1.2 against
  0.2, and the input mappings' own faults slowed with them. Only 2.7 CPU-s
  are the fresh pages' own faults, 1.1 of them in Rayon collects. Dependent
  random reads over 4 GiB were 32% slower on 4 KiB pages on one thread,
  14% on 24, but the link's user time barely moved. Not adopted: starting
  the region on a 2 MiB boundary so that chunks own their page tables
  (0-2%, noise); `VirtualLock` to fault ranges in (3.8 GiB/s, one lock for
  every thread); `PrefetchVirtualMemory` (does not fault fresh memory in); a
  working-set minimum of 8 GiB (Clang 4.6%, Godot 2.5% faster; 1 GiB did
  nothing, and on a desktop 8 GiB would push other programs out). What
  remains is touching fewer fresh pages: Clang's link holds 4.8 GiB.
  Its commits (ETW `VirtualAlloc` stacks, `scripts/windows-cpu-stacks.md`'s
  tools) rise steadily to a 4.4 GiB peak at the end of the link and are not
  returned before exit, so little is freed to be reused: Linux's sharing and
  splitting of freed chunk-sized blocks, enabled on Windows, took as many
  large pages (Clang 4,874 MiB against 4,850) and timed within noise. Of the
  magazines' fresh chunks, the PDB takes about two thirds: each type source's
  parsed records, order and hashes about 960 MiB (`SourceBuffers`; a
  `Record` is 24 bytes), grouping entries and maps about 550 (`Entry` is 16
  bytes with padding, its hash a copy of the source's), module collection
  548 (relocated `.debug$S` copied into `Module`) and module streams 306
  (built in memory, then copied into the mapped PDB); member parsing takes
  200. At roughly 50 ms of Clang's link per GiB of fresh pages without large
  pages, each is a few percent at most. Grouping from one packed array per
  batch (b148712076) took Chrome from 42.3 to 39.5 GiB and Clang from 4.86
  to 4.37. Not adopted: a 16-byte `Record` (a pointer, a 16-bit length, and
  the namespace in the reference count's top bit, behind accessors) saved
  60 MiB of Clang's, 300 of Blender's and 54 of Chrome's, which links its
  types mostly from type servers, and timed within noise (Chrome 5.542 ->
  5.578 s); not worth a breaking change to a type ten crates use.
- **A default-library round resumes the selection walk.** lld-link mode
  replays its selection queue whenever a round adds libraries. Chrome's
  second round exists for `libvcruntime` and `libucrt`, which `libcmt`'s
  `initializers.obj` names; the entry point loads it, in the first fallback
  round. The walk keeps a checkpoint just before it parses the first member
  naming a library not read (`bald_pe_extract_queue::Checkpoint`), and the
  next round resumes there when its inputs agree. Chrome's second round
  fell from about 140 to 115 ms (Chrome 5.635 -> 5.598 s, 10 rounds); six
  other apps, 12 rounds each, were unchanged. Most of what remains is new
  work, the CRT members those libraries supply. A checkpoint at the end of
  the first stage instead never applied to Chrome, and copying the stage
  cost Clang 1.5-3.5%.
- **Under load the host's scheduler decides.** Windows Server's long fixed
  quanta (`Win32PrioritySeparation` 0x02) leave a woken worker waiting for a
  busy loop's whole quantum at every phase boundary: beside a busy loop per
  CPU Clang took 3.2-4.3 s (LLD 4.0-4.4). With desktop quanta (0x26) it took
  2.04 s (LLD 4.08, idle 0.57 and 2.53); 24 workers timed 1.79 s, within the
  noise of 1.1-2.6 s runs.

Two degraded-machine leads that were not lessons, measured 2026-12-10:

- **Cold inputs.** Bald slows more than Mold relative to its own warm time
  (Clang debug x2.3 against x1.8) only because its warm time is lower. Both
  read the same 17.6 GB; the drive gives 5.17 GB/s to 64 parallel readers,
  so 3.4 s is the floor. Bald links in 3.68 s (4.8 GB/s over the whole link,
  compute-only phases included), Mold in 3.92 s. Godot debug and Firefox
  release are as close to their floors. Nothing to adopt.
- **Short links under load.** LLD slows least relative to its own idle time
  (ripgrep debug x2.1) because its idle time is 91 ms against Bald's 33.
  With the fair share and the yield change, Bald is fastest there in absolute
  terms: busy CPUs 114 ms (LLD 189, Wild 290, Mold 509), with a dirty backlog
  too 123 ms (LLD 218). Cold, Wild leads by 5 ms (39 against 44) of a ~32 ms
  disk floor.

## stage-gc x16 against Wild: parked (2026-12-11)

Bald 72 ms against Wild's 61 ms (12 threads, CCD0). The gap is work, not idle
workers: Bald executes ~810 M more cycles (3.72 G against 2.91 G) with ~11 of 12
workers busy, which at 12 threads is the whole gap. x16 keeps ~1% of its input
(2.1 M sections, one live per file, reached as one 16,000-step chain), and Bald
does its per-section and per-relocation work over the whole input before GC:

- GC: edges for all 2 M relocations (every one a cross-file global call) and
  targets for every referenced global, ~+315 M cycles. Per relocation the
  precompute is already ~50 cycles, mostly the cold read; relocation checks are
  already deferred into it on GC links (one read, not two).
- Section classification before GC (the classify prepass), ~140 M cycles.
- Resolution of every name, ~+200 M cycles; the symbol-id rewrite (branch
  `rewrite/symbol-ids`) measured that a Wild-style producer costs what the
  walk costs, and that per-row consumers could save at most ~1-2 ms here.

Wild does the same work only for what its traversal reaches. Every lazy variant
measured so far loses on main: the lazy mark loses its overlap with resolution's
tail (x16 +2.8 ms, Zed +46..54); lazy targets overlapped with the tail moved x16
by ~0.5 ms each way. An adaptive policy (lazy where few member definitions are
referenced) could protect Zed but would not make x16 win. Not a lever, either:
startup (`bald --version` 1.45 ms against Wild's 2.58), the archive member scan
(~410 M cycles against Wild's ~490 reading symbols), merge-string validation
(31 M cycles, no measurable change), splitting the resolution walk's 16 shards
for 12 workers, and huge-page advice (x16 +3 ms without).

Landed on the way: back-to-back links no longer read an earlier link's
teardown as load (ad67069612; x16 back to back 131.6 -> 81.5 ms), no fresh
output preparation before GC for reservations up to 256 MiB (10dba8c746, x16
-3.5 ms), one-pass selection without growing lists (25f3afad2e, -1.2 ms), and
`Global` without its address (d95fdf248b, Zed -7.3 ms).

## Small inputs and arena faults on the EPYC (2026-12-11)

`w1` (2,000 objects of 1.5 KB in one directory) at one thread: Bald took
31 ms against Mold's 28; three quarters of its time is in the kernel
(SRSO mitigations make each syscall about 1 us). Mold opens, `statx`es,
reads and closes each file; Bald opens, reads a 4 KiB probe, reads again
to see end of file, and closes. Opening from the directory's descriptor
(`bald_input_io::dir_open`) took kernel instructions from 53 M to 44 M.
A short read is not taken as end of file: FUSE and 9p (WSL's drives) may
return one mid-file, and `fstat` instead of the second read costs the same.

Bald faults 3,300 pages there against Mold's 700-1,700 (where Mold saves
them was not investigated). Not kept:

| Candidate | Observation |
|---|---|
| `MADV_POPULATE_WRITE` on every small-page arena block | w1 faults 3,572 -> 1,590, but wall time 1.10-1.33x and rgd, rg, w6 1.14-1.35x: unused tails are zeroed and populate holds `mmap_lock` |
| Arena huge pages on x86-64 (`ARENA_HUGE_PAGES`) | w1, rgd, w6 0.99-1.03; mold-debug 0.95 at 4 threads, 1.02 at 24 |

Mold debug's output is written at ext4's page-dirtying rate (625 MB, about
200 ms at 24 threads); the write phase is most of the link at any width.

Later that night ("Read a stat'd input's length once"): at more than one thread the largest-first
schedule stats every input, so w1 made five calls per file against Mold's
four. The stat now resolves from the remembered directory and its length
ends the input's read (BALD_CACHE=0 --threads=4 0.93, default 0.98). With
the input cache on, the opened file is still `fstat`ed for its identity:
a path stat before the open cannot stand in for it. Of Bald's 3,250 faults
on w1 (Mold 1,740), 550 are before expansion, about 770 the inputs' bytes,
1,050 in resolution; 9% of a one-thread link's cycles were the memory
cgroup's LRU lock taken by those faults while other links ran.

## Process start and teardown of short links (EPYC, 2026-12-11)

A Firedancer unit-test link (`test_aes`, 242 inputs, ~10 ms) reached
`main` ~0.7 ms after `exec` and forked ~0.9 ms later (bpftrace, uprobes
on `main` and the clone). Loading libgcc_s and libm cost ~60 and ~80 us
of CPU before `main`; both are gone (static libgcc_eh via the build
script, libm only opened by cdsort and balanced partitioning). What is
left before `main` is glibc's own (libc's relocation, tunables, CPU
features, ~190 symbol bindings under `-z now`) and mimalloc's start.

Measured and not kept:

| Candidate | Observation |
|---|---|
| `#![no_main]` (skips std's `/proc/self/maps` read and alternate signal stacks) | `--version` 0.98 -> 0.90 ms task-clock, but test_aes links 1.006-1.03 parent wall, CPU 0.996 (40 pairs twice); and stack overflows become plain SIGSEGVs |
| A leaner cgroup quota read than `std::thread::available_parallelism` | 57 -> 42 us a call (opening cgroupfs files dominates; `openat` from a directory descriptor was slower); it runs once per link |
| Dropping the parent's unwritten RELRO pages while it waits | its `exit_mmap` is ~125 us, mostly fixed: 109 RELRO pages, 25 VMAs, page tables |

Sysfs files cost ~10 us each to read (kernfs opens): a short link read
23 on two pinned L3 domains (more unpinned: 41 on 96 CPUs) before the
cache-domain check and the per-core sibling reads were trimmed (10).

The child's `exit_mmap` is 1.3-1.5 ms per test_aes link (6.2k file and
2.2k anonymous pages in 171 VMAs; inputs, output and text). It runs after
the parent has exited, so it costs CPU and drained wall only; bpftrace's
per-VMA times there are misleading, as freed pages are batched and charged
to whichever VMA flushes the batch.

## Windows fresh full links on a host full of page cache (EPYC 9254, 2026-12-12)

The EPYC had 316 GB of its 382 GB on the standby list after a Chromium
build, 41 GB free. Large pages then come slowly and erratically: a Clang
link took 4.5 GB in 0.19 s or tripped the too-slow cutoff after 1.9 s,
chrome.dll's summed acquisition time reached 54-119 s before
50e858bd07 bounded it. A tripped link runs on small pages: O3DE 2.1 s
against 1.65 s, Clang 0.74 against 0.64. Sort A/B samples by whether
`--stats` reports "too slow" before comparing them, or the large-page
state decides the result.

Measuring on Windows:

- A WPR trace distorts what it records. Clang's traced link waited
  29 ms at `pe-sections` for the GUID hash and 0 ms untraced; O3DE's
  `pe-import-plan` took 47 ms traced (and tripped) and 21 ms untraced.
  Confirm a target in untraced `--stats` before working on it.
- The `xN cpus` column of `--stats` does not show a phase's width on
  Windows: `pe-pdb-streams` read x0.97 while a trace showed 16 threads
  busy in it.
- A harness that copies a fresh `bald.exe` before each sample times a
  first launch (an extra 300 ms here): keep each arm's binary at a fixed
  path. Arms at different paths write different PDBs (the linker module
  records its path), so compare images exactly and PDBs by size.
- `Copy-Item` keeps the source's modification time, so restoring a file
  that way leaves Cargo's fingerprint stale: touch it before rebuilding.

What paid:

| Change | Effect (paired wall ratios unless stated) |
|---|---|
| Size hints when the type merge ends, every 128 MiB of module streams, and after the index streams (673769f50f) | `pe-pdb-msf` Clang 53 -> 27 ms, O3DE 71 -> 44, Godot 44 -> 21; Clang 0.95 |
| Prefault the PDB after large pages tripped (5120345595) | Clang's write 114 -> 32 ms when tripped |
| ICF's reuse of GC definitions hashed in 256-ID chunks; placement's re-sort as a stable sort of (key, contribution) (fa363ac6b3) | Godot 0.916, O3DE -5% |
| PE pool route for any fan-in (eb667c3604) | Blender 0.863: beyond 128 inputs it had run on the ELF sizing's 12 workers |
| Compiler PDBs count towards the background merge pool (06de28a9eb) | O3DE -4% |
| Archive speculation without per-level barriers (c68eeeb335) | Blender 0.977 |
| Outputs written in 8 MiB pieces (595e6d0d07) | One 462 MB WriteFile took 314-682 ms, 1-16 MiB pieces 110-130; Clang 0.846, LLD 0.897 |
| Images of any size written beside the PDB (211dd69221) | chrome.dll ends 5-45 ms after its PDB instead of 117-158 |
| 16 bootstrap workers for links of over 128 inputs (debcc974e9) | uv 0.955 (its 545 inputs loaded 33 ms slower on 8), O3DE 0.981 |
| Type merge joined when the PDB takes the types, not when planning ends (0c5e1cec64) | uv 0.960 (its wait 109 -> 57 ms); others within noise |

Measured and not kept:

| Candidate | Observation |
|---|---|
| Positional WriteFile from 4-16 threads instead of the mapped PDB | 828 MB in 235-253 ms against 105-117 mapped; faulting the mapping ahead, then copying, takes 13 ms |
| Background merge pool sized from the CPUs, not the link's pool | Blender -3.7% before the route change, nothing after it |
| PE bootstrap pool at full width | Extraction unchanged; Blender 1.02 |
| GUID hash pool at half the CPUs | Nothing: its wait exists only under tracing |
| `BALD_THREADS=48` (all hardware threads) | Blender 982 ms against 925 at 24; small links 1.2-1.8x slower, losing their routes |
| Parallel first-use dedupe of import names | `pe-import-plan` unchanged untraced (21 ms on O3DE) |
| Parallel tail of `ArchiveNames::intern_all` and its batch | chrome.dll's interning 106 -> 97 ms of an 8 s link |
| Public-symbol plan of the PDB index built in parallel | 2.5-5 ms serially on Clang, Godot and O3DE, 8-13 ms in parallel; chrome.dll's 85 ms is its buffers' allocation |
| Background merge pool sized to the hardware threads the link's pool leaves idle | Clang's merge wait 34 -> 28 ms, links 0.99-1.01 |
| A huge large-page buffer committed as placeholder pieces in parallel | VirtualAlloc2 refuses MEM_LARGE_PAGES with MEM_REPLACE_PLACEHOLDER (error 87) |
| Full-width (24) bootstrap for links of over 128 inputs | uv 1.001, Blender 1.025 against 16 |
| Merge pool at a third or half of the link's pool, now that it is joined late | Blender 0.956-0.978, Clang 0.966, LLD 0.96-0.98, but uv 1.054-1.074: its merge stays on the critical path |
| GUID hash pool on the idle hardware threads | Clang's wait for it 25-70 -> 17-38 ms, links not clearly faster: it first-touches every input page |
| Parallel per-round loops of ICF refinement | Only 6-24 ms of Godot's, Blender's, O3DE's and Clang's refinement is in its 5-8 rounds |

O3DE's extraction (200 ms at about five CPUs) is one speculation round of
1,647 members, depth 33: about 1 CPU-second of parsing, bounded by its
268,000 page faults on mapped members rather than by the traversal.

## Windows developer edit loops (Ryzen 7700X, 2026-12-12)

Two captures stand for how developers link on Windows
(`scripts/prepare-windows-quick-apps.py --only ruff cmake-debug`): ruff
0.14.9's Cargo dev profile (946 inputs, 82 MB image, 526 MB PDB) and
CMake 3.31's MSVC Debug build (`/ZI` objects in static libraries, CMake's
`/debug /INCREMENTAL`). Fresh full links rank as elsewhere: ruff Bald
1.0 s, RAD 1.4, LLD 3.4, `link.exe` 4.2-5.1; CMake Debug Bald 0.38 s, RAD
0.60, LLD 1.35, `link.exe` 1.37. The edit loops did not:

| Finding | Fix |
|---|---|
| Every link of these, and of Clang and Godot, tripped "too slow" on large pages; `BALD_LARGE_PAGES=0` was 5-15% faster (Clang up to 45 s of thread time stalled in acquisition) | 50e858bd07: one request in flight, reuse and an ordinary run with prefault after the trip; quiet-host medians within 0.96-1.04 of before, stalls gone |
| The early-exit worker inherited rustc's pipes to cargo, so cargo waited for Bald's teardown: a ruff edit took 5.2 s with `/INCREMENTAL` (2.6 s without) | aa6c07144a: an explicit inherit list; 2.2 s either way |
| cargo's uplift hard link (`target/debug/ruff.exe`) made every patch decline | ba29cf8bc2: the uplift counts as a name a patch writes through |
| MSVC's `??_E` vector deleting destructor, a weak alias of a `??_G` whose COMDAT copy another member supplied, read as "an archive member defines" it: no re-placing patch of the CMake build | fde1ff4b78 |
| `place` scanned every ordered-table row per kept section: 49 s of a patch replaying 844 Debug objects | same commit: rows by key |

Still open:

- Cargo dev builds pass `/OPT:REF,NOICF`, which turns `/INCREMENTAL` off as
  in `link.exe`, so every ruff edit linked in full (2.49 s an edit). A
  Cargo binary's dev link then kept the incremental layout, and with it all
  unused code: 1.29 s an edit with rustc's own flags, back to back. Since
  2026-12-24 every link with `/OPT:REF,NOICF` patches, without unused code
  (see [Rust debug builds](native-relinks.md#rust-debug-builds)). Release
  builds (`/OPT:REF,ICF`) are as before.
- After a fresh `/INCREMENTAL` ruff link (1.0 s) the worker records the
  next patch's state for another 1.9 s (3.3-3.5 s before 5d796f62f0, whose
  boundary shapes keyed one section at a time); a link started meanwhile,
  as in a fast edit loop, declines with "no link has recorded the PE side
  outputs, or one is still recording them" (until 2026-12-25 "PE side
  outputs changed or proof unavailable", which an output's first link also
  said). Patches themselves take 0.10-0.15 s against a 1.0-1.1 s full link.
  Waiting for the worker is no clear gain: on Linux, from 1 to 25 MB of
  image, the worker ran 18-780 ms after a full link of 32-890 ms, so
  waiting from its start and then patching took as long as a full link or
  longer. Only outputs of 32 MiB or more are waited for
  (`bald-teardown-marker`), and none on Windows.
- Check that a patched image runs, not just that `patch-link` appears:
  31a905b68e's suffix-group reflow made every ruff patch crash at start
  (reverted in 62b57e6568; `D:ald-logs91
uff-patch-check.ps1` on
  CHERRY-WIN reproduces it).
- That worker keeps the compiler PDBs mapped
  (`bald-pe-driver-finish` maps them for the input cache's note), so a
  compile started at once fails with cl's C1041 (0.65 s window on CMake).
- CMake Debug patched no edit, first on the `??_E` alias above, then
  because 31a905b68e made non-COMDAT code (`.text$x`, `.text$yd`) a
  registry, so a callbacks reflow moved those rows and replayed 842 of 845
  objects (28-46 s). With both gone (fde1ff4b78, 62b57e6568) every edit
  kind patches in about 69 ms, and CMake's whole link step (`cmake -E
  vs_link_exe`, manifest included) takes 98 ms against 485-511 ms with
  `link.exe /INCREMENTAL`; the patched `cmake.exe` runs.
- Fast loops: since 5d796f62f0 the record after a ruff link ends within
  rustc's next compile, so back-to-back edits patch too (1.27-1.30 s an
  edit with no pause between them).

- rust-analyzer (271bcc0, rustc 1.100, cargo's newer build directory)
  patched no edit until d82f8f9b38: rustc writes crates' Natvis files to
  a new temporary directory each link (the arguments and the noted inputs
  changed every time), petgraph's zero-sized `DUMMY` static was taken for
  a private boundary of unknown placement in `.rdata`, and cargo 1.100
  uplifts from `build/<package>/<hash>/out` under the binary's hyphenated
  name. Since, edits patch from the second on: 2.4 s an edit against
  3.2 s, the patch 94 ms, every patched binary parsing correctly. The
  first edit after a fresh link still links in full: the edited crate's
  rlib changed members, and its selection retry declines.

Measuring here: other sessions run builds and test suites on this host;
link at `HIGH_PRIORITY_CLASS` with interleaved arms and paired ratios, and
find a profiled process by its ID (`BaldStacks.ThreadTime`), not by name.

Single huge large-page allocations: chrome.dll's PDB index stream and
hash buffers (hundreds of MB, allocated on the main thread) stalled the
link on one CPU for 100-400 ms while Windows gathered and zeroed large
pages, and up to 3.5 s in a run whose acquisition had slowed without
tripping. b2015566ed gives such buffers ordinary pages when the process's
acquisition rate predicts a slow request. With large pages on, links
also free most of their big large-page buffers and acquire fresh ones:
O3DE freed 5.9 of 7.3 GB, Blender 1.7 of 2.5, Clang 0.6 of 1.1.

The night's net effect, 341f27ffe4 against b2015566ed (both sessions'
changes), 10 alternating rounds each with large pages not tripped (O3DE
2 of 20 samples tripped), paired wall ratios: Blender 0.771, Clang
0.797, LLD 0.801, O3DE 0.886, Godot 0.902, DuckDB 0.964, CMake 0.969,
zstd 0.972, CPython 0.983, SQLite 0.985, ripgrep 0.997, curl 1.012, uv
1.015 [0.964, 1.067]. Every output was byte-identical except curl's
CodeView GUID, which an upstream commit between them changed. Whole
build link sets (`bench-windows-link-sets.py`, 4 rounds): CPython
0.994/1.010/0.950 and uv 0.992/0.994/0.991 at J=1/8/48, with 2-11% less
CPU for uv. uv's link now waits 35 ms longer for its type merge and
loads 23 ms longer than on the 32-worker ELF-sized pool it had before
the PE route; a merge pool on the idle hardware threads did not shorten
the wait.

### Cargo test binaries: kept on full links

Out of date since 2026-12-24: the exception for `CARGO_BIN_NAME` is gone, and
test binaries patch as all links with `/OPT:REF,NOICF` do. Their first link
now is a plain one that prepares nothing, so a build from scratch no longer
pays for the layout, which was the bar that failed. The relinks after it do.

`cargo test` binaries keep rustc's full links: the dev-link exception needs
`CARGO_BIN_NAME`, which Cargo sets only for binaries and examples (and for a
binary target's own unit tests, which therefore take the layout too). An
experimental build of 28b76aeb6a also gave the layout to Cargo executables
without it (not build scripts or DLLs). It was measured on ruff 0.14.9's
whole workspace: `cargo test --workspace`, 87 test executables. The bars,
set beforehand, were: scratch builds under 5% slower, rebuilds after an edit
faster, caches modest, and an identical test suite. Two failed:

| ruff workspace tests | Full links (baseline) | Layout for tests |
|---|---:|---:|
| Relink all 87 from scratch, wall (3 rounds) | 24.2-29.3 s | 30.9-44.3 s |
| Same, summed link time | 150-162 s | 228-312 s |
| Edit `ruff_python_ast` (68 relinks), warm wall | 27.3-33.6 s | 17.5-20.1 s once patching |
| Same, summed link time | 97-132 s | 26-40 s |
| Executables, PDBs and caches, hard links counted once | 13.7 GB | 20.5 GB |
| `cargo test --workspace` | 5986 passed, 4 failed | identical, from 38 of 68 patched |

Of those two builds' other 60 links, 23 were null links, 26 full under the
performance policy, and the rest full without a stated decline. Rebuilds were about 40% faster once patching. Every full
relink cost 30-60% more: the first build, and the first build after anything
that forces full links. The target directory also grew by half (images
1.5 to 2.9 GB, PDBs 10.5 to 13.2 GB, cache state 0.26 to 2.9 GB). macOS
measured the layout 21% slower over 351 test binaries
(`bald_args_incremental::finish`); Windows patches save more because its full
links write PDBs.

There is no opt-in yet. `BALD_INCREMENTAL=1` does not override rustc's
explicit `/OPT:REF` (0 of 68 patched), as `/INCREMENTAL` would not in
`link.exe`. Only `-C link-arg=/INCREMENTAL -C link-arg=/OPT:NOREF`
in `RUSTFLAGS` turns the layout on, and that applies to every target.

Harness pitfalls: Bald's worker keeps writing a link's cache after the link
returns, so a script must wait for it before deleting caches or timing the
next build. Recopying the linker binary invalidates every cache. Concurrent
wrapper processes appending to one log must write each record in one call.
Cross-linker edit-loop numbers are in
[BENCHMARKS](BENCHMARKS.md#pecoff-windows).

### Links inside a busy Cargo build: Bald trails LLD

Bald 9227c91d48 linked ruff 0.14.9's 87 workspace test executables with
`cargo test --workspace --no-run` after their executables, PDBs and caches
were deleted (Cargo recompiles 42 test crates, then links all 87). At
`-j 16`, the links overlap rustc. Medians of 3 rounds; link.exe 2 rounds;
every link exited 0:

| 87 test links | Build wall, `-j 16` | Machine CPU | Summed link time | Summed link time, `-j 1` |
|---|---:|---:|---:|---:|
| Bald (follows the jobserver) | 21.3 s | 270 s | 146 s | 43.4 s |
| Bald, jobserver hidden | 22.7 s | 267 s | 60 s | **15.4 s** |
| LLD 22.1.8 | **18.5 s** | **218 s** | 119 s | 49.0 s |
| RAD 0.9.28-alpha | 23.5 s | 300 s | 81 s | 24.7 s |
| `link.exe` 14.52 | 23.0-23.3 s | | 164-168 s | 65.5 s |

- **The jobserver.** A short link (under 256 MiB of inputs) sizes its pools
  once, from the tokens it can take as it starts. With `-j 1`, or `-j 16`
  while rustc holds the tokens, that is one worker: 43.4 s against 15.4 s
  with the jobserver hidden. Hiding it does not help the busy build (22.7 s;
  `--threads=4` 21.6 s, `--threads=2` 22.1 s): the links finish sooner but
  take CPU from rustc.
- **Extra CPU, not lost time.** Bald's builds burn about 50 s more CPU than
  LLD's. ETW samples of one build each put it in two places. First, Bald's
  own processes: 186.7 s against LLD's 170.8. About 18 s of that is the
  forked worker after release, outside the job of the rustc that started it
  (`--no-fork` brings it back in). Second, rustc: 68.5 s beside Bald against
  48.8 s beside LLD, for the same 42 crates. At `-j 1`, where the two do not
  overlap, rustc costs the same with either (27.9 and 26.9 s). Per crate the
  extra is broad (median 1.36x), and it is mostly user-mode time, so this is
  interference, not extra work.
- **What changes it.** `BALD_LARGE_PAGES=0` with `BALD_INTERNAL_PREFAULT=0`
  cut rustc's own CPU from about 72 to 65 s (LLD: 47). `BALD_CACHE=0` cut
  machine CPU by 24 s. Only the 8 executables built from binary targets
  (ruff's binaries and their unit tests) had caches; library test
  executables had none, and turning the cache off also drops those 8 links'
  patching layout. All three together reached 20.1-21.1 s and 240 s of CPU,
  but made the quiet run 13% slower (48.9 s): large pages pay there.
  Nothing tried reached LLD's wall time. The rest of rustc's slowdown is
  unexplained; no priority, timer-resolution or working-set calls are involved.

On a quiet machine Bald stays ahead. rust-analyzer 271bcc0's `dev-rel`
profile (release, full debug information, no LTO) captured with
`-C save-temps`: its final link (1.77 GB of inputs, `/OPT:REF,ICF`,
`/DEBUG`) replayed cold 5 times per linker, every output ran. Medians:
Bald 0.572 s, RAD 0.864, LLD 1.567, `link.exe` 2.276. PDBs: 560, 531, 555
and 501 MB.

**Stalled phases.** Some phases run at under 0.2 CPUs for hundreds of
milliseconds (first phase `pe-relink-probe`, which counts from process
start, up to 4.4 s). One patch took 10.0 s on 0.98 s of CPU. Stalls cluster
in the first builds after a scratch rebuild has written 12-16 GB of
executables and PDBs. With the layout given to test executables:
- 15 and 60 stalled phases in the first two builds, 0-8 afterwards.
- Turning off the below-normal priority of the early-map and writer helpers
  did not reduce them.
- Waiting 40 s after the rebuild cut them from 27 to 5 in one pair, but only
  from 26 to 20 in another.
- Build wall time did not change: the stalls overlap compilation.
Likely disk write-back, but not proven.

**The patch cost policy.** In the same layout experiment the policy refused
154 of about 1,500 patches ("a full link is predicted faster than a patch of
N changed inputs"). Those full links took a median 0.86 s; patches took 0.51.
The model keeps a single full-link sample and averages each patch's fixed
cost, so stalled patches raise it: `ruff_python_index` recorded a 922 ms
patch base against a 1,016 ms full link. By default only the executables
built from binary targets patch, and ruff's patched at every edit.

A base average that falls fast and rises slowly (an eighth of the way up,
half of the way down) was worse. With the layout on test executables, from a
scratch rebuild then 10 edits of `ruff_python_ast`, two runs each:
- Refusals: 18 and 9, against 9 and 5 for the current running average.
- Both models refused only 1-2 of about 68 links per edit, the same ones
  every time.
A refused patch is never timed, so its estimate cannot recover; how the
average weighs new samples does not reach that.

**What slows rustc beside Bald.** Bald 73f8e2f9e6, same busy rebuild.
- **Clock and cycles.** rustc's own process (`QueryProcessCycleTime`) ran at
  about 4.5 GHz beside either linker, but needed 268-296 G cycles beside Bald
  and 200-209 G beside LLD (quiet: 121 and 115 G).
- **Counter samples.** WPR with `TotalCycles`, `InstructionRetired`,
  `DcacheMisses` and `CacheMisses`, 2 builds each:

| | rustc beside Bald | rustc beside LLD | Bald | LLD |
|---|---:|---:|---:|---:|
| Instructions | 190 G | 190 G | 670 G | 1,008 G |
| Instructions per cycle | 0.55 | 0.81 | 0.70 | 1.22 |
| Cache misses per 1,000 instructions | 9.1 | 8.2 | 5.2 | 2.6 |
| L1 data misses per 1,000 instructions | 18.0 | 17.9 | 17.6 | 6.4 |

rustc does the same work and misses about as often; each of its misses
costs more. Bald runs a third fewer instructions than LLD but misses 38% more
in total (3.5 G against 2.6 G): it is the memory traffic, not cache eviction,
that slows its neighbours.

- **Where Bald's misses come from.** Counter samples with stacks: PDB
  writing about 23% of cache misses (type merge 14.5%, the PDB index 12.6%),
  `memcmp` and `memcpy` about 10% each, xxHash3 8%, page faults 10.5%, input
  loading and extraction about 15%. `memcpy` is 19% of Bald's L1 data misses.
- **Two specific sites.**
  - A quarter of those `memcpy` misses come from vectors regrowing through the
    bump allocator, which grows only a thread's latest block in place. The
    largest is `bald_pdb_symbols`' parallel runs, which start empty.
    Presizing each run from its input bytes changed L1 data misses by -1%
    and build wall within noise (3 rounds), so it was not kept.
  - `memcmp` is 44% in `bald_pdb_index::first_occurrences`, the exact check
    behind deduplicating global records by hash; it is inherent.
- **No single cause.** Turning off large pages and prefaulting for short
  links in busy builds did not shorten them either (22.3 against 21.7 s).
  Closing the gap means less memory traffic across PDB generation.

**Bald's own cost, link by link.** All 87 test links captured (rustc
`-C save-temps`, response files kept) and replayed quietly, each through a
job object that waits for the forked worker. Totals:

| 87 test links, quiet | Wall | CPU | Page faults |
|---|---:|---:|---:|
| Bald 73f8e2f9e6 | 33 s | 199 s | 14.3 M |
| Bald, `--threads=1` | 84 s | 86 s | 14.2 M |
| LLD 22.1.8 | 58 s | 161 s | 23.0 M |

- **Parallel overhead.** One-thread Bald does the work for about half of
  LLD's CPU. Its default parallelism costs 2.3 times the cycles for a 2.3
  times faster link. `ruff_python_semantic` (401 MB of inputs), per link,
  sampled:
  - Bald: 3.9 G cycles, 3.5 G instructions, 63 M L1 data misses, 19 M cache
    misses.
  - One-thread Bald: 1.7 G cycles, 3.0 G instructions, 43 M and 11 M.
  - LLD: 3.6 G cycles, 5.3 G instructions, 34 M and 13 M.
- **Contention.** Busy or quiet, one-thread Bald runs the same instructions
  (673 G against 695 G over the 87 links), but busy it takes 2.3 times the
  cycles: 1,040 G against 456 G, instructions per cycle 1.52 down to 0.65.
  LLD's fell from about 1.5 to 1.22. Bald's code has more than twice LLD's
  L1 data misses per instruction (14 against 6), which makes it the more
  latency-bound beside other work. At `-j 8` rustc still took 31% more
  cycles beside Bald (`-j 16`: 38%), so SMT siblings are part of it but not
  all.
- **Large pages track peak commit; they are not churn.**
  `ruff_python_semantic` took 448 MiB of large pages for a 433 MiB peak.
  Letting the large-buffer reuse cache keep large-page buffers too cut 87
  quiet links' large pages from 100.2 to 92.7 GiB and CPU from 206 to 200 s.
- **Peak memory.** Bald's peak commit is 1.5-2.2 times LLD's: 433 against
  288 MiB for `ruff_python_semantic`, 1,889 against 862 MiB for `ty_test`.
  Per phase, `ty_test` on one thread (private commit):
  - `pe-pdb-collect-modules` +390 MB: each object's relocated `.debug$S`,
    split into per-subsection vectors.
  - `pe-pdb-modules` +399 MB: the module streams. The collected inputs are
    released as each stream is built, but their memory is not reused (other
    size classes), so the streams take fresh pages.
  - Archive extraction +199 MB, type merge +187 MB, global records and scan
    +214 MB.
  The symbols are copied four times: the section into a scratch buffer to
  relocate it, then into the per-subsection vectors, then into the module
  stream, then into the PDB.
- **The best setting is not enough.** One thread, ordinary pages and no
  prefault in the busy build, 5 rounds:
  - Bald 21.96 s median (21.54-22.64), 271 s machine CPU, rustc 291 G cycles.
  - That setting: 21.38 s (20.96-21.87), 255 s, 243 G.
  - LLD: 18.36 s, 218 s, 207 G.
  The remaining wall gap is about the extra CPU spread over 16 threads, so
  only less work per link, and fewer misses per instruction, closes it.

**Lean links in a saturated build.** `bald_jobserver::JobSlots::join_build`
on Windows now reads the build's semaphore as the link joins it, without
taking a token. When none is free and the job limit is at least the link's
allowed CPUs, the link takes ordinary pages for the rest of its large-page
requests, as once large pages prove too slow, so freed large buffers are
reused too (`bald_alloc_pages::prefer_ordinary_pages`). It starts no
prefault helper, and a short link (under 256 MiB of inputs) keeps one
worker. `--stats` says `jobserver: 16 jobs, none free at start: ordinary
pages`.
- Busy build (ruff's 87 test links, `-j 16`), 8 paired rounds against the
  same commit: 20.69 s median against 21.84. Every round was faster (ratios
  0.879-0.997, median 0.954). Machine CPU was 253-263 s against 264-282, and
  rustc 274 against 295 G cycles. 677 of 696 links went lean.
- `-j 1`: no free token ever, but the machine is mostly idle. Without the
  job-limit condition the build was 8.5% slower (82.4-83.1 s against
  75.9-76.3); with it no link goes lean. Cargo's semaphore maximum is the
  `-j` value (16 for `-j 16`).
- ruff's dev edit loop: its links hold 15 tokens, so none goes lean, and each
  edit patched in about 96 ms. Only build scripts and proc macros linked
  during the initial full build did.
- The earlier variant that also set `BALD_CACHE=0` cut the busy build 7%,
  but turning off the cache also drops the patching layout of the build's
  binaries. Part of the remaining gap is that cache's background work.

**Memory contention is what Bald suffers from (Bald 1cb5850632, LLD
22.1.8).** In the busy build Bald's links lose their quiet advantage: one
thread does the 87 test links in 85 s of CPU against LLD's 159 quiet, but
busy their links cost about the same, as Bald's instructions per cycle fall
57% to LLD's 19%. A controlled test isolates why: one captured link, both
linkers on one thread (`--threads=1`, `/threads:1`), beside 15 threads of one
kind of load on the 16 hardware threads, so nothing waits for a CPU.
Medians of 5 (scripts on the host: `contention.py`, `loadgen`):

| Slowdown beside 15 threads of | arithmetic | random reads in 256 KiB | random reads in 256 MiB | 64 MiB copies | page faults |
|---|---:|---:|---:|---:|---:|
| `ruff_python_semantic`, Bald (0.269 s alone) | 1.31x | 1.39x | 2.43x | 17.9x | 4.11x |
| same, LLD (0.514 s alone) | 1.25x | 1.34x | 1.63x | 8.65x | 3.68x |
| `ty_test`, Bald (1.546 s alone) | 1.26x | 1.35x | 2.37x | 16.7x | 4.25x |
| same, LLD (2.784 s alone) | 1.26x | 1.36x | 1.68x | 8.98x | 3.76x |

- Sharing a core costs both linkers the same, as the 8-CPU test found.
- Memory latency and bandwidth cost Bald about twice what they cost LLD:
  under saturated bandwidth the two finish within 10% of each other
  (`ty_test` 25.9 s against 25.0).
- Every phase slows (9-24x under the copies). By time, PDB type merging
  leads (`ty_test` 460 ms to 9.6 s), then global records (116 ms to 2.6 s),
  the MSF write, module collection and streams, and section GC.
- Bald's lookups chain dependent misses. A type-table probe goes through
  `heads` to the `next` chain, then the record offsets, then the record
  bytes. Each must arrive before the next starts, so slower memory multiplies
  them. Copies, being sequential, are cheap, which is why removing them did
  not help. Fewer dependent misses per lookup, and more in flight at once,
  is the direction.

**Type-table slots (`bald-hash-slots`).** The deduplicating type table
(`bald-codeview-types` `Table`) now probes an open-addressing array whose
slots hold the full 64-bit hash, the record index and its byte offset, so a
probe reads one slot and, only where the hash matches, the record: about two
dependent misses where the chain-head map, `next` chain and offset table took
four. The same harness, one thread, current main against the change, medians
of 7 in alternating order:

| Link, load | wall | `pe-pdb-types` |
|---|---:|---:|
| `ruff_python_semantic`, none / 256 MiB reads / copies | -1.5% / -2.6% / -6.9% | -4% / -20% / -27% |
| `ty_test`, none / 256 MiB reads / copies | +1.6% (noise: fastest 1.515 s against 1.532) / -13.8% / -8.8% | -5% / -32% / -27% |

Outputs are byte-identical on the 87 captured test links and the CMake
capture. Global records (the next-largest phase under load) and the parallel
merge (`bald-pdb-type-parallel`'s own tables) are untouched and are the next
candidates.

In the busy `cargo test` build (4 alternating rounds, `-j 16`) the change is
invisible: there the links take merged types from the cache, so type merging
totals 0.69 s a build (0.59 s with the slots) of 136 s of link time, and
wall (21.3 s against 21.5) and link CPU (162.5 s against 164.9) differ by
noise in phases it does not touch. Per build, that link time goes to global
records (16 s), archive extraction (13 s), module collection (10 s), module
streams (8 s) and the archive index (7-8 s): global records are where a busy
build would gain.

**Global-record deduplication prefetches.** New phase marks split
`pe-pdb-global-records`: `pe-pdb-global-dedup` (`first_occurrences`) is
most of it, `ty_test` 97 ms alone and 2.1 s beside the copies. Each
candidate read its entry, a hash-table slot and the bytes of the record
there, at scattered addresses, one after another. Inline slots alone (hash,
owner and bytes in the slot, table sized per shard so it never regrows) cut
it only 0-15%. Prefetching in the shard walk did the rest: 16 candidates
ahead the entry, 8 ahead its home slot and its bytes, 4 ahead the bytes of
the record already in that slot. Medians of 7, one thread, against the
same tree without the change:

| Link, load | wall | `pe-pdb-global-dedup` |
|---|---:|---:|
| `ruff_python_semantic`, none / 256 MiB reads / copies | -1.1% / -4.6% / -2.8% | -22% / -43% / -32% |
| `ty_test`, none / 256 MiB reads / copies | -0.6% / -2.6% / -5.2% | -37% / -34% / -31% |

Unlike the type merge, the walk knows its next candidates, so the misses
can overlap. The serial type merge cannot look ahead as simply: a record's
hash depends on its remapped references, which can name the records just
before it.

Sampled under the copies afterwards (`ty_test` and `ruff_python_semantic`,
one thread), the type merge still leads: `bald_codeview_types::target`
8.8% of cycles, `merge_from` 6.1%, `merge_one` 2%, the table 2%; then
`memcpy` 8.4%, page faults about 5%, `memcmp` 4.3%, xxhash3 3.7%. Each
reference `target` follows reads the target's `Record`, its bytes (the
precompiled-end check) and its merge state. Checking precompiled ends only
for targets about to be visited, and prefetching all of a record's
targets when the search first reaches it, did nothing (type merging -3%
loaded, +3% alone, medians of 7): the search needs the first target at
once, so the prefetches have no time to land. Overlapping these misses
needs a merge that works on several records at a time.

**The busy test build, profiled whole (2026-12-13).** A trace of one scratch
`cargo test` build of ruff (`-j 16`, 87 links) gives Bald 3x rustc's own
cycles. The profile is flat: `memcpy` 8% (module streams, the parallel type
merge, debug sections, the global index, the MSF write: 10.5 GB of PDBs a
build), page faults 14% inclusive and spread thin, `memcmp` 5% (two fifths
global-record dedup), xxhash3 9% inclusive, process teardown 5%. The
parallel type merge (`bald_pdb_type_parallel`, its own thread beside the
link's phases, so absent from their times) is 15% inclusive. Two tries
found nothing:

- Its grouping pass on a table like the dedup's (hash and rank in the
  slot, sized per shard up front, prefetched): link CPU 164.2 s against
  159.8, wall 21.0 against 21.3 s (medians of 5). The larger table's fresh
  pages cost what its misses saved.
- Input fingerprints, the obvious part of the xxhash3: a scratch binary
  that hashed only each input's first 256 bytes changed nothing (wall 21.3
  against 21.2 s, link CPU 162.2 against 158.8, medians of 4). Most of the
  hashing is elsewhere (output digests and the like).

So sharing input digests between links (`bald-input-shared-digests`,
Linux-only) stays off Windows. Measured, it has nothing to win here.
Windows timestamps do not see writes through a mapping (see
[compatibility](compatibility.md#incremental-layout)), so a shared store
would serve one stale digest to every link of every later build. It would
also need a handle per input for file IDs and `ChangeTime`, which the
path-only note check exists to avoid.

**Lean links starved their lowered helpers (2026-12-13).** Measured again
against LLD, ruff's test-edit loop had gone from a tie (25.06 s against
25.42) to 37.9 s against 25.8, with the binary behind the tie as slow, so
the host had changed. Two causes:

- D: had 16 GB free of 894 and wrote at 0.58 GB/s, against 1.06 for the
  same SSD model on C:, and a build writes over 10 GB (Bald 3.4 GB more
  than LLD: larger PDBs and the cache). With the build tree on C: an edit
  took 33.0 s. Benchmark on a volume with room.
- Lean links (the build saturated at their start) stalled: whole seconds
  at no CPU, 24 s of their 123 s against 0.4 s of 52 s for the other links.
  Hiding the jobserver removed the stalls (33.8 -> 29.5 s an edit). The
  type merge's, the GUID's and the early map's helpers run below normal
  priority to take idle CPUs; a saturated build has none, so they waited
  for the scheduler's starvation boost while the link waited on them.
  Lean links now leave helpers at normal priority: an edit 35.1 -> 29.9 s
  (stalls 19.6 -> 2.1 s), a scratch build 22.0 -> 21.3 s (medians of 6
  and 4; LLD 26.1 and 19.2).

Bald still trails LLD here, by 15% an edit and 11% a scratch build, and
with equal link CPU the machine does 32 s more work beside Bald's links
than LLD's (249 s against 217 a scratch build): rustc's own CPU rises
beside Bald.

**Bald slows its neighbours through the shared cache (2026-12-13).** Traced
(one scratch build each), rustc retired the same instructions beside both
linkers but took 42% more cycles beside Bald, its own L1 and last-level
misses up only 3% and 13%: each miss cost more. Bald's links took 1.8x
LLD's L1 data misses and 1.4x its last-level ones (IPC 0.75 against 1.23),
and the System process 2.3x the cycles. What it is not (scratch builds,
medians of 4-5, rustc G cycles; Bald 279, LLD 207):

- Bandwidth from Bald's width: one thread per link, 276.
- The cache's writes: `BALD_CACHE=0`, 271.
- The PDB's final copy into its mapping with streaming stores
  (`copy_nontemporal`, not landed): 273.5, wall unchanged.

A rustc compile pinned to CPU 0 beside a one-thread link loop (`ty_test`)
pinned to its SMT sibling slowed alike (Bald +39%, LLD +36%), but pinned
to another core Bald's slowed it 6.8% and LLD's 2.6%: what Bald costs
others is in the cache all cores share, and about seven link threads run
at once in this build. Peak commit of one link, the whole process tree,
no cache: `ty_test` 1597 MiB one thread, 1896 all (LLD 710 and 858);
`ruff_python_semantic` 311 and 447 (LLD 182 and 292). Bald touches about
twice LLD's memory for the same link.

Footprint is not the lever after all. The process's commit by phase
(`ty_test`, one thread, 1594 MiB peak) grows through the PDB without
falling: module collection +372 MiB, merged types +172, module streams
+384, global records +200. With the system allocator in place of
`bald-bumpalloc` the peak was 1090 MiB (the rest is freed memory the
allocator keeps but cannot reuse for other sizes) and the link 26% slower,
yet rustc took 277 G cycles in the busy build against 284: a third less
memory a link, 2.5% fewer neighbour cycles.

What does explain it, from a trace with context switches (`BaldCpu.Sibling`
on the host: what ran on each rustc sample's SMT sibling, and on how many
other CPUs the linker ran): rustc's IPC is lower beside Bald in every state.
0.61 against 0.81 overall, 1.02 against 1.24 with its sibling idle, 0.53
against 0.74 beside a linker thread, and it falls with the linker threads
running elsewhere (none: 1.14 against 1.22; six or more: 0.53 against 0.73).
Co-running differs less (a linker on the sibling for 56% of rustc's cycles
against 50%). rustc's misses per instruction rise 11%; each costs more.
Bald's links make 43% more last-level misses than LLD's (3.8 G against
2.6 G a build, ~70 GB more traffic): memory queueing, not cache capacity
or core sharing, and spread over the link. Removing pieces of it moved
rustc a few percent each, wall within noise: no input hashing 276 -> 276 G,
the type grouping's slot table 281 -> 274, streaming stores for the PDB's
copy 284 -> 275. Closing the gap means Bald moving about as many bytes
through memory as LLD for a link, not one fix.

Most of it is the PDB's. With `/DEBUG:NONE` appended to every link (scratch
builds, medians of 4) Bald took 12.1 s against LLD's 11.8 and rustc 210 G
cycles against 185; with PDBs 21.7 s against 19.0 and 281 G against 212.
Bald's PDB work costs less CPU than LLD's (about 112 s a build against 129)
but more of everyone else's. Its byte-exact checks of duplicates (each
duplicate type record remapped and compared, each global record compared
with its owner, the serial table's `holds`) are not the cause: a scratch
binary trusting the 64-bit fingerprints instead took Bald's link CPU 155 ->
139 s but rustc only 287.5 -> 272 G, wall 21.1 -> 21.0 s (medians of 5).
They stay: the exactness is worth more than 11% of Bald's PDB CPU.

**Correction: the edit loop is a tie, and shared cores are not the cause.**
The comparison below (Bald 26.62 s against LLD's 25.45) came from one run in
one block order. Two runs in opposite orders, 12 kept edits each, Bald
1cb5850632:
- Bald 25.06 s median (24.11-28.10), LLD 25.42 (24.67-25.79).
- Bald with its jobserver hidden 26.91 (25.97-29.97): throttling is not
  what holds it back.
Edit builds vary by about 2 s, so a 9-edit sample in one order cannot show a
5% gap.

The whole build confined to 8 logical CPUs (a job object's affinity, `-j 8`),
4 scratch rebuilds and 6 kept edits per linker in each layout. In both
layouts Bald wins the edit loop by 13% and ties the scratch rebuild:

| 8 CPUs | Scratch rebuild | Core-crate edit |
|---|---:|---:|
| One thread on each of 8 cores (`0x5555`): Bald | 23.97 s | 26.81 s |
| One thread on each of 8 cores: LLD | 23.06 s | 31.06 s |
| Both threads of 4 cores (`0xff`): Bald | 27.52 s | 31.08 s |
| Both threads of 4 cores: LLD | 27.53 s | 35.20 s |

Sharing cores did not change Bald's standing, so the explanation below
through SMT siblings was wrong. rustc still took more cycles beside Bald in
both layouts (287 against 257 G; 344 against 314), but at 8 CPUs that did not
cost Bald the build. What remains, on all 16 CPUs, is the scratch rebuild:
Bald gains 14% from the extra 8 hardware threads (23.97 to 20.66 s) and LLD
19% (23.06 to 18.63).

**The edit loop beside rustc (Bald 1cb5850632, with lean links).** The
scratch relink overstates Bald's cost: ruff's 8 binaries link in full with
the patching layout every round. Editing `ruff_python_ast` with caches kept
(68 relinks; blocks of 4 edits per linker, the first of each dropped, 9 kept
each): Bald patched the 8 binaries and took 26.62 s median against LLD's
25.45, with less machine CPU (255 s against 274) and less link time (103
against 129 s). rustc took 398 against 339 G cycles beside them. The
scratch relink in the same session: Bald 20.66 s, with `BALD_CACHE=0` 20.21,
LLD 18.63.
- Counter samples over 4 warm edits each:
  - rustc: 1,343 G instructions beside either linker, but 0.70 instructions
    per cycle beside Bald against 0.84 beside LLD. Its own L1 and
    last-level misses barely moved (24.0 against 23.4 G, 12.1 against 11.4).
  - Bald's links: 2,380 G instructions in 3,202 G cycles, 42.6 G L1 data
    misses. LLD's: 4,677 G in 3,787 G, 29.7 G misses. Their last-level
    misses were alike (13.3 against 12.2 G).
  So the slowdown is Bald's L1 miss rate (18 per 1,000 instructions against
  6), which loads the cores rustc shares, not memory volume.
- Bald's L1 misses there:
  - `memcpy` 22% inclusive, of which vectors regrowing through the bump
    allocator are a fifth: the converter's global-record vector 12% of the
    copies, collection's subsection vectors 4%, the PDB index 4%.
  - Page faults 13%; type merging 15%; module streams and collection 14%.
- Short links that start saturated take one worker, as their pools are sized
  to the capacity at start, and some ran 3-7 s at the end of a build while
  CPUs freed. Letting such links keep full pools, gated by the jobserver,
  did not change the scratch relink (20.85 s against 20.71, 4 rounds). Over
  18 kept edits each it took 26.18 s median against 26.82, but the
  distributions overlap (24.07-28.79 against 24.25-29.89), so it was not
  landed.

**Module streams converted in place: not landed.** An experiment (local
branch `b91-inplace`, cc983230d0) collected each module's symbol subsections
into one buffer, reserved from its `.debug$S` subsection headers, and
converted the records where they lie, so the module stream was that buffer
rather than a copy.
- Correct: byte-identical executables and PDBs on all 87 ruff test links and
  a CMake MSVC Debug link (with each linker run from one path, since the
  linker module's S_ENVBLOCK names the linker and the import library), and
  the PE suites passed.
- Inputs: none of 467,858 records in 400 rustc objects needed padding, and
  67 of those objects lacked their own S_OBJNAME. 69% of the records in 400
  MSVC objects did need it (3.2 MB).
- Memory: `ty_test`'s peak commit fell from 1,581 to 1,511 MiB. The module
  stream phase now added 268 MB instead of 399, mostly each module's
  global-only records (S_UDT, S_CONSTANT), still copied out into their own
  vectors. Quiet, the 87 links took 98 GiB of large pages against 100.
- Busy build, 5 rounds: 21.24 s median against 21.96 (ranges overlap; main
  had a 24.4 s outlier), with the same 267 s of machine CPU and rustc at
  296 against 288 G cycles. Peak footprint is not what slows the busy build,
  so it was not worth a 4.0.0 of `bald-pdb-model`, `bald-pdb-linker` and
  `bald-pe-pdb-chunks`.
- A second step on the branch (1508a9f72f) also kept each module's
  global-only records in its stream buffer, behind the stream: gathered in a
  scratch vector each thread reuses, copied into the room the converted
  symbols left, and read by `bald_pdb_index::index::build_with`. Outputs were
  again byte-identical (87 links, CMake), and the PE suites passed.
  - Scratch relink, 4 rounds: 21.20 s median against 21.38.
  - Core-crate edit, 18 kept edits each over two runs in opposite order:
    27.70 against 27.01 s, with the same rustc cycles (402 against 403 G).
  - Per link, quietly (`ruff_python_semantic` and `ty_test`, 5 each): 1.85
    against 1.86 G L1 data misses, the same cycles.
- Removing these copies does not remove the misses: they are the first
  reads of data that does not fit in cache. A copy of what was just read
  hits. Bald's L1 miss rate comes from reading the same large data in many
  passes: collection, type hashing and merging, record comparison,
  conversion and indexing. Only a pipeline that touches each input fewer
  times would lower it.

Two Windows tests fail on main (11362691e1) as well as with the experiment:
- `pe_mingw_gnu`'s `output_def_keeps_names_resolved_by_stdcall_fixup`: GNU
  ld writes `--output-def` with CRLF line endings, Bald with LF.
- `pe_replace_refusals`' `imports_left_unreferenced_stay_while_their_dll_is_used`:
  the second patch with 2 callers links in full.

**Measuring.** Linker-tree CPU needs a job object that the linker is
started into suspended. Bald's forked worker outlives the link, so only an
enclosing job, for example around Cargo, sees all of its CPU. Machine-wide
CPU (`GetSystemTimes`) with the `System` process's share (about 5 s per
build for every linker) closes the accounts. Scripts are on the benchmark
host under `D:\bald-logs\b91` (`test-binaries.py`, `linkwrap`,
`rustcwrap`, `perfcpu\BaldCpu.cs`, `replay-link.py`).

## Large pages acquired ahead on helper threads: not kept (EPYC, 2026-12-12)

What large pages are worth, in a fresh state (8 rounds against Bald with
them): no large pages at all, O3DE 1.28, Blender 1.36, Clang 1.32; big
buffers (>= 2 MiB) on ordinary pages, 1.18, 1.19, 1.11; magazines on
ordinary pages, 1.06, 1.18, 1.22. Both halves matter.

One thread gathering large pages from memory whose free pages are
scattered took 0.1-0.8 GB/s (2-40 ms per 2 MiB); eight threads 2.5 GB/s.
What a process gathers and releases stays quick to acquire again until the
page cache takes the memory back. Free memory alone does not make the slow
state (22-33 GB free: 14 GB in 0.1 s): scattered free pages do. To
reproduce it, a holder process commits 60 GB in 64 KiB pieces, frees every
other piece and keeps the rest (30 GB free, scattered), before every
sample.

A reservoir of large-page magazines filled ahead by four below-normal
helper threads in the window's upper half, with workers taking a ready one
or carving ordinary pages from a prefaulted run in the lower half, never
waiting: neutral with plenty of free memory (O3DE 1611 against 1616 ms),
and in the scattered state O3DE took 3.45 s against 2.19 (medians of 4).
The helpers spent 6-13 s of thread time gathering 0.3-3.3 GB, and that
gathering slowed the rest of the link far more than the large pages
gained. With free memory exhausted outright (standby cache filled to the
last page), 4.3 against 3.9 s. One request at a time, given up early as
too slow (50e858bd07), stays the better policy: on such a host the gap to
large pages is not recoverable from inside the link.

## PE archive extraction on Windows is bound by page faults (EPYC, 2026-12-12)

O3DE's first `pe-archive-extract` (186-189 ms, 12% of its link) parses
the 1,647 members selection reaches, at 8.6 busy CPUs, 64% of it in the
kernel: 268,000 soft faults on the mapped archives, 31% of the samples in
`MiAddWorkingSetEntries` alone. They come from reading the members'
metadata: `memchr` over string tables for symbol names (55% of the kernel
time), the symbol tables, and section headers. Selected members are most
of each archive (O3DE 2.0 of 3.1 GB, Blender 3.3 of 3.6, Clang 2.0 of
2.5), and O3DE's unity-built objects carry about 1 GB of that metadata.

Faulting in a cached 504 MB archive mapping (microbenchmark) takes about
1 us a page from one thread and scales poorly: 4 threads 0.43 us a page,
8 threads 0.57, 48 threads 0.38. `PrefetchVirtualMemory` on the view
first made it slower (it maps nothing), `VirtualLock` far slower
(245 ms), and a hard or soft working-set minimum changed nothing.
Reading the same file with `ReadFile` into a large-page buffer took
41 ms from 8 threads (13 GB/s) against 74 ms faulting the mapping in.

Reading selected members (or only their symbol and string tables) instead
of mapping them was not attempted:
- Symbols and names are read through the member's mapped bytes
  (`CoffObject::data`) throughout the PE linker.
- Whole members are 65-92% of the archives, which reading in whole made
  links 12-16% slower.
- After large pages trip, a copy's destination pages fault on first write
  at the same cost.

Besides extraction, loading's serial stretches are short: the largest
archive index's tail (about 10 ms on O3DE) and about 20 ms of
single-thread interning and default-library lookup before extraction.

## Serial stretches around PE ICF and the GUID wait (EPYC 9254, 2026-12-12)

Untraced `--stats` with BALD_CACHE=0 showed two serial stretches inside
`pe-icf-base` and an idle wait at `pe-sections`:

| Stretch | Before | After |
|---|---|---|
| Safe ICF's address-significance closure (`addrsig::keep_unique`): 192 shard vectors per object freed serially, a serial alias merge, sections of the first round marked one at a time | O3DE 135 ms, Blender 72, Clang 28 | 89, 42, 16 (214169dcd9) |
| ICF candidate ids, target ranges and nodes, one serial loop | O3DE 20-43 ms, Blender 10 | per object in parallel (28b76aeb6a) |
| Planning waiting for the ahead GUID digests while its pool sat idle | uv 56 ms, Clang 41 | planning claims the unhashed objects (2ea0d5057a): uv 16-29, Clang 26-31 |
| Placement's offset scan writing each offset to its placement, then folded inputs copying their representatives', all serial (`pe-section-layout`) | Godot 14.5 ms, O3DE 27, Clang 16 | offsets scanned into a dense vector, then written in parallel (44e6be5a5a): 6.5, 15, 6.5 |
| ICF representatives chosen by alignment, one serial pass over every node | O3DE 5.8 ms, Blender 3 | an atomic maximum per class (8b8bd802ca); O3DE's `pe-icf` 19-20 -> 16-17 ms |

Each change's own A/B was favorable (see its commit), but the first three
together against 35b23bf1ab (6 rounds, paired wall ratios) were only
clear on Blender, 0.934 (rounds 0.911-0.958); Clang 0.986, O3DE 1.000, uv
1.000, Godot 1.007, LLD 1.018, each with rounds on both sides of 1. The phases
shrank as listed, but on this host the round-to-round spread (up to
+-8%) hides gains of 1-3%. Measured and not kept:
256 address-significance shards instead of 64 (Blender's pass 42 -> 63
ms; 24 workers balance 64 shards well enough, and the scan's per-run
vectors grow fourfold).

What remains largest on these links: `pe-archive-extract` (page faults,
see above), O3DE's `pe-icf-refine` (63-78 ms), uv's `pe-pdb-modules` and
`pe-pdb-collect-modules` (85-90 ms each), Blender's `pe-symbol-plan`
(70 ms at about 16 CPUs). O3DE's `pe-icf` tail still collects its
459,000 folds in parallel (5.5 ms) and inserts them into one map serially
(5.8 ms) before freeing the candidates (3.4 ms). The first `pe-archive-index` (O3DE 48 ms,
Blender 27) is the parallel archive parse bounded by the largest archive
(22 and 13 ms), then `ArchiveNames::intern_all` (18 and 9.5 ms) over
every archive's names; the rest is under 6 ms.

## Short Windows links: manifest merging and teardown (EPYC 9254, 2026-12-12)

Ninja's link (47 command-line inputs, 44 MiB) took 81 ms against
SQLite's 30. Two costs did not scale with the link's work:

| Cost | Before | Change |
|---|---|---|
| `/MANIFESTINPUT` merged by running `mt.exe` (about 9 ms a run; Ninja, ripgrep, uv and CMake pass one) | `pe-resources` 10-14 ms | merged in process where the outcome is certain (41cd940e16): Ninja 0.885, ripgrep 0.881 |
| The kernel freeing the process after `main` returned | Ninja 10.6 ms, ripgrep 14.5, SQLite 3.7 | the early-exit worker from 32 MiB of inputs, not 256 (e3b1cbe90e): Ninja 0.918, ripgrep 0.890, CPython's DLL 0.942 |

`TerminateProcess` at the end of `main` left the teardown unchanged, and
without large pages it grew (Ninja 17 ms, ripgrep 23): it is the
address space, not exit handlers. The worker's start (about 4 ms) cost
SQLite 1.066 and curl 1.024 when forced on; at 32 MiB they keep linking
in one process. Process start to `main` is 4 ms whatever the link, and
`bald --version` takes 4.6 ms in all.

The in-process merge's output is not byte-identical to `mt.exe`'s (which
adds a BOM, `ms_asmv1:` prefixes and reorders elements); a program linked
with Ninja's manifest reports code page 65001 either way.

## Two incremental fallbacks from the new replays (EPYC 9254, 2026-12-12)

**The cost policy's full link costs more than a plain one.** On
`cmake-debug-3.31`'s seventh commit (88 changed objects in four rebuilt
libraries, 312 MiB) the policy chose a full link: 0.420 s against 0.297 s
for `/INCREMENTAL:NO` with `BALD_CACHE=0` (median of 6, inputs swapped
between the two commits; a reproduction that copies the output back
instead declines with "PE side outputs changed"). The difference is the
attempt: reading the changed libraries (`pe-relink-read`, 48 ms), comparing
their members (about 35 ms, before the budget was looked at), probing and
loading the state (about 14 ms). The comparison now stops once the changed
bytes pass the budget: 0.413 s. Reading the changed inputs is the rest, and
is what tells which members changed. (The 0.73 s first seen there was a
328 ms large-page stall, not the policy.)

**ruff's rlibs repartition their codegen units.** Of 12 edits to ruff's
Cargo dev build, 7 patched. Three fell back with "<rlib> may now select
different members": a body edit made rustc move code between the codegen
units of a dependent crate's rlib (`libruff`, `libruff_linter`), so the
rebuilt archive's index changed (its member order with it) and, on the
retry with a fresh selection, 15 of its 257 units were new and 15 recorded
ones gone. The per-invocation session token rustc puts in each unit's name
is not the cause: `bald_input_name` drops it. A patch already adds loose
new units and removes units that left their archive, but not new units
inside one. Admitting them was tried and not kept: past the selection
order's membership check (recorded owners exclude unrecorded objects; new
owners must be unrecorded units, dropped ones must leave their archive),
the next proof refused, "a new owner changes a private boundary's
namespace". Supporting it means extending the private-boundary namespace
and ordering proofs too. Two more ruff edits fell back with "private
boundary ordering or alignment residues changed in .rdata"
(`libruff_python_parser`).

### Repartitioned rlib units: what is fixed and what remains (2026-12-12)

7d8f86e1c1 stopped Rust zero-sized statics from putting `.rdata` under the
private-boundary topology proof (ruff: 8 of 12 edits patch, from 7). The
rest of the repartition case is on branch `wip/rlib-unit-repartition`,
whose `incremental_pe::repartitioned_units` test reproduces it with an
assembled rlib: units `aaaa` and `bbbb`, then `bbbb` replaced by `cccc`
holding the moved `f_b`, every name with a new session token, and a generic
`g` (a `discard` COMDAT) in two units. That branch admits new units as
unrecorded owners and lets the selection order's membership change for
archive codegen units (dropped ones must leave their archive). Still
refused, in order:

- "selected member membership changed in a namespace that is not
  commutative": two units defining `g` make the namespace non-commutative,
  which every Rust rlib with generics is. There a patch keeps selection
  order equal to physical order, and new units are appended physically but
  selected mid-archive. The proof needed instead: for each name a new or
  departed unit defines, the first definer in the current selection order
  is the copy the patch keeps (physical-first among definers, as
  `bald_pe_incr_select::selection` does), or a byte-identical copy
  (`same_copy`).
- "changes a shared COMDAT's selection policy" (`bald_pe_incr_select`): a
  new unit has no previous sections, so every `one_only` function it holds
  reads as newly unique. A function moved from a departed unit had the same
  policy there; the check should compare with the name's previous policy
  (`state.any_comdats` records the names that were `any`).
- On ruff the retry reaching that check took 1.8 s on one thread
  (`pe-selection-declined`), against 0.9 s for the plain fallback: the
  branch must not ship before that is bounded.
- ruff's `ruff_python_parser` edit: "may no longer be needed, and a
  member's directives, initializers or TLS callbacks would go with it"
  (`bald_pe_incr_pull::drop`), not yet looked into.

## Cost of retaining linker plans (2026-12-12)

On `0506be879c`, compare a confirmed warm hit with recomputing the same
phase after a body edit. These are phase medians in microseconds on Linux
x86-64, with four workers, release optimization and no LTO. They include
key construction and validation. They do not measure whole-link speed.

| Phase | JSON hit | Direct |
|---|---:|---:|
| ELF script, 256 assignments | 2,478 | 99 |
| ELF built-in layout, many sections | 34 | 8.5 |
| Mach-O layout, many sections | 187 | 13 |
| Mach-O archive extraction, 96 members | 133 | 34 |
| Wasm definition selection, ripgrep with an unused wrap option | 1,040 | 372 |

Compute all five directly. MessagePack still took 1,646 µs for the
script, whose key alone took 294 µs. For layout, bypass the section
address caches as well. Keeping only that layer took 88 µs on ELF and
69 µs on Mach-O. The wrap option exercises general Wasm selection.
Ordinary archive links can skip that work altogether.

For PE identical code folding, a large flat input took 152 µs directly
and 611 µs on a hit. Two 300-function chains took 3,115 µs directly and
133 µs on a hit. Refine once before building dependency components.
Only consider reuse if some class split and shared classes remain.

For PE section GC, a trial packed mask took 489 µs on a sparse graph
versus 419 µs directly. With up to four calls per function it took
496 µs versus 628 µs. Both graphs had 128 objects of 64 functions.
Use more relocations than sections as a provisional density cutoff.
Recheck that heuristic on application builds, including misses. Walking
the graph directly on a miss also avoids a second retained graph, which
took 2,733 µs on the dense case.

## Cargo commit series on Linux: ruff (Ryzen 9 7950X3D, 2026-12-15)

`scripts/bench-incremental-series.py --series ruff-2026-12` builds ruff's
`ruff` binary (dev profile, `debug = "line-tables-only"`, about 230 MB) at
each of 100 first-parent commits of its main branch. Each step compiles
once. The measured link then runs once per arm on the same inputs, in
rotated order, and every arm's binary lints ruff's fixtures with every rule.
The arms' answers agreed at every step. Times exclude step 0.

| arm | total over 100 relinks | median |
|---|---:|---:|
| Bald default, before the fix (24ed13910a) | 5.76 s | 36 ms |
| Bald default, after the fix | 4.26 s | 14 ms |
| Bald `--no-incremental --cache=0` | 8.51 s | 85 ms |
| Wild | 7.71 s | 77 ms |
| Mold | 16.01 s | 160 ms |

Wild and Mold come from the first run of the series (before the fix); the
fix's run was paired against the old binary with `--baseline`.

Before the fix, Bald patched 46 relinks in place (14-18 ms), re-placed 8
(28-76 ms), and linked 46 in full (about 102 ms, against 85 ms with
`--no-incremental`). Step 31 changed 15 crates and was refused because the
edit reached 5 MiB. `Record::refused_for` then remembered every object it
changed, each on its own, so the next 17 edits that changed only `ruff`'s
own codegen units were not tried. Those refusals in turn started the
backoff and resting. Now an edit's objects are remembered as a group, and
a later edit is not tried only when it changes every object of the group,
which reaches at least as much. An edit of more than 32 objects is not
remembered. After the fix: 55 patches, 22 re-placements and 23 full links.

The 23 remaining full links:

- 8 from new dependency versions. The rlib names change, so the command
  line changes in more than its codegen units.
- 14 from edits that reach more objects or bytes than a re-placement lays
  out sooner than a full link. Nine changed `ruff_linter`, so `ruff_linter`
  and its 5 dependents rebuilt. Five changed 11 to 19 crates. The refused
  edits reached 5-10 MiB. Re-placements cost about 28 ms plus 12 ms a MB
  here, so they would not have beaten the 85 ms full link; the limit is
  right for ruff (see the four-project survey below).
- 1 for the first relink after the clean build, which has no cache by
  design.

A full link the incremental arm makes costs about 18 ms more than one with
`--no-incremental`. About 11 ms goes to `replace-prove` and
`replace-inputs`, which look for a quiet patch even while re-placements
rest, and about 4 + 7 ms goes to layout and write for the incremental
layout's room.

### Four projects (Ryzen 9 7950X3D, main b032b8cbe0, 2026-12-15)

The same replay on four series with Mold and Wild. Times are the sums over
each series' relinks after the first link. Every arm's check output agreed
at every step.

| series (output) | Bald default | Bald full | Wild | Mold | best of default and full per step |
|---|---:|---:|---:|---:|---:|
| ruff-2026-12 (157 MB) | 4.27 s | 8.51 s | 7.66 s | 15.87 s | 3.61 s |
| rust-analyzer-2026-12 (473 MB) | 17.57 s | 18.33 s | 19.38 s | 37.77 s | 14.10 s |
| typst-2026-12 (1.0 GB, full debug info) | 27.31 s | 31.40 s | 36.67 s | 41.27 s | 25.47 s |
| cmake-2026-12 (Debug C++, 210 MB) | 4.86 s | 4.53 s | 5.10 s | 7.35 s | 4.51 s |

Where the default arm loses time is in the links it makes in full: 0.66 s
(ruff), 3.40 s (rust-analyzer), 1.10 s (typst) and 0.32 s (CMake) more than
`--no-incremental` over the same steps. Most of it is the refused attempt
before the full link starts: 0.40, 2.32, 1.71 and 0.12 s. The rest is the
room the incremental layout keeps: about 15 ms a link on ruff (1/6 of a
full link), 22 ms on rust-analyzer (1/8), 5 ms on CMake, and nothing
measurable on typst, whose image is mostly debug information.

- rust-analyzer: 60 of 100 relinks fall back. A refusal for what the edit
  reaches, or for its MiB or object count, comes after 58-102 ms of
  `replace-prove` (hashing 0.6-0.7 GB of rewritten rlibs) and reach
  computation. Its 9-10 MiB limit is right: a 5 MB re-placement took 238 ms
  against a 181 ms full link.
- typst: `replace-prove` hashes 1.35 GB of rlibs in about 70 ms on every
  attempt, two thirds of a one-object re-placement (104 ms). Its cheap
  refusals (`InspectionBytePolicy`, about 9 ms) count toward the backoff
  because a refused link is assumed to keep a sixth of a full link in room,
  which costs typst nothing: 28 of 91 relinks were not tried.
- CMake: no relink patched. An edit of `cmake.cxx` moves data that more than
  400 objects read, and other small edits change 8-9 MB of Debug objects
  against a 4.6 MB limit. With 4 times the limits a re-placement took 127-155
  ms against an 80 ms full link.

An experiment binary with 4 times the size limits and
`BALD_INTERNAL_REPLACE_SPACING=0`, paired against main: typst 27.18 s
against 27.48 s (45 re-placements against 24, but its 43 refused attempts
took a median 430 ms against 355 ms in full); CMake 5.94 s against 4.47 s.
Looser limits or less spacing do not pay while a refused attempt costs this
much. What would is a refusal that costs the link nothing, for example a full
link that runs while the attempt is decided (the full link prepares and
recycles the output at its start, so that would have to wait for the
verdict).

### ruff over 387 commits, and with Cargo's own output paths (2026-12-23)

The ruff series again at 4949afac8c, extended to 387 first-parent commits
(2a2d684a..00c6fdada4). The arms' answers agreed at every step, and two
copies of each Bald arm agreed within 0.4%.

| arm | total over 387 relinks | median | CPU |
|---|---:|---:|---:|
| Bald default | 12.70 s | 13.5 ms | 103 s |
| Bald `--no-incremental --cache=0` | 27.97 s | 72.1 ms | 366 s |
| Wild | 29.46 s | 75.9 ms | 633 s |
| Mold | 61.65 s | 158.5 ms | 1450 s |

237 patches (12 ms), 86 re-placements (38 ms) and 64 full links (90 ms
against 72 ms with `--no-incremental`). 29 of the full links follow a
dependency or version bump, 34 are refusals (a median 24 ms lost, at most
78 ms), and 1 is the first relink. Every one of them also spends about 12
ms more in `write`.

The script links every step to one output path. Cargo does not: a bump
changes the unit's hash, so the binary moves to a new
`build/ruff/<hash>/out/`. Replaying 34 steps with Cargo linking through
Bald showed two things the script hides:

- **Caches of old hashes stayed.** `bald-output-superseded` knew only
  `<name>-<hash>` file names, so in the newer layout it removed nothing. A
  hash linked incrementally takes about 480 MB (the output, the kept copy
  and a 50 MB cache) against 158 MB. It now sweeps the package's other
  units by the same rule: all but the last three used, and those used
  within the hour, go.
- **A bump costs two full links.** The first link at the new path prepares
  no cache, so the next one links in full as well. Not changed: estimated
  from the series' times, preparing a cache at once wherever another unit
  has one saves 0.23 s of 12.81 s over the 387 commits, and writes about
  320 MB more at each of the 29 bumps, most of which another bump
  follows. Preparing only where the other unit's cache had been used
  saves 0.13 s.

### The grouped string merge past 128 MB (2026-12-23)

typst's plain full links spent 108 ms in layout where an incremental
link's full link spent 73 ms. The cause was the string merge's route, not
the incremental layout: without a relink cache the grouped merge ran up to
512 MB of merge input, and typst's commits have a little under that. The
bound came from ClickHouse alone (3.8 GB lost, 127 MB level). Between
them, on 16 threads, `--no-incremental --cache=0`, medians over a fresh
and over an existing output:

| merge input | grouped | per section |
|---|---:|---:|
| ruff, 52 MB | 80 / 71 ms | 88 / 76 ms |
| part of typst, 177 MB | 144 / 127 ms | 135 / 116 ms |
| rust-analyzer, 232 MB | 188 / 172 ms | 189 / 171 ms |
| part of typst, 279 MB | 200 / 163 ms | 182 / 147 ms |
| part of typst, 303 MB | 232 / 195 ms | 210 / 172 ms |
| part of typst, 391 MB | 275 / 229 ms | 245 / 203 ms |
| part of typst, 458 MB | 313 / 260 ms | 275 / 227 ms |
| typst, 520 MB | 342 / 282 ms | 298 / 244 ms |

ClickHouse release (121 MB) is level. On 2, 4 and 8 threads typst gains
10-13% too. The bound is now 128 MB with and without a cache. Outputs are
identical.

On typst's commits (40 steps, paired) `--no-incremental` relinks took 0.888
of the time, and default ones 0.960 (median step level).

### What a fallback full link pays in `write` (2026-12-23)

A full link the incremental arm makes spends 12 ms more in `write` than a
plain one on ruff, and 24 ms more on rust-analyzer. Forced in a loop
(inputs and output size changed each time), about half came with the
incremental layout alone, and half with the cache on top. Not landed:

- **Asking early where the old output holds data.** `map_output` clears an
  incremental image's room only where the file holds data, and asks
  (`SEEK_DATA`/`SEEK_HOLE`) on one thread while the pool waits: 8 ms on
  rust-analyzer in a profile. Asked on a thread of its own from the
  output's open, forced fallbacks took 2-4 ms less, but fallbacks of the
  commit series were level: rust-analyzer -0.5 ms (95% interval -6.6 to
  7.0, 43 links), ruff -0.2 ms (-1.2 to 0.7, 15 links). The loop links
  within a second or so of the last link and a commit's compile takes
  longer, so the kernel may have less to look up there (not checked).
- **Fifteen workers for incremental links.** Forced fallbacks gain at most
  2 ms (ruff) and 5 ms (rust-analyzer), and re-placements lose
  (e5ec288e7c). It would need a pool sized after the attempt is refused.
- **No comparing writer in one cache domain** (ad1f976cb1). Links whose
  output keeps its size lose 7-49 ms, and those whose size changes gain
  nothing, though they then fault half the pages on ruff.

`record_slots` and `record_placements` take 10 and 13 ms on one thread on
rust-analyzer, but beside the copying, which keeps the other workers busy.

### Disk an incremental output takes (2026-12-24)

Of a fresh `--incremental` output's blocks, 59 of 216 MB (ruff), 164 of
634 MB (rust-analyzer) and 460 of 1,472 MB (typst) hold only the empty
room. The output and the copy kept beside its cache change places at every
link, and `bald_output_spare::mend` wrote over the older file without
freeing its room, so one of the two kept those blocks. It now punches them
out in the link's teardown. A path's first cached link still allocates its
room.

Series at Cargo's paths, paired, disk for one unit's output, copy and
cache: ruff 446 to 386 MB, rust-analyzer about 1,300 to 1,130 MB, typst
2,358 to 2,301 MB. Times are level: ruff's 14 relinks +0.0 ms (95%
interval -0.4 to 0.4), rust-analyzer's 99 +1.9 ms (-0.6 to 4.6, median
0.6), typst's 25 -3.3 ms (-8.7 to 1.1). Re-placements write into the
room: their `replace-write` moved by a median -0.03 ms on rust-analyzer.
Stalls of 15-40 ms in `replace-prove` come in both builds.

The copy itself has to stay. The spare is a second name of the last
output, which is also the program at `target/<profile>/<name>`: patching
it in place would change that program during a build, leave it broken if
the link died, and be refused while it runs.

### Neighbouring heavy debug sections over an old output (2026-12-24)

Helix (60 commits up to its main of 2026-11-30, at Cargo's output paths)
was the first Rust program whose default links lost to `--no-incremental`:
10.71 s against 9.54 s. 45 of them fell back to a full link, and the same
work took either about 155 or about 185 ms. A profile of the replay showed
one worker applying relocations for 35 ms while the others waited: the
writer over a reused output shared a section's jobs by count, and Helix's
largest `.debug_info` jobs lie side by side. `run_fresh` had a guard for
that. A debug section with a job of 128 KiB or more is now shared one job
at a time (`reused_copy_grain`), in the comparing writer too.

Paired series, old and new totals of the default links:

| series | old | new | `write` of its fallbacks, mean |
|---|---:|---:|---:|
| Helix, 60 | 10.87 s | 9.83 s | -20.5 ms |
| rust-analyzer, 100 | 15.63 s | 15.87 s | -1.0 ms |
| ruff, 100 | 4.06 s | 3.94 s | -1.3 ms |
| CMake, 53 | 4.22 s | 4.29 s | +1.0 ms |
| llama.cpp, 60 | 4.03 s | 4.05 s | +0.3 ms |

Only Helix's changes; the others' medians are level, and rust-analyzer's
total moved with three stalls of 33-60 ms outside `write`.

Tried on Helix and not kept:

- **Resting after three refusals instead of five**: 1.043 of the time. It
  lost 13 of 14 re-placements.
- **A fresh file instead of the kept copy for a fallback**: a third to a
  fifth of the page faults, but ruff 93 ms against 87 and rust-analyzer 218
  against 203 (forced fallbacks).

### Thirteen programs (Ryzen 9 7950X3D, 95152fea41, 2026-12-25)

Default links against `--no-incremental --cache=0` over real commits, Cargo
projects at Cargo's output paths. Every arm's check output agreed at every
step. "Served" links did not link in full; the last two columns are their
medians, and those of the full links at the same steps.

| program | links | default | full | | Wild | served | default | full |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| LLVM `opt` (C++) | 40 | 6.00 s | 13.19 s | -55% | 19.83 s | 35 | 98 ms | 325 ms |
| ruff | 100 | 4.02 s | 8.19 s | -51% | 11.28 s | 78 | 14 ms | 82 ms |
| typst | 91 | 20.93 s | 26.94 s | -22% | 51.29 s | 46 | 135 ms | 296 ms |
| rust-analyzer | 100 | 16.27 s | 19.38 s | -16% | 28.14 s | 49 | 72 ms | 193 ms |
| ripgrep | 90 | 2.66 s | 2.79 s | -5% | 4.73 s | 60 | 26 ms | 31 ms |
| Wild | 60 | 9.04 s | 9.48 s | -5% | 16.60 s | 8 | 61 ms | 159 ms |
| Helix | 60 | 9.71 s | 9.62 s | +1% | 14.85 s | 15 | 98 ms | 162 ms |
| curl (C) | 73 | 0.78 s | 0.77 s | +1% | 0.95 s | 62 | 10 ms | 11 ms |
| Nushell | 56 | 23.99 s | 23.56 s | +2% | 37.89 s | 7 | 141 ms | 416 ms |
| uv | 48 | 11.09 s | 10.54 s | +5% | 12.28 s | 13 | 148 ms | 214 ms |
| Zed | 25 | 23.04 s | 21.34 s | +8% | 24.68 s | 2 | 480 ms | 836 ms |
| llama.cpp (C++) | 60 | 4.14 s | 3.70 s | +12% | 5.08 s | 2 | 26 ms | 61 ms |
| CMake (C++) | 53 | 4.35 s | 3.79 s | +15% | 5.03 s | 8 | 90 ms | 72 ms |

At 4bb7a21a56, before the change below, LLVM's default links took 14.97 s
and none was served.

**LLVM's weak pointer.** `abi-breaking.h` gives nearly every object a weak
hidden `VerifyEnableABIBreakingChecks`, a pointer to a flag. Every attempt
stopped at "a new weak definition ... may change input-order resolution":
the check for a copy equal to the image's refused any section with
relocations. It now resolves the pointer first (`identical_resolved`, as
for `DW.ref` words), counting only the relocations of the copy's own
bytes: without `-fdata-sections` the pointer shares `.data` with other
variables, and a first version that wanted a section of its own changed
nothing on LLVM. A pointer into an object the patch replaces still links in
full. A commit that rebuilds three files re-places in 91 ms against 330 in
full.

### Serial searches in `replace-scan` (2026-12-24)

One object of Zed (15,000 archive members in 1,095 inputs) spent 690-710 ms
in `replace-scan`, about 400 of them on one thread: 190 ms in the scan of
every object's undefined names (`Tables::references`), 127 ms decoding the
records of the objects that define a name (`winners::definers`) and 90 ms
in the archives' symbol tables (`first_unselected`). Each now runs on every
core, with the same answers: 404 ms.

Paired series, median time of a re-placed link, old and new:
rust-analyzer 100 and 70 ms, typst 161 and 132, ruff 38 and 29, LLVM `opt`
94 and 95. Links in full are level.

### Sections with a table's name that nothing walks (2026-12-25)

No edit of Zed was patched: its small ones stopped at "a changed object
keeps a table's member in the image". The table was `malloc_hook`, 562
bytes of Abseil's code. An identifier for a name makes a section one a
program can walk between `__start_` and `__stop_`, but no input of Zed
names either. The full link now records chains only for the tables whose
bounds something in the link names (or a script, or `SHF_LINK_ORDER`,
gives); the members of others are kept and dropped as any section is. An
edit that starts to name the bounds was refused already.

The five of Zed's 25 commits that met this, old and new: 934 and 408 ms,
1,019 and 593 (both re-placed; `replace-scan` is most of it), 915 and 934
(resting), 882 and 1,053, 990 and 1,173 (refused later, for what weak
definitions reach). All 25: 24.3 and 23.4 s, against 21.9 s with
`--no-incremental`.

`runtime_relink_tables` compares relinked programs with cold links. Its
first version passed with every table taken for plain code: the entries
were in one object, so none could go alone. With an object each, that
mistake prints a list of 123 where a cold link has 13.

### Looking for a few names among all (2026-12-25)

One crate of Zed edited still spent 400 ms in `replace-scan`. Three things,
with the same answers:

- The members that the link did not select were searched one archive after
  another, each on every core: 1,095 short parallel loops, 140 ms. All
  members now make one loop (18 ms).
- Finding where names end took most of the CPU time: v0 names are long, and
  the first load of each one misses the cache. `Sought` reads the first 48
  bytes, and the rest only where bytes 32 to 48 are those of a name looked
  for; `prefetch_name` fetches the names 12 symbols ahead.
- Tables read for a few names were hashed and sorted whole to be asked
  once. The first question is now a pass that hashes the matches alone
  (`Tables::globals_named`); a second builds the index as before. Without
  an index, `live_references` makes one pass where it made two.

That edit, both orders of the arms: 541 and 345 ms, `replace-scan` 399 and
221. (The arm that links first after a build spends up to 50 ms more in
`replace-prove`: swap the arms before blaming a change.) Paired series, time
of the re-placed links: LLVM -2.3 ms of 99, rust-analyzer -5.4 of 61, typst
-6.0 of 150, ruff level. Of Zed's 25 commits only two are re-placed (527 and
349 ms); the total moved by 2%, within noise.

**The size limit of a `rustc` patch stays at a 64th of the image.** With a
16th instead, now that patches are quicker (paired series, all links): Zed
+16%, typst +20%, rust-analyzer +14%, Helix +5%, Nushell +1%. Of the edits
that the lower limit had stopped, three were re-placed, in about a full
link's time (typst 347 ms against 306, Nushell 392 and 507, Helix 186 and
195). The others were refused later, for up to 0.6 s more (once 2.3 s, in
`replace-scan`), and those refusals made the links after them rest that
were patched before.

### Full links after a refused patch (2026-12-25)

Forced full links of an incremental output, whose symbol table grows by a
name each time (Cargo's paths; the output is deleted before each link and
written back to disk; medians of 10, with and without this change, and with
`--no-incremental --cache=0`):

| program | before | after | not incremental |
|---|---:|---:|---:|
| ruff | 87.8 ms | 85.7 ms | 85.4 ms |
| Helix | 172.7 ms | 167.2 ms | 163.9 ms |
| typst | 304.6 ms | 298.6 ms | 298.4 ms |
| Nushell | 447.9 ms | 430.4 ms | 430.4 ms |

- **Neither compared nor prepared.** A link over an old output of 192 MiB
  to 2 GiB on one cache domain left its pages alone for the comparing
  writer, which then only runs if the new file has the same size. An edit's
  full link has another: its writers faulted every page (453,000 of Zed's,
  107,000 now). An incremental link's kept copy is now prepared for stores
  (`compares` in `bald-output-prepopulate`), and its pages dropped chunk by
  chunk as in a fresh output, not at the end by two workers (28 ms on Zed).
  One whose size stays the same prepares for nothing: 40 ms on Zed.
- **Records after the write.** What a link records for patches ran in a row
  beside the writers, and ended after them. The parts are independent and
  now run side by side. The search for references into functions
  (`interior::referenced`) read every relocation of every input, 470 ms of
  CPU time on Zed; it skips sections that are not in the output (a patch
  that brings one back looks at it itself) and names of the object's own.

**An edit too large for a patch** was told so after every member of every
rebuilt library had been hashed and proved: 2.4 GB on Zed, to find 200 MB
changed. The full link notes each member's hash, so `bald-fast-relink-noted`
adds up what changed while the libraries are read, and the rest is not read
once that is past the limit. Such a link of Zed, 200 MB of 2.4 GB changed:
1,007 to 847 ms, against 775 without incremental linking.

Compare arms built from one commit: a baseline a day old had a hundred
other commits between, some of which made patches slower.

### The proofs of what an edit loads (2026-12-25)

Checks added on 2026-12-24 and 25 let more edits be patched and refuse some
wrong patches, but were made for small links. One edit of rust-analyzer took
468 ms to re-place under perf, 360 of them in these, against 190 for a full
link. With the same answers, now on every core:

- `still_loaded` listed the archives, by a pass over the cache's records,
  for every name it asked about: once now. Their symbol tables are read
  beside each other, as `unloaded::contended`'s are.
- `settled_order::loads` and `copies::Shifted` put every definition of the
  link in one map on one thread: in 64 shards now, and what each input asks
  for is looked up on every core before the walk.
- `imports_kept` did so for who names each name, and went on tracing after
  a trace had failed, which refuses the patch whatever else is found.

**LLVM was never patched** after `elect` came to run without
`--gc-sections` (00c6ba9113): two edited archive members with a weak copy
of the image's own definition have no order. None is needed while an object
the patch leaves alone has the definition; the copies must be equal to it,
which is checked after.

Paired series, one commit apart, totals of the default links (before, after,
`--no-incremental`): LLVM `opt` 10.19, 4.66 and 8.24 s (25 commits);
rust-analyzer 10.58, 9.44 and 11.65 (59); typst 8.73, 8.24 and 10.65 (36);
Helix 6.25, 6.12 and 6.45 (40); Nushell 11.81, 11.31 and 10.90 (26); ruff
1.49, 1.48 and 3.33 (40); Zed 22.12, 22.38 and 21.83 (25, two patched).

**No time limit for the proofs.** Giving an attempt up once its proofs had
taken 0.7 of the last full link's time looked free on the attempts it was
fitted to. On 100 commits of rust-analyzer and 75 of typst it gave up six
edits that would have been patched, for 36 to 258 ms each, and ended three
refusals 9 to 68 ms sooner: 17.74 s against 17.33 on rust-analyzer. An edit
that is given up late pays for both links.

### Thirteen programs again (2026-12-26, 9c44cc3172)

As the table of 95152fea41 above: real commits, default links against
`--no-incremental --cache=0`. Every output agreed. "Served" links were not
made in full; their median, and that of the full links at the same steps.

| program | links | default | full | | Wild | served | default | full |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| LLVM `opt` | 40 | 6.10 s | 13.22 s | -54% | 19.71 s | 35 | 100 ms | 325 ms |
| ruff | 100 | 4.08 s | 8.21 s | -50% | 11.41 s | 76 | 13 ms | 82 ms |
| typst | 91 | 22.48 s | 27.11 s | -17% | 51.90 s | 39 | 126 ms | 298 ms |
| rust-analyzer | 100 | 17.25 s | 19.77 s | -13% | 28.62 s | 43 | 76 ms | 197 ms |
| ripgrep | 90 | 2.69 s | 2.86 s | -6% | 4.71 s | 60 | 27 ms | 30 ms |
| Wild | 60 | 9.00 s | 9.58 s | -6% | 16.82 s | 8 | 60 ms | 161 ms |
| Helix | 60 | 9.47 s | 9.66 s | -2% | 14.96 s | 15 | 108 ms | 159 ms |
| curl | 73 | 0.78 s | 0.77 s | +1% | 0.95 s | 62 | 11 ms | 11 ms |
| Nushell | 56 | 23.93 s | 23.69 s | +1% | 38.25 s | 5 | 128 ms | 423 ms |
| Zed | 25 | 22.20 s | 21.59 s | +3% | 24.81 s | 2 | 323 ms | 831 ms |
| uv | 48 | 11.58 s | 10.28 s | +13% | 12.37 s | 9 | 324 ms | 214 ms |
| llama.cpp | 60 | 4.32 s | 3.72 s | +16% | 5.12 s | 2 | 27 ms | 61 ms |
| CMake | 53 | 4.39 s | 3.77 s | +16% | 5.05 s | 1 | 75 ms | 70 ms |

Two changes after it, paired:

- **llama.cpp: 4.31 to 2.52 s, against 3.71 in full.** Its build makes a
  file part of the program anew each time, 2.8 MB of constants. The first
  patch sized its segments by the program alone and had room for 1.1 MB, so
  each such edit was proved and then refused. It now leaves room for six
  times what the edit has (`bald_elf_replace_first::Edit`).
- **uv: 11.51 to 11.19 s, against 10.51.** Most of its patches lay the same
  objects out in a second round, for an import or what a full link would
  drop, and proved again that initializers keep their order: one answer
  serves the attempt now. Patched links took 324 ms and take 269.

CMake's full link takes 70 ms, as long as the one patch it had; its edits
stay a little above or below the size limit, which looks right.

rust-analyzer (57 commits) went from 9.48 to 10.12 s, by other decisions and
not by slower ones: where both arms did the same (49 links) the median moved
by -0.2 ms. The patch that got faster no longer lost to the full link, which
had taught the old arm to leave edits as large alone, and three refusals
later the new one rested through two that would have been patched.

**What refuses most edits is asked first.** Whether initializers keep their
order, and whether a member the link left out has a new name, were asked
after the check of the archives' demand, most of an attempt's time. No patch
of 183 had objects added, so the first answer serves later too. Paired:
rust-analyzer 16.61 to 16.16 s (100 commits, 19.49 in full), Nushell 15.34
to 14.96 (35, 15.19), uv level (47). Still late on 2026-12-26: "could not
finish tracing the callers of a section" (200 ms on rust-analyzer), and
patches of 1.1-1.9 times a full link where the plan goes a second round.

## Cargo commit series on macOS: ruff (Apple M4, 10 cores, 2026-12-15)

The same series on macOS 26.1, the measured link at c83b2984a0. The arms'
answers agreed at every step. Times exclude step 0.

| arm | total over 100 relinks | median |
|---|---:|---:|
| Bald default | 7.81 s | 31.5 ms |
| Bald `--no-incremental --cache=0` | 11.88 s | 106.5 ms |
| Apple `ld` | 16.93 s | 159.5 ms |
| `ld64.lld` (Homebrew) | 30.77 s | 268.6 ms |

Bald patched 80 relinks (median 27.7 ms) and linked 20 in full (median
218 ms, against 106 ms with `--no-incremental`). It never re-placed: Mach-O
has no re-placement.

The full links' extra time went to `macho-commands`: 60-98 ms after a
compile of more than 17 s, 8-14 ms otherwise, against 3-4 ms with
`--no-incremental`. The phase waits for the link-edit writers, and a second
pool ran `bald_macho_sign_reuse`, which compares each page of the new image
with the previous output to reuse its signature hashes. After a long
compile the previous output's pages are no longer in memory, and faulting
them in costs more than hashing the new pages with the M4's SHA-256
instructions. Measured right after rebuilding `ruff_linter`, four times:
189-207 ms with reuse, 121-143 ms without, 100-103 ms with
`--no-incremental`. With the previous output in memory, reuse saved
nothing (111 ms against 109 ms). The reuse is gone (it was the
`bald-macho-sign-reuse` crate). A
paired rerun against c83b2984a0 (`--baseline`): the 21 full links took
3.64 s instead of 4.13 s, with `macho-commands` at 3-5 ms. Over all 100
relinks the incremental arm took 5.98 s against 6.51 s (ratio 0.919).

A slow `parse` (about 120 ms at 0.6 CPUs) in some full links is not
Bald's: `--no-incremental` shows it too when it links first after a long
compile, because the new rlibs have to be read from disk.

The 20 full links:

- 8 from new dependency versions (`the cached input manifest is invalid or
  incompatible`), as on Linux.
- 11 from archive selection: 7 new members defining a name the image
  defines, 3 demands that disappeared, and 1 member that dropped a
  definition.
- 1 from CoreFoundation's `$ld$previous` directives. Below macOS 13 they
  move `NSPort` and `NSMachPort` to Foundation, and the proof refused any
  dylib with a moved name. Now it refuses only when the move involves a
  name the proof asks about. That step then stopped at another check (a
  custom section would contain an internal gap).

The archive selection refusals come from rustc moving items between
codegen units: in each such step about 28 of `ruff_linter`'s 256 units
are renamed. The old member is gone, and a new one defines its names.
A patch now handles this case:

- A gained member may define a name only a removed or changed object
  defined.
- Placement reports such names that are still used as `lost`, and the
  patch links the gained members that define them.
- A demand that disappeared is proved afterwards with the rooted
  reachability proof. That proof now knows the gone and gained objects,
  and it requires every linked member to load.

Test: `incremental_patches_names_moved_to_a_new_unit` and
`moved_units_keep_or_drop_the_members_they_demand` in
`tests/macho/fast_relink.rs`.

On ruff, the first version spent 470 ms matching 10,143 lost names
against candidates through `Vec::contains`, and read the dylibs' exports
once per candidate. Hash sets and one batched check brought step 49's
refused attempt from 984 ms to 550 ms (HEAD without the change: 500 ms).

Paired against HEAD without the change (`--baseline`, same session), the
series is a wash: 6.53 s against 6.46 s (median step ratio 0.991), 76
patches against 78.

- Step 34 now patches: 52 ms against a 136 ms full link.
- Steps 46, 47 and 87 now stop at the `-dead_strip` check (e6ddcee4ae).
  The only user of a function was deleted, so a full link strips it.
  Those refusals are correct.
- Steps 49 and 90 stop at the closure's cost (58 of 333 MB of objects).
- Steps 63, 86 and 98 stop at the custom section gap.
- Step 62 now declines for its size (performance), not a proof. Under
  `bald_elf_replace_spaced`, a foreseen decline followed by a refusal
  (step 63) makes the links rest. That rest cost steps 65, 75 and 79
  their patches, which HEAD made. The rule is tuned for Rust release
  edits, so it is unchanged.

Two follow-ups (2026-12-16):

- **Renamed units beside a warned input.** a7da1b7c75 refused every
  rename proof when any cached warning named any input. ruff's cache
  holds jemalloc's `has version 26.1.0, which is newer than target`
  warnings, and rustc renames its codegen units each build. So every
  relink missed the in-place `patch-plain` path (13 ms) and took the
  churn path: 42 ms, or, without the moved-unit change, a full link.
  The proof now refuses only when a warning names the file name of an
  input that was renamed. Test:
  `renamed_units_beside_a_warned_input_patch_in_place`.
- **Shrunk exception tables.** Step 63's gap was a `__gcc_except_tab`
  atom shrinking from 60 to 56 bytes in its old slot. A personality
  routine finds each table through the unwind information, so the
  placement gap check now skips that section. Making it non-exact in
  `SectionPolicy` instead changed the full link's layout and atom keys,
  and doubled every patch's time. Test:
  `shrunk_exception_tables_patch_in_their_old_slot`.

With both, paired against the binary from before all three changes:
6.31 s against 6.57 s (ratio 0.961, median step ratio 1.023), 77
patches against 76. Steps 34, 63 and 89 patch. Steps 75 and 85 lose
theirs to the rest that follows the size declines at steps 71 and 72.
Steps 31 and 98 now stop at "a changed object drops an entry of a
section that keeps no room".

**The rest after the size declines (2026-12-16).** The two size declines
at steps 71 and 72 rested the links for 16 links. A resting Mach-O link
turns the incremental layout off but is still patched in place where the
plain proof takes its edit: steps 73, 74, 76 and 77 were, and only the
edits that needed the re-placing patch (75, 78, 85, 86, 87) became full
links. Two changes:

- A resting link that is patched in place ends the rest
  (`Record::served`): its edit was small, where a Rust release edit,
  which the rest is for, never patches in place. Test:
  `a_resting_link_patched_in_place_ends_the_rest`.
- That patch goes through `bald_macho_patch::incremental::keeping_state`,
  which keeps the incremental state in step with the image. With the old
  `patch::patch`, step 74 refused at once with "the incremental state
  describes another image".

Also, a size decline followed by a refusal of another kind no longer
rests: only two size declines in a row do (the flag is bit 31 of the
record's first word, in the new `bald-elf-replace-counters` crate). This
was the old step 62/63 case; it no longer arises in this series.

Paired against the binary from before: 80 patches against 77, total
ratio 0.995 (7.33 s against 7.36 s, on a noisier run where the unchanged
full arm read 0.933). Steps 75, 85 and 88 patch. Steps 78, 86 and 87,
hidden by the rest before, refuse for dead-stripped symbols and a
dropped entry of a section that keeps no room: those refusals are correct.

**rust-analyzer and typst on the Mac (2026-12-16).** These two series
measured nothing on macOS until the bench script read Clang's response
files (typst) and Cargo's unhashed `build/<package>/<hash>/out/<crate>`
outputs (rust-analyzer). Paired against the binary from before the
moved-unit work, incremental links regressed: rust-analyzer 1.107, typst
1.070. The moved-unit work links candidates and places before it refuses,
where the old code refused at selection: refusals took 100-250 ms more.
Replaying rust-analyzer's steps 77 and 78 found four refusals a full link
contradicts or that cost for nothing:

- **Names their own object calls.** The record leaves out an object's
  references to names it defines, so a `Debug::fmt` its `ide_db` unit
  still calls read as "no longer reached" once its other caller moved
  units. The patch now pulls such an unchanged definer into the changed
  set, whose relocations then tell (`bald-macho-incr-stale`). Test:
  `dead_strip_patches_keep_names_their_own_object_still_reaches`.
- **Dropped exception tables.** Like the gap check, the "drops an entry
  of a section that keeps no room" check now skips `__gcc_except_tab`.
  Test: `dropped_exception_tables_patch`.
- **`$ld$previous` moves.** CoreFoundation's `.tbd` moves `NSPort` and
  `NSMachPort` classes to Foundation for targets before 13.0. Collecting
  weak identities refused any moved name ("CoreFoundation cannot be
  read"); it now refuses only a moved weak one.
- **Links not tried.** A link the back-off skips now still takes the
  plain in-place patch, as a resting one does; and the plain patch that
  keeps the state reads the state only after its proof holds (16 ms a
  resting typst link).

Paired against the morning's binary (a9d7b8a8bd): rust-analyzer 45 patches
against 16, ratio 0.977; typst 20 against 11, 1.000; ruff 84 against 80,
1.010. The full arms read 0.978, 0.961 and 0.981 on the same code, so the
runs leaned 2-4% toward the new binary. Many of rust-analyzer's new
patches take 400 ms, as long as the refusal and full link they replace:
its patches' cost, not their count, is what is left.

**Cheaper patches and refusals (evening, 2026-12-16).** A profile of
step 78's general patch, and replays of a captured step 99, found:

- The export trie rewrite looked up 15,779 touched names and decoded
  257,159 exports on one thread (41 ms each), then decoded the trie
  twice more for `MH_WEAK_DEFINES` and the weak-bind overrides (70 ms).
  It now reports both from the exports it encodes, and looks up and
  decodes subtrees in parallel: patch-tables 190 to 117 ms.
- "The dependency closure changes N of M object bytes" declined after
  the selection proof, which scans every input (160 ms). The pulled
  definers are now loaded and costed before it.
- Change detection on the serial route hashed one changed input after
  another; an archive's hash spreads only over its own members, so
  three or four threads worked. A chunk's changed inputs are now read
  and hashed together: ruff's step 63 patch-load 105 to 59 ms. This
  runs before every cached link, full ones too.
- The Mach-O member proofs hashed members again that the archive's own
  hash had noted (`archive::member_hash` now finds them).

Paired against bald-head after these (81c3f17e09): rust-analyzer
incremental 1.038 (was 1.081), with 45 patches against 17; full arms
1.013. What is left is not the patches but the mode: bald-head rested
on most of the steps where it now loses, and a resting link is not
incremental. An incremental full link costs 50-90 ms more than a plain
one (`parse` +33 ms median, symbol table +6 ms); the incremental plain
patch takes 70-115 ms where the resting one took 15-50 ms (it hashes
every member and prepares no dense write during the proof); and an
attempt that declines after patch-load (closure size, an archive's new
member defining an import) still costs 80 ms.

**The extract regression (night, 2026-12-16).** Two later builds lost
again (incremental 1.013, full 1.080). Full links that followed an
incremental arm were ~40 ms slower than bald-head's, and that looked
like the incremental link's forked child competing with the next link.
Per-phase medians showed instead that every Bald link, full or
incremental, spent 60-80 ms in `extract` against 19 ms. The cause was
upstream's archive common-override pass (aee31ade19). On every link it
hashed every defined global of every object and walked every remaining
archive member, commons or not. It now looks for commons first
(119fd39cc1). After that change: rust-analyzer incremental 0.913, full
0.912, median steps 0.964 and 0.988. Compare per-phase medians of both
arms before you blame scheduling.
ruff, whose jemalloc has real commons, still paid 4 ms in the pass's
full path. Its three scans now run in parallel: 9.4 to 6.8 ms against
bald-head's 5.2. With the first fix alone, typst came in at incremental
0.975 and full 1.019, and ruff at incremental 0.858 and full 1.061. The
full arms then looked slower in `macho-icf` (typst +7.6 ms, ruff +2.4
ms). A replay showed ICF at parity (30.1 against 30.7 ms). In the
series, a full link that follows a build matches or beats bald-head on
all three projects. One that follows Bald's own incremental link trails
by 2-14 ms, because the forked child's leftover work overlaps it. ruff
with both fixes (7921b43400): incremental 0.855, full 1.032.

The common-override pass now asks archive members for commons before
it scans the objects' definitions (3ea3f01378). ruff's commons are
defined by no remaining member, so its extract dropped from 6.0 to
5.1 ms, against bald-head's 4.5.

What a forked rust-analyzer link does after it releases the build (both
builds, ~800 ms): it builds the incremental state (500-650 ms, one
thread), saves it (210-400 ms, one thread), and builds the snapshot
(30-40 ms). bald-head does the same work. Recording the state took
520 ms of CPU and now takes 425 ms (475aba2037). Still left:
- `atom_key` hashes unnamed atoms' bytes with byte-wise FNV-1a. A
  faster hash needs a new state magic.
- The save sorts and hashes every global name on one thread.
Running the child at nice 10 after `notify_parent` is untested: the
machine was loaded when it was tried. A link that follows quickly waits
on the teardown mark (`bald-teardown-marker`), so a lower-priority
teardown under load could make fast edit loops patch less often.

That was tested on a quiet host and adopted (a68a31cee8). A
rust-analyzer full link run right after a forked incremental one was
+26 ms (worst 465 ms); at nice 10 it is +19 ms (worst 297). bald-head:
+30 ms. With every core busy, the teardown takes 1.6 s rather than
0.9 s. The series on that build, quiet host, against bald-head:

| | incremental | full |
|---|---:|---:|
| ruff | 0.925 | 1.009 |
| typst | 1.053 (median step 0.979) | 0.954 |
| rust-analyzer | 0.968 | 1.001 |

A full link that follows an incremental one is now within 1-3 ms of
bald-head's. typst's incremental total comes from its first link after
a build. In 5-13 of 25 steps, whichever arm runs first gets 0.7-2 CPUs
against 7, bald-head's arms as often as Bald's. That happens in typst
only, and on macOS no load average sizes the pool. Bald's arm came
first in more of those steps. Read typst's incremental arm by its median
step until the bench runs every arm after the host settles. The earlier
series this evening (ratios 0.86-1.06) ran beside a crates.io publish
on the same host. Take their ratios as rough.

**Incremental against full on the same build (2026-12-17).** The ratios
above compare Bald builds. Bald's own incremental arm against its full
arm (bald-now9, quiet host): ruff 0.58, rust-analyzer 0.95, typst 1.22.
On typst and rust-analyzer a general patch costs about what a full link
does (180 against 191 ms, 278 against 275). The losses are the links
that are not patched:
- An attempt refused after `patch-load` costs 80-130 ms more than a
  full link. Most are the dependency-closure check. Warm, the attempt
  is 35-50 ms (proof 15-24, state 6-10, diff 7-9, closure 4-6). After a
  20-40 s build the state is cold and `patch-load` takes ~80 ms.
- Every link that is not patched pays ~30 ms in `parse`: change
  detection (17-20 ms for rust-analyzer's 12 changed rlibs) and the
  in-place proof (14-16 ms, of which 3.5 read and decode the snapshot).
  A resting link pays this too, because its patch in place is what ends
  the rest.

Spacing out a resting link's patches in place once they kept failing
(772cfddcb5, reverted) made it worse. Rests stopped ending: typst
rested 88 of 91 links and rust-analyzer 53 (6 before, patches 47 to
19). A resting link still cost 43 ms over a full link without the
proof. Whatever skips attempts must keep something that ends a rest.

A ledger of what attempts won or lost against the last full link
(`bald-patch-ledger`, merged as dd84c5f17a) pauses attempts once they
have lost a full link on balance: 4 links, doubling up to 64 while
pauses repeat. A paused link does no change detection either. It is
active only under the default `Spaced` spacing.

Separate runs of the series against main (bald-now9) first gave
ruff 0.616 vs 0.580, typst 1.148 vs 1.215 and rust-analyzer 1.211 vs
0.951 (incremental ÷ full). Those were not comparable: run-to-run
variation was as large as the change, rust-analyzer's run had one plain
patch that waited 5.2 s at 0.02 CPUs, and the series bench gave the
first arm after a long compile a 2-3x slower link (below).

Paired in one run each (`--bald` ledger, `--baseline` main), after the
bench read its inputs ahead:

| | main | ledger |
|---|---:|---:|
| ruff | 0.563 | 0.570 |
| typst | 1.136 | 1.029 |
| rust-analyzer | 0.929 | 0.944 |

The same-code full arms differed by 0.6-1.4% within each run, so ruff
and rust-analyzer are ties. On typst the ledger paused every attempt
and never patched; main patched 17 links (median 143 ms) and lost
more on the refusals.

That typst result was itself an artifact: the relink caches live under
the user cache root, keyed by output path, so each series run inherited
the previous run's refusal record and ledger. Run 3's ledger arm started
58 links into a pause. ccc1667ccd gives each run empty caches
(`XDG_CACHE_HOME`). From a clean start, typst was 1.135 (ledger) against
1.144 (main): the ledger alone barely helps there.

Where a clean typst run's incremental links lost time, with timers in the
patch (refused attempts reach their refusal 70-110 ms in):
- change detection, ~35 ms at 7 CPUs, on every link the ledger does not
  pause (resting links included);
- the declined plain proof, 5-16 ms, and reading and decoding the 10.6 MB
  patch snapshot, ~10 ms;
- `F_RDADVISE` for the state and the image's tables, which on macOS waits
  about as long as queueing the reads takes (9 ms for the 56 MB state, 46
  for the whole 179 MB image): up to 13 ms on the main thread. e82549280f
  gives it from another thread: incremental links 3.4% faster in total
  (full arms within 0.1%).
- `set_len` on the staged clone, 55-90 ms at 0.13 CPUs. APFS charges a
  clone's first change for the whole file, more the longer ago its source
  was written: 3 ms right after the write, 60-90 ms after 15 s or more
  (typst's 124 MB image, standalone test). bfe50a0189 rewrites the clone's
  first page in the background job that makes it: patch-link median 76 ->
  26 ms, general patches 240 -> 197 ms. Advising the old pages' reads
  before writing them did not matter (they took <3 ms).

After both, typst's incremental ÷ full is 1.111 (main before: 1.151). Its
remaining 1.9 s: 11 refused attempts +93 ms each (+1.14 s), 22 resting
links +34 ms (+0.76 s), 44 paused links +9 ms (+0.43 s), against 11
patches -30 ms (-0.54 s). Eight of the refusals are "the dependency
closure changes N of M object bytes" at 15-21% of 1.56 GB; patches that
went through with closures that size took 200-260 ms against ~190 for a
full link, so the 15% threshold is about right. The cost is reaching the
refusal.

The ledger's own numbers on typst (a probe printing each settle) match
the bench's paired times: patches +25 to +130 ms against its full-link
estimate (measured against the full arm: +43 to +68 where compared),
refusals -80 to -125, resting links' in-place attempts -33 to -52 each.
So it is right to pause typst most of the time; the loss is what each
attempt costs, not the policy. Change detection itself is cheap when
too much changed (it gives up in ~5 ms with 130+ candidates) and 13-35
ms when it hashes what an attempt then uses (xxh3 already).

Where a refused attempt's time goes (December 18, `--stats` phases
`relink-check` and `patch-resting` added for it; typst series, 100
steps, incremental ÷ full 1.073):
- `relink-check` (the input proof, `cached_foreign_relink`) is ~40 ms at
  7-8 CPUs with ~52k faults on refused and resting links, 19 ms on
  links that patched. A library edit makes Cargo rewrite ~11 rlibs (836
  MB). Nearly all of it is the parallel read-and-hash of those rlibs.
  Hashing the same files on 8 threads through fresh mappings takes 19 ms
  (fault-bound; `pread` into a buffer 24 ms; `MADV_WILLNEED` or
  `MADV_SEQUENTIAL` no faster). Hashing them largest first changed
  nothing measurable. The churn path (`churned`) is unused there: typst's
  debug units keep their names.
- Ranking the losses: closure refusals (9 × 76 ms median), resting
  links whose plain proof declines (18 × 26 ms), paused links (41 ×
  4 ms, the cost of recording the cache), against 7 patches (−69 ms
  median).
- Which crates were rebuilt does not predict the outcome: typst-library
  edits patched (3 of 13) as well as refused, and small edits also
  refused on the closure (steps 5 and 26).
- Running the full link's `load` beside the attempt is not safe as
  `load` stands: it records input notes in the cache recorder, orders the
  dependency list and prints warnings, all of which a patch that
  succeeds must not see.
- Tried anyway, unsafely, to measure it (reverted). With `load` started
  as a pool job when the attempt starts (`in_place_scope`), the replayed
  closure refusal's fastest runs went from 246 to 241 ms (full link ~190).
  The input proof grew from 40 to 59 ms and the time before ICF from 110
  to 103 ms: the hashing already fills the cores (4 performance + 6
  efficiency here), so the load mostly takes CPU from it. With `load`
  joined to `patch` after the proof (`par.join`), the median was 8 ms
  lower and an early decline ("the edit replaces ... placed code") was
  unchanged. A design that pays would also need `load` cancellable,
  since a null link or a patch otherwise waits for it, and warnings held
  for replay. Not worth it for 5-10 ms a refusal.
- Hashing less: a final Mach-O link reads nothing of an object's
  `__DWARF` sections but the source path its debug map names, and 88% of
  the rewritten rlibs' bytes are those sections. Incremental and resting
  final links now hash a 64-bit object without their contents
  (`bald-macho-sans-debug`: every other byte, each left-out section's
  place and length, and the source path; its own domain tag), switched on
  by the driver before anything is hashed. Such hashes are kept out of
  the shared digest store, copy hashes and the streamed `unchanged`
  proof, which hash whole bytes; `-r` links, which copy DWARF, hash
  whole. An object whose debug sections alone changed is unchanged to
  the link: its debug map entry keeps the object's old mtime, as an
  object rewritten with identical bytes already did. A first build of
  this missed every rlib: `archive::hash` hashes each member with its
  BSD inline name (`#1/N`, rustc's on macOS), so the bytes did not start
  with the Mach-O magic. Counting the name as bytes between members
  instead broke copy hashes (`bald-input-archive-copy-proof`), which
  take the raw hash of the whole physical member from the copy; so the
  member hash reads the name's length from the header and hashes the
  name as it is before the object (`hash_named`). On the replayed closure
  refusal, `relink-check` went from 41 to 21 ms and its faults from 52k
  to 12k.
  Paired typst series (75 steps, against the build before it): incremental
  total 13.54 s against 14.27 s (0.949; median step 0.971), full arms
  within 0.6%, outputs equal at every step. Incremental ÷ full went from
  1.070 to 1.010. Cheaper attempts kept the ledger from pausing: 21 links
  patched (median 119 ms) against the baseline's 3, which spent 34 links
  paused because patches had lost.
- Reaching a closure refusal (replayed, `--stats` marks inside the patch):
  after the input proof it took ~50 ms. The plain-byte proof, which
  declines on such edits, took 14-19 ms, mostly reading and decoding the
  snapshot that the general patch needs anyway. `StateView::parse` took
  18 ms at one CPU against 3.5 ms with the state cached: the state had
  left the page cache, and its read-ahead was issued only just before.
  Read-ahead advice for the changed atoms then waited 8 ms at 0.2 CPUs.
  The closure itself took 2 ms. Now the driver asks for the state and the
  snapshot to be read ahead from another thread when an attempt starts,
  beside the input proof, and the atoms' advice is given from another
  thread. The state took 3-7 ms, the refusal came ~25 ms sooner, and the
  replayed closure refusal's median went from 284 to 239 ms (an early
  "replaces placed code" refusal, before the state is read, unchanged).
- Why typst's closures were large. The refusals were first read as
  objects whose shape changed; they were resting links ("N more links
  before retrying patches"). With resting off, a series came out at
  1.036 with 24 closure refusals, so resting stays. On a replayed step
  whose two full links define the same symbols (no new live code), 7
  changed objects pulled 213. Three places followed references from
  code dead stripping drops: `place::prepare` pulled the definer of every
  undefined name whose record had no address; the stale check took its
  candidates from `refs`, which keep references only dead atoms made
  (`DEAD_REF`); and the up-front `dropped_closure` recursed through those
  definers. Now `prepare` pulls a stripped definition only if a live atom
  of the changed object refers to it (`live_references`), the stale check
  reads `live_refs`, and `dropped_closure` is gone (the retry after
  `More` pulls what live atoms name). That step patched in 113-119 ms,
  against ~470 ms before (place 211 ms at 1.6 CPUs), with the same
  defined, undefined, exported and debug-map symbols as a scratch link.
  The smaller patch also showed a symbol-table bug: `Freed::stale`
  dropped every name addressed inside a changed atom, including other
  objects' private names folded into the changed object's coalesced
  literal (`_anon.….llvm.…`); a name whose live definer did not change
  now stays. Tests: `dead_code_patches.rs`.
  Paired typst series (75 steps, against the read-ahead build): no
  closure refusals (10 before), 37 patches against 17, outputs equal,
  but incremental total 13.81 s against 13.79 s (1.002; median step
  0.991). One step (73) lost 884 ms: a 1,170 ms patch against a 286 ms
  full link. Replayed, rustc had moved 7,761 live definitions out of the
  2 changed units into 160 members the image never linked, so the
  closure was real: 162 objects, 151 MB of 1.61 GB (under the 15%
  bound), but only 6.4 MB of it not debug info and 3.4 MB of code. The
  final `prepare` took 120 ms, finding the closure ~55 ms, tables 85 ms
  and linkedit 46 ms, all at 1.2-1.4 CPUs (replay ~500 ms; the series
  run faulted twice as much on cold members). Neither byte bound sees
  it: the object-byte bound counts DWARF, and the placed-code bound
  runs only on the edit's own objects. The other 33 patches gained
  1.2 s net. Advancing past taken entries in `Gone::claim_same` changed
  nothing measurable (reverted).
- Step 73's patch, timed inside (replay, warm): two `prepare` rounds
  that return `More` 44 ms, the final `prepare` 115 ms (its serial
  placement loop 52), `selection::retained` 36, relocate 23, tables 85
  (`clear::fill` 37, export trie rewrite 33: lookups 10, decode 8,
  encode 12), linkedit 57. The closure held 108k of the image's 563k
  symbols against 18k for a patch that won; per symbol a patch costs
  several times what a full link does. `Overlay::fill` made a 16 KiB
  page per call, once per freed atom: two static pages took `clear::fill`
  to 6 ms. A third bound (`incremental_patch_pays_symbols`: over 20k
  symbols and 8% of the image's) is checked after each round's parse,
  before placing; the step declines and links in full in 286-299 ms
  against a 280-340 ms full link (was ~500). Paired typst series (75
  steps, against the build before): incremental 13.12 s against 13.85 s
  (0.947), full arms within 0.8%, incremental ÷ full 0.974, outputs
  equal. 7 links declined on symbols (49k-110k, 8.7-19.7%): step 73
  (296 ms against a 1,024 ms patch), step 4 (261 against a 364 ms patch;
  full 184) and 5 the baseline linked in full too. A declined attempt
  still costs 70-150 ms before the full link.
- Other projects (paired series against the build before the live-only
  closures, December 18-19): rust-analyzer 0.952 (patches 47 to 64,
  closure refusals 10 to 0), ruff 0.997. A rust-analyzer replay
  (`~/bald-bench.noindex/replay-ra`, `wrap.py` matching `rust_analyzer`,
  Cargo's new layout's output name) showed a fixed cost per patch:
  `selection::check`'s reachability proof walked a million references
  twice, serially (55 of 84 ms); one parallel pass resolving them to
  provider indices took it to ~40. Its export trie (259k names) is
  decoded and re-encoded whole when any entry changes (~50 ms; the
  encoder is the full link's, already parallel).
- `--stats` now prints `patch closure: N objects, M of T symbols`. Series
  patches broke even near 24k of 1.03M symbols on rust-analyzer (every
  closure of 25k and more lost), between 3.5k and 14.7k of 291k on ruff,
  and past 28k of 563k on typst (48.6k lost): no share fits all three. A
  2.5% bound gave rust-analyzer 0.955 but typst 1.046 (its 2.5% patches
  won by 75 ms; declined, 45 ms lost). For a time the closure's symbol count was
  the Mach-O edit size in the replace-spaced record (`large_symbols`):
  a patch slower than the full link by more than 50 ms is remembered,
  closures as large are not tried but every 32nd, and the static bound
  is back at 8% (5k floor). Against the 2.5% build: typst 0.983,
  rust-analyzer 0.976 (learned at 27.4k after a 105 ms loss), ruff
  1.001. Declines that came late in a rust-analyzer series (steps 83 and
  99) cost 450-586 ms against a 280 ms full link: after any decline, the
  full link's parse ran at ~2 CPUs instead of ~3.9, in both builds, and
  slower still there; replayed, the same declines took 361-386 ms with a
  normal parse.
- The learned limit is a stopgap: the fixed cost per patch (rust-analyzer
  ~130 ms, typst ~110) sets where every project breaks even, so the plan
  is to take out the parts of a patch that grow with the image, then set
  one static symbol share. `--stats` splits the patch into
  `patch-selection` (the reachability proof), `patch-closure`,
  `patch-retained`, `patch-body` and `patch-exports`. First the export
  trie: an incremental output's trie is slotted
  (`bald_macho_dyld::encode_exports_slotted`: the root in a 256-byte
  slot with 5-byte child offsets, the last eight bytes the length encoded
  whole and the length in use), and a patch rewrites only the nodes on
  the changed names' paths, appended at the length in use, inside the
  room the link-edit data keeps (`bald-macho-trie-splice`); the strong
  overrides are looked up per weak dylib export. Appending after the
  room's zeros instead outgrew it every patch and moved the link-edit
  data after it (linkedit 30 to 45 ms). It encodes whole when a weak
  export turns strong or goes, the root outgrows its slot, or the trie
  passes twice its length encoded whole. rust-analyzer replay 2→3 (13
  changed exports): patch-exports 57 to 7 ms, patch 235 to ~165 ms,
  exports equal to the whole encoding's (`dyld_info -exports`).
- Next the reachability proof (`selection::check`, `retained`), which
  read every archive's members' symbol tables and resolved a million
  references (rust-analyzer 38 ms: mapping and parsing 7, scans 7, the
  provider map 13, serial, edges 10). `bald-macho-incr-retention` now
  proves it first from what the state and snapshot hold: the state's
  resolved references and definers, the snapshot's hashes of what each
  left-out member defines (`Changes.archives` for changed archives), and
  the changed objects' symbol tables. It may prove less than the full
  proof, which then decides, but never more: run beside the full proof
  over the rust-analyzer series, the 35 proofs agreed. A gone member is
  not in its archive any more (`changed_objects` calls a member gone
  only then), so its names are not left out; counting them failed every
  proof where rustc moved items between codegen units. Renames do not
  matter to it. rust-analyzer replay: patch-selection 46 to ~17 ms (2→3),
  patch-retained 46 to 11 ms (0→1).
- `patch-linkedit` (~26 ms on rust-analyzer) walks the whole symbol
  table serially; its loop over the locals took ~10 ms. Checking in
  parallel first which entries could be stale (most lie in no changed
  atom and need no name) did not change the phase's time, and was
  dropped.
- With both in (December 19 series against the build with the learned
  limit, outputs equal): rust-analyzer 0.894, typst 0.977, ruff 1.000.
  Patches now cost ~60-100 ms and 5-8 ms per thousand symbols on all
  three, and lost to their full links from ~8k of 291k symbols (ruff,
  2.8%), ~27k of 563k (typst, 4.8%) and ~27k of 1.02M (rust-analyzer,
  2.7%). A decline adds 42, 111 and 136 ms to the full link, so a patch
  should run while it loses by less. Over the three series' patches a
  6% bound cost nothing more than declining exactly those would, 8%
  67 ms, and 5% or less declined winners. The learned limit is gone; the
  static bound is 6% (5k floor), checked first against the changed
  objects' symbol counts from their load commands, before they are
  parsed (a typst decline spent ~40 ms parsing and selecting).
  Against the learned limit's build: rust-analyzer 0.990, typst 0.971,
  ruff 0.979, full links unchanged, outputs equal; from before the
  splice, about 0.885, 0.949 and 0.979.
- A decline still adds 70-350 ms to rust-analyzer's full link when it
  comes after `patch-load` has started work: that link's parse then ran
  at 1.2-1.8 CPUs (50-160 ms against ~40 at 3.9), and sometimes
  `macho-commands` waited 100+ ms at under one CPU. Declines before it
  (the paused attempts) parsed in ~22 ms at 3.4-3.9 CPUs. What the patch
  started was suspected, but a replay forcing a decline at the closure
  bound (a temporary hook) parsed in ~22 ms at 3.5-3.8 CPUs with or
  without the output clone (`prepare_signed_patch`) and the read-ahead
  of the output's ranges, and in 22-42 ms at 2.1-3.7 CPUs under a
  10-slot jobserver pipe (`replay.py` with `REPLAY_JOBS=10`, as Cargo
  passes one). There a late decline adds ~60 ms (the relink check and
  the patch's setup); the rest needs the series' conditions, a build
  that just wrote the inputs. Not found yet. Also open: 12 of
  rust-analyzer's 100 links decline because an archive's new member
  defines a thread-local's `__RUST_STD_INTERNAL_VAL`, which the image
  imports (`changed_objects`).
- Both followed up (December 19). The thread-local declines were the
  state's import table, which also holds the image's own names with a
  GOT or thread-local pointer slot: a `thread_local!` key rustc moved to
  a new codegen unit looked like a dylib import. Names the image defines
  now go to the later check, which allows them when their old definer is
  replaced (23de0d303d). Of the 12, most then declined on the 6% bound;
  rust-analyzer patched 71 links of 100 against 68.
- The slow full links after a decline were mostly not the patch's work:
  links declining before any of it (command line or manifest changed)
  parsed in ~83 ms at 1.3 CPUs, while the full arm, the same inputs
  just written, never did. The incremental arm started reading the state
  and patch snapshot ahead (140 MB) as the link began; after a large
  build they were out of the cache, and the parse read its inputs under
  those reads. A build without that read-ahead parsed those links fast
  but lost more in `patch-load` (incremental total 1.054). Started
  instead once the output proof passes (`ResizeProof::output_proven`,
  still before the inputs are hashed), the early declines parsed fast
  and patches kept their speed: incremental total 0.990 (6cb012a2b7).
  Deferring the read-ahead of the output's tables (`read_ahead_apart`)
  until after the early symbol bound lost: patches slowed (10.8 s
  against 10.1 s over 71) and declined links were no faster (1.029).
  Late declines' parses still run at ~1.6-2.3 CPUs.
- Late declines reproduced: `~/bald-bench.noindex/replay-ra/chain.py`
  (outside Git) links captures in a chain (2 in full, 3 patched, then 2
  again, which declines after `patch-selection`), and `REPLAY_PRESSURE=11`
  touches 11 GB in another process first, which pushes the state and
  output out of the cache as a large build does (on a 16 GB machine;
  `purge` needs root). There the full link parsed in ~64 ms at 1.7 CPUs;
  declining at the patch's start, ~40; without any read-ahead, ~28, but
  `patch-load` took 112 ms against 35. The read-aheads (`F_RDADVISE` of
  the state, the output's tables, the changed atoms) were still reading
  when the patch declined, and advice cannot be withdrawn. They now give
  advice 8 MB at a time, reading the previous chunk's last byte before
  the next (so at most two chunks are in flight), and stop at
  `bald_macho_incr_read_ahead::cancel`, which the driver calls on every
  decline. Under the same pressure the parse took ~32 ms at 3.3 CPUs and
  patches kept their time (~150 ms on 2→3). The series run found no
  cold cache (late declines parsed at ~43 ms in both arms): incremental
  0.976, patches equal, outputs equal. Still slower under that pressure,
  in any incremental full link: `macho-symtab` (~85 against ~30 ms), the
  inputs' symbol tables read cold; ~10 ms in the series.
- `macho-commands`, which waits for the link-edit writer (one thread's
  `pwrite`s of ~144 MB on rust-analyzer), sometimes waits 50-340 ms at
  under one CPU against ~17 ms. It does so in the full arm as often as in
  the incremental arm, and after large builds: no step that compiled
  fewer than 3 crates had such a wait, 5 of 49 that compiled 3-11 did,
  and 10 of 27 that compiled more (December 19 series). That points at
  the system throttling writers while the build's own writes drain, not
  at a patch or a decline; left alone.
- The `macho-symtab` wait under pressure was the export trie: its
  encoding, which runs beside relocation, loads the cached trie from the
  reuse store (`.macho-reuse`: up to three tries of ~33 MB on
  rust-analyzer), hashing it straight from a cold mapping a page at a
  time. It finished at ~70 ms against relocation's ~40, and the wait
  counted in the next phase. `Store::load` now advises the whole record
  in first (`madvise(WILLNEED)`, records from 1 MB): under the same
  pressure the encoding finished at 37-42 ms, `macho-symtab` took 33-37
  against ~59, and the late-decline link ~330 against ~357 ms; warm,
  unchanged.
- Tried for the link-edit writer's waits: preallocating the output
  (`F_PREALLOCATE`). Standalone, after 4 GB of unflushed writes, a fresh
  265 MB file wrote in 120-350 ms, preallocated in ~80 (after a 45-90 ms
  allocation; writes during it wait). Space preallocated past the final
  size stays allocated. Preallocating the image part when layout ends
  (its size is exact there) helped the 4 GB replay, but not the series
  (full arm 1.006, as many waits); preallocating the link-edit data once
  its size is known made the waits worse, the writers waiting on it.
  Dropped; the link-edit data is sized only as its writers start.
  Writing the link-edit data in parallel 8 MB pieces (one `pwrite` per
  piece now, the string table 85 MB) took `macho-commands` from a median
  of 30 to 10 ms after 4 GB of unflushed writes, but the link as a whole
  took longer (300 against 272 ms): ~15 ms more passed after the last
  phase. The system lets a build's worth of writes drain at its own
  pace, and reshaping ours moves where the link waits. Nor are there
  bytes to leave out: 4 MB of the incremental image's 137 MB of link-edit
  data are zero pages (its image padding is already skipped). Left alone.
- Declines of the 12-19 series, by cause. "The command line changed in
  more than its codegen units" (ruff 8, rust-analyzer 7) is always a
  dependency-graph change: the binary's own metadata hash (its output
  path) changes, and the renamed rlibs hold 16-80% of the input bytes
  (3% once). Every symbol of those crates is renamed, past the 6% bound;
  nothing to gain. Symbol-bound declines pay relink-check, patch-load and
  usually patch-selection (the closure rounds exceed the bound): 70-150
  ms over the link in full on rust-analyzer. Tried: keeping whether a
  re-placing patch was ever made, and counting "foreseen" (size)
  refusals as any others once one was, so that typst's two large edits in
  a row would not rest 16 links (its edits before and after patched).
  typst incremental went from 12.41 to 13.40 s (1.079): the links after
  each pair were large too (steps 11-22: 630 of 1,560 MB of objects
  changed), each now tried and refused, and the links skipped by ordinary
  backoff keep the incremental layout where resting ones do not. The
  rest was right; dropped.
- Every Mach-O patch decodes the patch snapshot first (rust-analyzer's
  15 MB: 6-8 ms on one thread, checksum and many small vectors), after
  the input proof, which used x3-6 of twelve cores. It is now read and
  decoded on another thread from `ResizeProof::output_proven`
  (`bald-macho-patch-snapshot-ahead`), and the plain proof and the
  placer take it. Replay pairs 2-3 and 3-2: patch-load 16-21 to 11-12
  ms, patches 139 to 135 and 150 to 147 ms; relink-check unchanged.
- Size declines, measured (rust-analyzer replay 0-1, declined on the
  symbol bound): 298 ms against a plain full link's 230. Of the 68 ms,
  relink-check (30) is no loss: a patch that is made pays it too (pair
  2-3 changes as much, 550 MB in 146 files), and the full link records
  the hashes it made. A link with the cache but no incremental layout
  costs as much as one with it (282 against 277 ms, fresh cache): the
  cost is the cache's. What only a decline pays is ~20 ms: patch-load (~9)
  and finding the changed objects (~8-11). Tried: parsing the state
  without its checksum (5-6 ms) and checking it only once the bounds
  pass. Declines took as long and patches longer: the checksum's threads
  were what faulted the state in, and the work after it faulted it
  serially instead. Dropped. A retried closure's pulled objects are now
  costed from their symbol tables' load commands before they are parsed,
  as the first round's are.
- Cold rounds: in about one replay round in three the state had been
  pushed out of memory (7,500 major faults by its checksum) and
  `ObjectNames::read` took 16-27 ms in ~100 faults. The object records
  (392 KB) and the span of names they use (1.2 of 89 MB, at the end) are
  now read with `pread` first: 5-6 ms. `madvise(WILLNEED)` faulted them
  one at a time (9.5 ms); advising the whole names table read 87 MB.
  The plain proof also stalls in such rounds (15-17 against 2.5 ms),
  on the output's pages.
- The series' wall times exceed a patch's last phase by ~15 ms, in full
  links too. It comes before `main`: after even 0.5 s idle, exec to main
  took bald ~14 ms and a tiny C program ~8, against 2 ms back to back.
  bald's extra is dyld's 88k rebase fixups over `__DATA_CONST` at idle
  clocks; under a build the CPU is busy and it is ~1 ms. A harness
  artifact both arms pay; the release to the build after the output is
  written takes 0.5 ms.
Replay harness: `~/bald-bench.noindex/replay` (outside Git) keeps each
captured link's inputs and arguments (a linker stand-in, `wrap.py`)
and links one capture incrementally, then the next. It must wait about
3 s after the base link before rewriting inputs, or the base link's
cache is not compatible.

Series bench artifact (fixed in 0f65856108): Clang runs the script as
the linker, and the arms run one after another in rotating order. After
a 20-second typst compile on a 16 GB Mac, ~0.9 GB of the link's unchanged
inputs had left the page cache (file-backed pages ~5.0 GB against ~5.9
before the second arm). The first arm read them back from disk: parse
below one CPU, even `dylibs`, and 450-1100 ms instead of ~190. Nothing
else used the CPU (`ps` before each arm), and `sync` first did not help.
The script now reads every input once, untimed, before the arms. A real
build pays that read in its link whichever linker it runs.

The typst series' target directory grew by ~150 GB a day (a build-script
directory with its output per rebuilt commit) and filled the disk twice.
60ef59e8b5 kept each package's newest four build directories; that
matched nothing in Cargo's newer `build/<package>/<hash>/` layout, and
when ac75f3e80c made it match, it deleted directories still in use (a
package has several) and Cargo rebuilt ~130 crates a step, changing what
the series measures. Runs between ac75f3e80c and 5cb6f44e81 are void.
The growth was rustc's per-codegen-unit objects beside each rlib on
macOS (13,315, 4.4 GB, beside typst-library's), new names every compile:
5cb6f44e81 deletes only those older than their rlib.

Two other changes from that evening:
- The state and tables are now read ahead only for the general patch,
  and asynchronously (`F_RDADVISE`). A plain patch after a patch went
  from 60 to 21 ms. A cold patch-load went from ~100 to ~82 ms.
- An experiment warmed the patched image and state after the link
  (3e9d4a216e, reverted). Its message claims the general patch's load
  fell from 70-150 ms to about 20 ms. The series did not show that, and
  the extra reads slowed the following arm.

### ruff's full link against Wild (Ryzen 9 7950X3D, 2026-12-15)

The series' full links of ruff (157 MB output) took Bald 85 ms against
Wild's 77 ms, though Bald wins rust-analyzer, typst and CMake. A
`--reproduce` capture of the link, replayed with `scripts/bench_exec.py`
in alternating order (15 runs each, medians, Bald at 24ed13910a with
`--no-incremental --cache=0`):

| | fresh output | over an existing output |
|---|---:|---:|
| Bald | 87.8 ms | 83.2 ms |
| Wild (default, 32 threads) | 113.8 ms | 74.3 ms |
| Wild on Bald's 16 CPUs (`taskset -c 0-7,16-23 --threads=16`) | | 67.0 ms |
| Mold | 183.2 ms | 149.1 ms |

Bald wins with a fresh output. A relink writes over an existing one, which
Wild updates in place (no truncate): that saves Wild 40 ms and Bald 5 ms.
Like for like (pinned Wild, existing output) the gap is 16 ms:

| | Bald | pinned Wild |
|---|---:|---:|
| startup / thread pool | 3.7 ms | 0.8 ms |
| expand + extract / open + load inputs | 15.6 ms | 6.3 ms |
| resolve + gc / resolve + section resolution | 7.0 ms | 7.6 ms |
| layout (Wild's includes its GC graph walk) | 21.5 ms | 15.2 ms |
| write (Wild's: data, build ID, flush and unmap) | 34.0 ms | 36.5 ms |

`perf stat` (10 runs): Bald 892 ms of CPU and 3.31 G instructions (IPC
0.76), pinned Wild 801 ms and 3.55 G (IPC 0.91). User-space cycles are
close (2.96 G against 2.85 G); the kernel is not (1.38 G against 1.03 G).
Zeroing fresh pages (`clear_page_erms`) is 15% of Bald's kernel cycles and
leads the input-reading window, but turning transparent huge pages off for
the process made Bald 9 ms slower (92.5 ms). Turning off the comparison
of reused output pages before stores (`bald-output-compare-policy`) saved
1.4 ms. The clock reads `read_hpet` (3.6% of samples) are this host's
HPET clocksource. What remains is reading and extracting the rlibs (2.5 times
Wild's wall time there) and layout.

### A full link run alongside the patch attempt: estimated, not built (2026-12-15)

Refused attempts cost the four series 4.5 s, so a full link that starts
with the attempt, and is dropped if the attempt patches, looked like the
fix. Before building it, the series replay measured the cost on Bald at
24ed13910a. An extra arm linked each step's inputs incrementally while a
`--no-incremental` link of the same inputs ran alongside it. Patches took
that arm's (contended) time, scaled to start the full link DELAY ms into
the attempt. Each fallback took the slower of the attempt and DELAY plus the
full link's work before writing, then the write. An attempt refused before
DELAY starts the full link at once, as now.

| series | delay 0 | 15 ms | 30 ms | 60 ms |
|---|---:|---:|---:|---:|
| ruff (100 steps) | +15.1% | +2.2% | +1.3% | +0.6% |
| rust-analyzer (first 29 steps) | +18.2% | +9.1% | +7.7% | +5.6% |

A full link alongside slowed ruff's patches by a median 6.8 ms and
rust-analyzer's re-placements far more (0.99 s over its first 29 steps),
which costs more than the overlapped refusals save. On 16 CPUs the two
compete for the same cores and memory bandwidth; smaller machines would
fare worse. Making the attempt itself cheaper (`replace-prove` hashes every
member of each rewritten rlib, 47-70 ms on rust-analyzer and typst; the
reach computation takes 23-53 ms more) would help patches and refusals
alike.

### Wild on full links over an existing output: four links (2026-12-15)

`--reproduce` captures of the series' final links (ruff, rust-analyzer,
typst, CMake Debug), replayed with `bench_exec` (10 runs each, medians, Bald
at b032b8cbe0, `--no-incremental --cache=0`; Wild pinned = `taskset -c
0-7,16-23 --threads=16`):

| link | Bald fresh | Wild fresh | pinned Wild fresh | Bald existing | Wild existing | pinned Wild existing |
|---|---:|---:|---:|---:|---:|---:|
| ruff | 88.8 | 111.6 | 85.4 | 84.7 | 77.0 | 71.0 |
| rust-analyzer | 195.7 | 271.5 | 210.1 | 189.0 | 193.7 | 181.8 |
| typst | 320.4 | 547.2 | 456.5 | 325.2 | 409.0 | 410.5 |
| CMake | 78.3 | 127.8 | 93.3 | 77.3 | 91.3 | 80.4 |

Bald loses only on the smaller Rust links over an existing output: ruff to
both Wilds, rust-analyzer to pinned Wild. On ruff, by phase against pinned
Wild: startup +2.9 ms (input pricing 1.6 ms, serial below 512 inputs; fork
1.0 ms), expand + extract + resolve +6.4 ms, GC + layout +8.6 ms, write -2.5
ms. Bald averages 10.7 busy CPUs of its 16 against Wild's 12, and uses 11%
more CPU. Its last ~6 ms unmap the output on one or two threads (bound by
the dirty-folio lock; Wild's flush and unmap takes 9.8 ms).

Ruled out on ruff and rust-analyzer: mimalloc purging (`MIMALLOC_PURGE_DELAY=-1`,
no change), the reused-output comparison (-1.4 ms), transparent huge pages
(off: -1.4 and -0.8 ms; Bald then touches 215 MB against Wild's 106 MB, but
the extra 4 KiB faults cost what the zeroing saved), explicit `--threads=16`
or `12` (more threads are created, 30-34 against 24, and the link is 3-5 ms
slower). The default route creates 24 threads, Wild 16; each new thread's
first allocation faults a fresh mimalloc segment in as a huge page.
(An earlier "THP off is 9 ms slower" came from a Python wrapper's start-up,
not Bald.)

### Full links over an existing output: tail, widths and idle workers (2026-12-15)

Same four captures and timing as above, 12 runs each.

- Tail. The last ~6 ms of ruff's link are the output's unmap on two
  workers (`discard_pages`), bound by the file's dirty-folio lock. Dropping
  pages inside the build-ID digest tasks, or hashing and dropping chunks
  during the copy (the streaming route's `ChunkGate`, enabled for every
  reused output), left ruff, rust-analyzer and CMake level and made typst
  15 ms slower: every worker then spins on that lock
  (`native_queued_spin_lock_slowpath`). Wild's flush and unmap is 9.8 ms
  of the same link, so Bald does not lose here.
- Width. ruff and rust-analyzer take the single-pool route: Bald places
  itself on the large-cache CCD (8 cores, 16 CPUs), starts from the 8
  physical cores, adds 4 SMT siblings for an SMT-worthy shape (12), and
  `single_workers` keeps `widths.wide` (12). 14 or 16 workers were slower on
  all four links (ruff fresh 92.8 / 100.7 / 107.3 ms; rust-analyzer fresh
  198.5 / 205.7 / 211.8), against Wild, which gains from 16 threads on the
  same CPUs. From 12 to 16, cycles grow 26%: idle workers (+170M), page
  zeroing for the new threads' memory (+139M), the rest from SMT siblings
  sharing cores. Bald does not scale onto SMT siblings; Wild does.
- Idle workers. Bald reads the clock ~9,500 times a link (Wild once), on
  this host a syscall (HPET clocksource). Almost all come from rayon's
  `idle_wait` in its contended window (64 pauses, then a clock read).
  Turning that window off, or reading the clock every 32nd wait, was level
  (ruff, typst, CMake) or slower (rust-analyzer reuse +8 ms): as found
  before, idle-time clock reads cost CPU, not wall time.

### ruff's layout against Wild's (2026-12-15)

ruff's layout is 21.5 ms on 12 workers (about 262 ms of CPU), against 15.2
ms for pinned Wild's, which includes its GC walk. In order: prepass, GC mark
and packing (~2 ms), the grouped string merge (scan 5.0, names 0.3, dedup
1.5, fragment tables 2.4 ms, the last on 2-6 threads), the relocation scan
with GOT relaxation (~5 ms), `.eh_frame` parsing (~1 ms), ~3 ms of rayon
work, then local symbols (~2 ms). Every step but the tables keeps all 12
workers busy, so the gap is work.

- String merging: 9,061 inputs, 55 MB, 757K fragments, 189K unique (29 MB
  out). The scan is ~60 ms of CPU, 73% of it hashing each string twice
  (`scan_merge_string_hash::<true>`) and 20% recording it. Wild's split and
  hash (memchr, foldhash) costs about the same. The second hash is what lets
  dedup skip byte comparisons, which would reread the input. Not the gap.
- Relocations: Bald reads them in GC (`gc_pre::file_pre` during extract,
  the GC phase) and again in layout (`reloc_scan_loop::scan_sections` ~33
  ms of CPU, `classify_gotpcrel` ~10). Wild reads each live section's
  relocations once, in its GC walk (`load_object_section_relocations`, ~38
  ms of CPU), and does layout's bookkeeping there. By function groups,
  Bald's GC and layout take ~290 ms of CPU against Wild's ~145.

### The relocation scan against `bin_finish` (2026-12-15)

Layout runs `scan_pre` beside `bin_finish` (`bald_join::ordered`). Timed
with one `Instant` around each side and nothing else (per-section atomic
counters from 12 threads had doubled the scan's time, to 7.6 ms on ruff):

| link | scan | bin_finish |
|---|---:|---:|
| ruff | 4.1-4.5 ms | 3.2-4.3 ms |
| rust-analyzer | 8.7-9.2 ms | 4.4-5.0 ms |
| typst | 6.0 ms | 6.0 ms |
| CMake | 2.9-3.4 ms | 2.8-3.1 ms |

The scan is on the critical path only on rust-analyzer (about 4 ms). On
ruff, half of the scanned relocations are `R_X86_64_GOTPCREL` against
non-interposable globals (rust-analyzer: 54%), 31% `PC32` against locals,
7% absolute against locals. Skipping the local PC-relative ones before any
per-relocation work (output identical), or skipping the GOTPCREL byte
classification (bigger `.got`, timing only), each left the scan within
0.2 ms. Its user code runs at 0.71 instructions per cycle. A digest of the
relocations worth scanning, filled by the GC pre-pass (a design is in the
2026-12-15 session notes), can only remove what those two did.

### Overlapping layout steps, and SMT (2026-12-15)

Layout already keeps its 12 workers busy, so running independent steps at
once buys only its idle gaps, and those are small.

- The relocation scan beside the merge-string prescan: `bin_core` ran the
  placement pass and `scan_prepare` together, then the export check and
  `scan_pre`, while `prescan_merge_with` went on; `bin_finish` ran alone
  after. Outputs were byte-identical on all four captures; timing was level
  on every one (ruff 83.2 against 83.3 ms reused, rust-analyzer 188.8
  against 186.7, typst and CMake within 2 ms). The placement pass's tasks
  were starved by the merge's in the shared pool, so the scan still started
  only as the merge ended. Not landed.
- 16 workers with the idle workers' spin window off (they yield instead):
  still slower than 12 (ruff fresh 97.2 against 92.4 ms, rust-analyzer fresh
  208.7 against 198.2). Spinning siblings are not why Bald loses throughput
  on SMT; Wild, which touches a third to a half of Bald's memory, gains from
  16 threads on the same CPUs.

### Bald against Wild on ruff is a scaling gap, not a per-core one (2026-12-15)

The ruff capture over an existing output, `bench_exec` medians:

| CPUs (taskset) and threads | Bald (`--threads`) | Wild (`--threads`) |
|---|---:|---:|
| 4 cores, 4 threads (0-3) | 123.9 ms | 138.1 ms |
| 4 cores, 8 threads (0-3,16-19) | 105.2 | 103.9 |
| 8 cores, 8 threads (0-7) | 91.3 | 86.1 |
| 8 cores, 16 threads (0-7,16-23) | 83-90 | 72.2 |

Per core, Bald is faster. It gains 1.36x from 4 to 8 cores where Wild gains
1.60x, and nothing from SMT siblings past 8 workers where Wild gains 16%.
Cache traffic is close (`perf stat`, 8 runs: DRAM fills 13.5M against
12.2M, L2 misses 21.1M against 19.5M, cycles 4.36G against 3.91G).

By phase from 4 to 8 to 16 threads (ms): expand 14.4 / 8.7 / 6.1, extract
14.6 / 10.9 / 10.0, resolve 14.6 / 5.0 / 4.7, layout 30.8 / 22.5 / 22.1,
write 41.2 / 34.7 / 34.2. Inside layout (markers from its start, 4 / 8 /
16 threads): `bin_core` with `scan_prepare` ends at 15.8 / 11.2 / 10.9,
`bin_finish` beside the relocation scan at 21.0 / 15.8 / 15.5 (the scan
5.1 / 4.6 / 4.3 ms, `bin_finish` under 2), `prepare_tail` 3 ms at every
width, `assign_addresses` 5.3 / 3.6 / 3.3.

The relocation scan shows how: its files' summed scan time is 19-22 ms
on 4 threads and 40-43 ms on 16, so each relocation costs ~25 ns alone on
a core and ~52 ns with 16 threads on 8 cores; no file takes over 0.8 ms.
Layout's CPU time grows from ~111 ms at 4 threads to ~249 ms at 16 for
the same wall time. The levers are per-thread throughput under SMT
(latency-bound loops: prefetching, smaller per-relocation footprints) and
the steps that do not shrink at all (`prepare_tail`, parts of `bin_core`).

### Where the scaling gap sits (ruff, 2026-12-15)

Same capture, 8 cores (`taskset -c 0-7`) against 8 cores with SMT (`0-7,16-23`),
medians in ms:

| | Bald 8 / 16 threads | Wild 8 / 16 threads |
|---|---:|---:|
| start through resolution (Wild: through section resolution) | 30.0 / 26.5 | 16.9 / 14.6 |
| layout (Wild's includes GC) | 22.5 / 22.0 | 19.9 / 16.2 |
| write | 34.7 / 34.2 | 44.2 / 37.7 |

From 8 to 16 threads both spend ~52% more cycles (`perf stat -M PipelineL1`:
SMT contention 13% for Bald, 17.5% for Wild; memory-bound backend 41-46% for
both). Wild turns them into 14 ms; Bald into 4-7. Bald's write is at its
floor already on 8 threads, and faster than Wild's at both widths. The
gap is the front end (12 ms at 16 threads) and layout (6 ms), whose phases
do not speed up past 8 threads.

Prefetching the relocation scan's lookups (16 relocations ahead: the
symbol's global id and symbol entry; 8 ahead: its flags) did not speed it
up at 4 or 16 threads (5.0-5.3 against 5.1-6.8 ms, 4.1-4.5 against 4.3-4.6):
those reads are not what holds it.

### Full links over an existing output: memory traffic and stragglers (2026-12-15)

Per-thread work, not the number of workers, separates Bald from Wild on
ruff. With one thread, Bald's front end does about 20% more work than
Wild's (expand + extract + resolve + GC 124 ms against Wild's ~105 ms
up to layout), layout 87 against 127 ms and the write 160 against 307 ms.
At 12 workers the same functions retire the same instructions at half
the IPC (`perf record -e cycles,instructions`, 1 against 12 workers):

| function | IPC, 1 worker | IPC, 12 workers |
|---|---:|---:|
| `scan_sections` | 1.86 | 0.82 |
| `apply_relocations_loop` | 2.49 | 1.22 |
| reloc scan | 1.92 | 0.77 |
| `memmove` | 0.54 | 0.20 |
| build-ID digest | 0.32 | 0.04 |

Bald runs on one CCD, whose fabric link caps its DRAM traffic. The memory
controllers' CAS counts (`amd_uncore`, `amd_umc_*/umc_cas_cmd.{rd,wr}/`,
64 bytes each, system-wide during one link) per ruff link:

| | DRAM read | DRAM write |
|---|---:|---:|
| Bald | 1.85 GB | 0.60 GB |
| Wild, pinned to the same CCD | 1.38 GB | 0.31 GB |

By phase (1 ms intervals; boundaries within a millisecond): Bald's front
end to the end of GC reads 503 MB and writes 155 MB against Wild's 272 and
39 up to its layout; Bald's layout 488 and 188 against Wild's 345 and 67;
the write 869 and 259 against 790 and 204. Peak anonymous memory is 262 MB
against Wild's 102 MB (`smaps_rollup` polled during the link): the thread
pool alone faults ~40 MB of huge pages before any input is read (each new
thread's first mimalloc segment and bump chunk), and layout adds 110 MB,
83 MB of it in binning with the grouped string merge (32-byte records for
757K fragments in per-shard vectors, dedup tables, fragment tables).

Landed:

- Transparent huge pages stay off on x86-64 (628743b67b): peak anonymous
  memory 193 MB, DRAM writes 0.43 GB. Over an existing output and fresh:
  ruff 79.2/level against 81.8, rust-analyzer 179.5/193.8 against
  184.8/198.9, typst 320.6/316.1 against 329.7/319.7, CMake 73.1/77.5
  against 77.2/79.8; the scorecard level or faster on all rows but within
  0.7% (18 rows; w6-nogc 1.05x, bevy-dylib 0.997x, cxx-thinlto 0.993x).
  This reverses the 2026-12-15 entry below that ruled THP out at -1.4 ms:
  that measured huge pages off for Bald's advice only, not mimalloc's and
  the threads' first pages.
- The ordered archive drain no longer waits for every member's walk
  (7237c9520c): the pool builds them a chunk at a time beside it, and a
  member without one yet takes the plain walk. ruff extract 9.5 against
  10.3 ms.
- The merged-string fragment tables are filled a piece per task
  (26579cdc7a). Rayon splits a range by count, and ruff's heavy merge inputs
sit together: one worker filled 360K of the 757K fragments while the other
eleven idled for 2 ms. Ruff 82.8 against 84.0 ms over an existing output,
87.5 against 90.1 fresh.

Not kept:

| Candidate | Observation |
|---|---|
| Parallel `needs_copy` scan after GC | The scan does not run on ruff's link (GNU mode, no copy candidates); level |
| Rayon leaves folded in eight blocks, splitting the rest when a worker is idle | Layout level, resolve +0.5-1 ms: count-sized blocks are as coarse as count-sized leaves |
| Bump chunks carved 256 KiB at a time (threads share huge pages) | ruff, typst, CMake level; rust-analyzer reuse +7.6 ms |
| Output population (reused output) in 256 KiB `MADV_POPULATE_WRITE` steps | Level: lock waits total 3.8 ms of all threads' time, none over 0.1 ms |
| Helpers prefaulting 64 MiB of bump chunks at startup | Fresh -3.5..-4 ms, over an existing output level |
| Restoring mimalloc's huge-page advice after the pool is built | Level (pool build -0.3 ms, lost later) |
| idle spinning off (`others_busy` false) at 12 and 16 workers | Level; 16 workers stay ~5 ms slower over an existing output |

Standing after these (11 rounds, medians, ms):

| link | Bald | Wild | Wild pinned |
|---|---:|---:|---:|
| ruff fresh / existing | 84.1 / 80.9 | 113.5 / 75.1 | 86.2 / 71.2 |
| rust-analyzer | 195.0 / 186.3 | 276.4 / 195.9 | 223.3 / 190.4 |
| typst | 320.7 / 333.2 | 571.1 / 414.5 | 481.5 / 428.9 |
| CMake | 78.3 / 75.1 | 128.4 / 94.3 | 95.5 / 81.7 |

### Full links over an existing output: page-table locks and the build ID (2026-12-15, later)

With transparent huge pages off, workers faulting 4 KiB pages of one shared
array spin on its page-table lock (`__pte_offset_map_lock` in
`do_anonymous_page`): 16 ms of a ruff link's CPU, most of it the grouped
merge dedup's 32 shards writing a 3 MB result array by fragment index.
`UninitVec::prefault` faults such an array in first, a 2 MiB run per task
(b54dbee66f): 5.7 ms of spinning remain, spread thin.

Over an existing output the build ID's separate pass reread the whole image
(ruff: 157 MB in 3 ms, bandwidth-bound). The chunk gate now also runs for
the reused copy, whose jobs clear the gaps between them, and hashes each
chunk as its last job finishes, keeping the pages (37c81f76ff): ruff 78.0
against 79.6 ms, rust-analyzer 175.2 against 183.7, typst 323.4 against
328.4, CMake 70.8 against 74.4. Early hashing is off for REL targets and
memory-tagged images, whose bytes change after the copy.

Not kept: discarding pages behind the digest on two workers (ruff +1.2 ms,
rust-analyzer +6), four or eight unmap workers instead of two (level),
rayon chunks of one for `resolve_lazy_members` (extract +0.2 ms), archive
expansion leaves of 8 members (expand -0.2 ms, not worth a retuned policy),
pricing through per-directory descriptors (264 directories: slower),
parallel reused-gap planning (level: not on the critical path), 14 or 16
workers (level or slower).

Standing (13 rounds, medians, ms; fresh / existing output):

| link | Bald | Wild | Wild pinned |
|---|---:|---:|---:|
| ruff | 83.2 / 77.1 | 113.0 / 76.0 | 85.1 / 70.0 |
| rust-analyzer | 192.3 / 180.1 | 279.2 / 201.1 | 224.5 / 188.7 |
| typst | 323.8 / 316.3 | 574.3 / 436.2 | 484.6 / 423.9 |
| CMake | 77.5 / 72.9 | 128.8 / 93.1 | 96.1 / 81.3 |

### Full links over an existing output: idle workers and fresh pages (2026-12-16)

On ruff Bald retires about the same instructions per link as Wild but at
12 workers idles more (17% of the front end's worker time and 13.5% of
layout's, against Wild's 10% and 5%), and faults more fresh pages (~91K
faults per link; layout alone 33K, ~130 MB). Wild's own `--time` (pinned
to Bald's CCD, 16 threads): pool through section resolution ~15 ms
against Bald's startup through GC ~23.5 ms; layout 16.5 against 19.2;
write 38.6 against 30.3. Bald's bin and merge (9.4 ms) plus GC (1.9 ms)
match Wild's "merge strings and traverse reference graph" (11.3); the
excess is after them: bin_finish with the relocation scan (3.7 ms), the
dynamic shape beside the `.eh_frame` scans (2.4 ms, ~23 CPU-ms, 6 of them
`parse_records`) and assign (3.5 ms), against Wild's ~4.7 ms.

Landed:
- d6637d3333: bump free lists are shared from 4 KiB (ruff -2 ms).
- a2e850623f: the entry is rooted in the first GC drain after resolution
  too (-0.2 ms).
- f1fa0ff183: overlapped GC no longer needs inputs free of `@`. Version
  folding changes a GC target only when an input defines a versioned
  global or a versioned reference's base name has a section definition;
  ruff's `@` names were nix's undefined `cfgetispeed@GLIBC_2.2.5`
  references (ruff -0.3, rust-analyzer -1.3, CMake -1.2 ms).
- ff05799753: the dedup result array is prefaulted in 256 KiB runs: two
  2 MiB runs left 3 MB to two workers for 0.75 ms (now 0.2) while ten
  waited (ruff -1.2, rust-analyzer -3 ms).

Not kept:

| Candidate | Observation |
|---|---|
| 32 or 48 name shards (16 shards make a 12 + 4 second round on 12 workers) | ruff +0.8 ms (32); 48 slowed the lazy table and extraction's end |
| 32 or 64 lazy-table shards (resolution maps `table_shard % NSHARDS`) | ruff +1.2 / +1.5 ms; each shard walks every file |
| Grouped merge records in one exactly sized vector per group, shards as index lists | ruff +1.9 ms without the fragment count, +3 with it: shard walks lose sequential access |
| 16 workers pinned to the CCD | still +1 ms |
| Pricing from the 64-input sample | the sample read 43 MB of ruff's 680 MB: full pricing decides the route |

The output unmap (~6 ms of dirty-folio work in `zap_pte_range`) is the
longest low-parallel stretch, but Wild pays the same.

### Startup: threads made ahead of the pool (2026-12-16, later)

At equal width Bald and Wild are even on ruff (Wild at 12 threads pinned:
76.3 ms; Bald 75.3), with nearly equal total CPU (~800 ms task-clock, 3.5 G
instructions each). Wild's lead comes from 16 SMT threads (70.4 ms; every
phase gains), where Bald gains nothing: 16 workers inside the automatic
route (300-500 inputs pick 12) were level or slower on ruff and
rust-analyzer. `--threads=16` under a 16-CPU `taskset` is no explicit width
(`resolve_request` treats it as automatic); `BALD_THREADS=16` was, and it
also left the automatic routes (ruff fresh +14 ms). Since then both
spellings resolve alike: a full-capacity count routes automatically.

Bald's serial startup to the first expansion is ~3 ms on ruff, mostly a
`stat` per input (pricing, 0.8 ms on one thread below 1024 inputs) and the
pool's twelve thread creations (0.5 ms). `bald-thread-reservoir` has a
spawner thread make sixteen parked threads when full pricing starts; idle
ones price the inputs in parts and then become pool workers through
Rayon's spawn handler, each taking its creator's CPU mask at hand-off.
Parked threads are never runnable, so the earlier objection to pricing
helpers (exited threads count as runnable for ~1 ms) does not apply. Only
links that fork for an early answer use it: a 17 ms rust-release link that
exits in place paid 0.3-0.6 ms to tear down the unused threads, and made
for every link of 64+ inputs it cost 4-7 ms links 3-7%. Startup 2.4-2.6 to
2.0-2.1 ms on ruff; ruff over an existing output -0.4..-0.7 ms, typst
-3..-6, mold-debug -3, zed-debug -5; scorecard rows level or better.

Also: with transparent huge pages off (x86-64) memory configuration no
longer reads `/proc/buddyinfo` or samples it during the link (14 reads on
ruff, all for advice `advise` drops), and per-CPU sysfs files are read once
(`bald_cache_domain::cpu_file`; cpu0's siblings were read ten times).

Not kept: TSC instead of `clock_gettime` in Rayon's idle loop (HPET makes
it a syscall: 4% of samples, all idle time; level), skipping the hidden
call bookkeeping in the relocation scan (no `Global` read per PLT32;
level), grouped-merge or lazy-table shard counts (see above).

Later the same day, measured and not kept:

| Candidate | Observation |
|---|---|
| 16 workers inside the automatic route (300-500 inputs) | ruff 75.7 against 75.7 ms over 41 rounds |
| Explicit widths, pinned: 8 workers on 8 cores / on 16 CPUs / 12 / 16 | 85.6 / 81.2 / 75.7 / 75.9 ms: Bald gains from SMT up to 12 workers, then nothing (Wild gains 6 ms from 12 to 16) |
| Gap planning of a reused output's copy jobs in parallel chunks | ruff +1.5, rust-analyzer +4.6 ms, though the serial loop takes 0.7-1.2 ms on the main thread |
| Lazy-table slots filled in parallel from 16K (was 256K) | its 0.4 ms halves; wall not measurable |
| Merge shard vectors sized from the thread's previous group | +1,600 faults, slower: doubling already recycles freed blocks |
| One Teddy pass instead of two `memmem` passes over member section names | 8.6 against 7.1 CPU-ms |
| Deferring a 157 MB reused output's population past input loading | level. During expansion the populate thread blocks on `mmap_lock` 223 times (and blocks 17 input `mmap`s and 28 faults), but expansion is no faster without it |
| Tree-shaped thread creation for the reservoir | level: thread creation serializes in the kernel |

Where the remaining ruff gap sits (2026-12-16, night; Bald 73.7 against
pinned Wild 71.2 ms over an existing output; every other captured link
and mode is a win: rust-analyzer 177.8 against 189.2, typst 302.6 against
420.7, CMake 72.7 against 80.3, all fresh links). Before the write, on the
same 16 CPUs, Bald spends ~417 non-idle CPU-ms against Wild's ~350: user
code +28, page faults and memory management +35 (86 against 51) and page
zeroing +17 (32 against 15). Bald takes 47.6K faults before the write
against Wild's 31.2K. The largest sources: copies into fresh pages
(`memmove`, 8.8K; 44 MB of reallocation copies through layout, ~27 MB of
them the grouped merge's per-shard record vectors doubling to ~4 KB),
the merge's fragment tables (3K), symbol tables for `.symtab` (2.8K), GC
edges (2.2K) and dedup tables (1.9K). Fewer fresh pages, not fewer
instructions, is what is left to win here.

Also not kept: sizing the merge record vectors from the thread's previous
group at an exact power-of-two block (+1,100 faults: doubling recycles the
small blocks), two or more always-running output-population helpers
(level over 31 rounds), finer archive-expansion chunks by bytes (expansion
-0.6 ms, but rust-analyzer +5, typst +3, CMake +1.7: later passes prefer
neighbouring members' data together).

### Ruff against pinned Wild: where the time goes (2026-12-16, later)

Bald 74.7 against pinned Wild 71.9 ms (31 rounds, over an existing
output). Both spend ~805-810 CPU-ms; Wild keeps ~15 CPUs busy where Bald
keeps ~12. By phase (Bald `--stats`, Wild `--time`): Bald's startup to GC
takes ~23.4 ms against Wild's ~15.3 (pool through section resolution),
layout 19.2 against 16.0, and the write, flush and unmap ~31 against 38.4.
Both end with the output unmap on few threads: Bald 6.6 ms on two
(`discard_pages`), Wild 11.2 on one. At 15 explicit workers every Bald
phase burns more CPU but none is more than 0.35 ms faster: the phases are
bound by their critical paths, not by throughput.

Measuring a link by hand needs `--no-incremental --cache=0` (as
`benchall.sh` passes): otherwise the second link over an output is a null
relink of ~5 ms.

Ruled out this round:

| Candidate | Observation |
|---|---|
| Arena blocks stocked ahead by spare SMT threads (`bald-arena-stock` for ruff-sized links: 2 helpers, 128 MiB; 1 helper, 32 MiB) | +4.6 / +1.7 ms: a stocked 32 MiB block is touched whole, most of it unused |
| `MIMALLOC_PURGE_DELAY=-1` | faults 70-73K either way: the ~26K faults outside the bump region are Bald's own arena blocks (`AlignArena::alloc_slow`, 36 mmaps, 176 MB), not mimalloc's |
| Reserved extraction queue prefaulted off the drain thread | extract 9.81 against 9.45 ms |
| Output unmap discarded by 4 or 8 pool workers instead of 2 | level / +0.6 ms (the file's dirty-page lock) |
| A reused output's merge-only sections (`.debug_str`) written beside the copy instead of after it | +1.2 ms; byte-identical. (Writing every group beside the copy is wrong: a reused output's jobs clear the gaps beside them, where a mixed section such as `.rodata` holds merged fragments.) |
| Large retained merge groups split into 4096-write tasks after the copy | level |

### Ruff over an existing output beats pinned Wild (2026-12-16, evening)

`benchall.sh 21` at f33114bfa4 (medians, ms; Bald / Wild / Wild pinned to
Bald's CCD at 16 threads):

| link | fresh | over an existing output |
|---|---|---|
| ruff | 78.5 / 115.8 / 90.0 | 69.9 / 76.4 / 70.6 (61 rounds: 69.1 against 71.1) |
| rust-analyzer | 190.4 / 285.6 / 227.9 | 172.6 / 198.0 / 191.4 |
| typst | 312.7 / 583.1 / 499.5 | 309.6 / 425.0 / 432.6 |
| CMake | 77.8 / 131.5 / 96.7 | 72.1 / 92.6 / 81.7 |

How it closed (ruff over its output, 74.7 -> 69.1 ms), each verified
byte-identical:

- Serial stretches where the pool waited, found with markers aligned to
  perf samples through their stderr writes (`mwin.py`): the GC pipeline's
  0.7 MB slot table (aaf944107a), input dedup's member table (6f6a1084c8),
  the lazy table's slot fill (52c0d22c28), the lazy members' slot clear
  (895eb7bfb5), the reused output's gap planning (f7b7a946f0, f33114bfa4)
  and the leftover build-ID chunks split by count (4de45a2a21).
- Fewer copies: the grouped merge's records in one exactly sized vector
  per group (6897a54700), its fragment tables written by the dedup shards
  (d3a12a4305).
- A reused output's population stops within a 256 KiB chunk instead of a
  2 MiB one when the write starts (9fc12a37da; typst -5 ms).
- With those waits gone, more workers finally pay: a byte-large link of
  300-500 inputs over an output it reuses takes every CPU of its mask but
  the population thread's (15 of 16; 3ae7a71507). Fresh outputs keep 12:
  their preparation runs several threads (ruff fresh +3.7 ms at 15).

Measurement notes:

- Two builds of the same logic can differ by ~1 ms on ruff from code
  layout alone (a never-taken debug branch moved one build by 1.4 ms over
  41 rounds). Confirm sub-millisecond wins with markers, not only walls.
- `--stats`' `cpus` column counts helper threads too; it is not the pool
  width.
- With perf recording, markers drift from samples; align them by the
  markers' own `write(2, ...)` syscalls (record the tracepoint with
  `-c 1` and cycles with an explicit period, not `-F`).

Not kept: prefetching GOT-relative instruction bytes in the relocation
scan (layout level), a 32-bit fast path for debug-section words (+0.5 ms
ruff, +3.3 rust-analyzer), pre-sized extraction walks (level), longer or
shorter Rayon idle spinning (128 rounds +1.5 ms, 8 level), the eager GC
scan after selection instead of beside it (+0.4 ms), zeroed slot
allocation (mimalloc still writes it).

The wider pool across commit series (2026-12-16, 100 relinks each,
against 3ae7a71507 reverted): ruff --no-incremental 7.17 s against 7.38
(-2.8%), default 3.93 s against 3.99; rust-analyzer --no-incremental
17.75 s against 17.97 (-1.2%), default 17.57 s against 17.33 (+1.4%: its
33 re-placed relinks were 2-5% slower). The pool is sized before a link
knows it will patch or re-place, so only a link certain to be full
(not `--incremental`) is widened (2e24b38eac). Outputs agreed at every
step.

Where ruff's remaining margin sits (2026-12-16, main at f6e0b0b586;
benchall 31 rounds: ruff over its output 70.3 against pinned Wild 71.6,
every other link and mode by 7-37%):

- User-mode CPU is equal (about 565 ms each). Bald's extra CPU is idle
  waiting (135 against 59 ms) and page zeroing/allocation (40 against
  20 ms): Bald allocates 45K fresh pages per link against Wild's 27K.
  The grouped string merge is the largest share (11.3K pages: 24 MB of
  32-byte records, 12 MB of fragment entries, its tables). A 24-byte
  record without weakening the 128-bit fragment identity saves ~6 MB
  (~0.3 ms); not built.
- Expansion is CPU-saturated (~65 CPU-ms in 4.5 ms). Skipping the
  `.gnu`/`.llvm` name search over members' section-name tables changed
  neither CPU nor faults: the extracted members read those pages anyway.
- The output unmap (5.5-6 ms at the end) is bound by ext4's per-file
  `private_lock`, taken once per dirty page in `block_dirty_folio`.
  Microbenchmark (157 MB, existing file): one unmapper 6-8 ms, two
  3.2-4, four 2.8-3.3, eight 3.3-3.5; Bald's two-worker discard is
  near the floor. Deferring the unmap past the build's release is not
  possible: `execve` of a file with a live writable shared mapping fails
  (ETXTBSY), checked on this 6.8 kernel. Parallel `pwrite` instead of
  the mapping is 3-4x slower (ext4 serializes buffered writes per inode).
- Extraction's drain is fully busy; its top costs are flat per-section
  walks (`scan_sections` 14, `file_pre` 12, `object_parse_impl` 7
  CPU-ms), led by section-name cache misses and the GC edge scan.

Chrome release, the README link Bald still lost to Wild (2026-12-16; 871
against 861 ms): with 19K command inputs (43K files with its thin
archives' members) and 1.3 GB priced, it ran on one cache domain, which
the pool keeps for links under 2 GiB. On both domains it takes 16
workers, and expansion drops from ~229 to ~151 ms. Links of
16,384 command inputs or more now skip the one-domain preference:
Chrome release 851 -> 771 ms (x86-64), 1331 -> 1228 (arm64), outputs
identical. Turning the preference off for every link (19 README links)
helped only Chrome release; links of 5.5K inputs and fewer were level or
1-3% slower (godot +3%, firefox release +2%).

Measurement pitfall: a forked link's parent exits when the output is
done, and its child tears down for another 35-55 ms. Back-to-back runs
of the same linker overlap that teardown (firefox release measured 220
instead of 177 ms). Wait for the previous run's processes to exit
(`pgrep -x ld.lld`) between runs.

Also measured for Chrome release: reading files up to 256 KiB instead of
mapping those over 16 KiB (the narrow pool's cutoff) is 28 ms slower,
though mapping 43K files costs ~550 CPU-ms of mmap_lock spinning.

Chrome release after cd7c0667f1 (2026-12-16; Bald 772 against Wild 846,
Mold 1151): what limits it.

- Bald uses half of Wild's CPU (10.6 against 21.1 CPU-s; Wild spends
  ~7 CPU-s spinning on locks). Wild's per-phase lead in the front end
  and layout comes from running 32 threads.
- Bald gains nothing from SMT here: 32 workers give the same phase
  times as 16. From 4 to 16 workers each phase's CPU doubles (extract
  934 -> 1853 CPU-ms, layout 1167 -> 2449, write 927 -> 2373), and the
  real work, not idle time, grows: the relocation scan 146 -> 320 ms,
  `.eh_frame` parsing 46 -> 138, string-table gathering 43 -> 130.
- The link moves 27-29 GB through DRAM (umc CAS counts; 21 GB of reads
  for 2.5 GB of inputs), ~30 GB/s on average at 16 workers. Demand DRAM
  fills are spread over ~20 components at 0.1-0.4 GB each, page zeroing
  (0.9 GB) and memmove (0.6 GB) first; no one structure dominates.
- Fresh pages (2.6 GB) are about the peak footprint: recycling freed
  memory has little to win.
- Checked and not on the critical path: parse-time version-script
  classification (~190 CPU-ms; skipping it entirely left the wall at
  787 against 793 ms), clock reads (the host's clocksource is HPET;
  ~60 CPU-ms, mostly idle waits). CREL decoding is ~240 CPU-ms, once at
  parse, branch-bound.

Warm relinks, 2026-12-16 (main 308d7ed0a8, the commit series with rivals):

| series | Bald incremental | Bald full | Wild | Mold |
|---|---:|---:|---:|---:|
| ruff-2026-12 | 3.87 s | 7.07 s | 7.70 s | 14.01 s |
| rust-analyzer-2026-12 | 17.85 s | 18.02 s | | |

An incremental link's full link took the per-section string merge
whenever the relink cache was on, to keep each section's fragment hashes
for the next link; the grouped merge ran only without a cache. With the
cache on, the grouped merge now runs below 128 MiB of merge input. Paired
over the series: ruff incremental 3.69 s against 3.90 s (0.948; its full
relinks' layout 25 -> 17 ms), rust-analyzer (244 MB) 1.001, CMake 0.992.
Unbounded it lost on typst (~500 MB): reusing cached hashes beat the
grouped scan by ~27 ms of layout a full relink, and the slower links sent
its attempts resting for 14 links (1.098). Below the bound typst is
level (1.005).

Not kept: refusing an edit's changed objects by size right after the
change proof. No "reaches N MiB" refusal on ruff or rust-analyzer had
enough changed bytes on its own; the archive members the edit pulls in
take it over the limit, and finding them is most of the attempt's cost.

Warm relinks, 2026-12-17:

- 416cfd94d1: a bulk rename's inspection hashes one candidate a task.
  rayon's count-split runs had left one worker hashing for 34 ms of a
  rust-analyzer attempt's 60 ms proof; its series relinks in 16.84 s
  against 17.34 s (ruff level).
- Not kept: the replace index sorted by hash buckets instead of
  `par_sort_unstable` (whose first partition is serial, ~11 ms on
  rust-analyzer). The refused attempts' time did not move (58.4 -> 57.5
  ms median); series level.
- What is left on rust-analyzer: a refused attempt is a chain of
  half-idle steps (proof hashing, cache patches, the old placement,
  input tables, the name index, archive transitions), ~58 ms before
  its full link. A fallback full link costs 28-45 ms more than a plain
  one: the per-section string merge (244 MB of merge input, above the
  grouped route's cached bound, ~140 CPU-ms) and the patch room, which
  is stored as zeros and rewritten every full link (the image is 634 MB
  allocated against 469 MB; ~157 CPU-ms more kernel lock spinning and
  page-cache work, write +16 ms on one step).
- Reused outputs under 1 GiB (was 512 MiB) are prepared by one worker:
  more spin on the file's page-cache lock. typst over its 1 GB output
  326 -> 313 ms (31 rounds, identical output); typst's commit series
  full arm 0.979, incremental 0.990; rust-analyzer's (whose 634 MB
  incremental image had four) level.

## ThinLTO jobs on a hybrid notebook (Core i9-13900HX, 2026-12-21)

On this laptop LLVMgold 18 started 24 backend workers for 8 performance
cores with SMT and 16 efficiency cores. Giving it all 32 logical CPUs
reduced the time and package energy of the large C++ link under sustained
load. The four-thread linker setting in the scorecard did not set the
number of LLVMgold jobs. Count in the isolated plugin process, whose
affinity can be wider than the linker's own worker pool.

The change applies only to ordinary ELF ThinLTO compilation on Linux x86-64 hybrid
notebooks with SMT, 16–32 online CPUs and the entire CPU budget available.
Keep explicit plugin jobs, BALD_THREADS, build jobservers, cached or
index-only links and unfamiliar options on their original paths. This is
a scheduling choice. It does not depend on reading temperature sensors.

Plain release builds against 7b176389ea on Linux 6.14, Clang 18.1.3, AC
performance mode, cache off and fresh ext4 outputs. Two warm-ups per
build followed by 12 order-balanced pairs per case, back to back. The inputs were
the scorecard's C++ fixture, a smaller variant closing the same call
chain at 64 units and a Zstandard 1.5.7 compression round trip (31 C
units). Mean foreground milliseconds and Intel RAPL package joules
through descendant exit. Changes use paired geometric means.

| Input | Wall ms | Change | Package J | Change |
| --- | ---: | ---: | ---: | ---: |
| C++ 300, auto | 1,354.8 → 1,293.5 | -4.5% | 102.4 → 96.5 | -5.8% |
| C++ 300, four linker threads | 1,416.0 → 1,346.9 | -4.9% | 99.6 → 94.5 | -5.1% |
| Zstandard, auto | 1,958.0 → 1,965.5 | +0.4% | 71.6 → 72.1 | +0.7% |
| C++ 64, auto | 337.0 → 320.8 | -4.8% | 26.2 → 24.0 | -8.1% |

Both improvements on each C++ case cleared a 1% margin with Holm
correction at 5% across both directions of all eight comparisons.
Zstandard was inconclusive (individual 95% intervals of −0.8% to +1.5%
for time and −0.3% to +1.7% for energy). All 20 scorecard outputs and
seven additional comparisons were byte-identical. Traces confirmed
unchanged worker counts for explicit jobs, restricted affinity,
BALD_THREADS, a Make jobserver and full LTO.

The C++ links used about 20% more aggregate CPU time. RAPL covers the
whole package and includes background work. The CPU still throttled.
Energy measurements cover this laptop only. Exploratory 16-, 20- and
24-CPU trials with explicit LLVM jobs used affinity masks on the same
chip.

### Desktop worker counts (Ryzen 9 7950X3D, 2026-12-21)

Applied the scheduling change to b6b18378cf and compared separate plain
release builds on Linux 6.8 with all 32 CPUs available. The scorecard's
C++ links used LLVMgold 18, no Bald cache, fresh outputs, two warmups
per build and alternating paired order. Times are geometric means.
The brackets give individual 95% Student intervals on paired log ratios.

| Link | Pairs | Wall ms | Change |
| --- | ---: | ---: | ---: |
| ThinLTO, auto | 16 | 1,077.2 → 1,079.0 | +0.17% [−0.22%, +0.56%] |
| ThinLTO, four linker threads | 16 | 1,082.3 → 1,085.3 | +0.28% [−0.04%, +0.61%] |
| Full LTO, auto | 16 | 2,677.1 → 2,685.0 | +0.30% [−1.60%, +2.23%] |
| Full LTO, repeat | 36 | 2,677.3 → 2,681.9 | +0.17% [−0.89%, +1.24%] |

Both ThinLTO intervals fall within the 1% margin. The full LTO
results are inconclusive at that margin. Every output matched byte
for byte and ran successfully.

Separate `strace -f` runs counted threads created by the process loading
`LLVMgold.so`. Both builds started 16 backend threads in each timed
ThinLTO configuration, two with explicit `jobs=2` and none for full LTO.

## LTO plugin loading in ELF links (Ryzen 9 7950X3D, 2026-12-18)

Issue #48 asked how much of an ELF LTO link loading accounts for. Inputs:
a tiny C++ program (one translation unit) and the scorecard's 300-unit
C++ program, as GCC 13 LTO (`liblto_plugin`, `-flto=auto`) and as Clang 18
full LTO and ThinLTO (`LLVMgold.so`, which pulls in the 123 MB
`libLLVM.so.18.1`), plus native controls; bald-elf at 9a26364605,
`BALD_CACHE=0`, fresh processes. End-to-end times are medians of 8
uninstrumented runs; "plugin cold" first evicts only the plugin and its
libraries from the page cache (`POSIX_FADV_DONTNEED`). `dlopen` and
`onload` were timed with perf uprobes in separate runs, the plugin host's
CPU samples inside `dlopen` classified by DSO and loader function, and
subprocess lifetimes taken from exec and `exit_group` events.

| Link | Warm ms | Plugin cold ms | `dlopen` warm / cold ms | `onload` ms |
| --- | ---: | ---: | ---: | ---: |
| Native, tiny / 300 units | 3.8 / 4.7 | | | |
| GCC LTO, tiny | 56-59 | 80-83 | 0.12 / 0.5 | 0.01 |
| GCC LTO, 300 units | 996 | 1,015 | 0.13 / 0.5 | 0.01 |
| Clang full LTO, tiny, GNU mode / ld.lld mode | 30.3 / 43.1 | 104 / 114 | 9.5 / 7.6 | 0.7 / 0.5 |
| Clang ThinLTO, tiny, GNU / ld.lld | 36.7 / 48.1 | 108 / 117 | 10.1 / 7.4 | 0.7 / 0.5 |
| Clang full LTO, 300 units, GNU / ld.lld | 2,733 / 2,708 | 2,827 / 2,798 | 11.0 / 7.8 | 0.8 / 0.5 |
| Clang ThinLTO, 300 units, GNU / ld.lld | 1,082 / 1,098 | 1,157 / 1,168 | 10.8 / 7.6 | 0.8 / 0.5 |

- GCC's plugin costs nothing worth pursuing: 0.12 ms to load, 0.5 ms
  cold. The link is lto-wrapper, the driver and `lto1` processes (WPA,
  LTRANS, `as`).
- Loading LLVMgold takes 7.5-11 ms warm: about a quarter of a tiny Clang
  LTO link and under 1% of the 300-unit ones. In `dlopen`, about 60% of
  the samples are the kernel (mapping and faulting `libLLVM`), 20% symbol
  lookup, 10% relocation, 5-7% `libLLVM`'s initializers. Nothing short of
  a modified loader or a prelinked LLVM removes that on a stock system.
- Plugin-cold links take 60-90 ms longer, mostly paid as later faults on
  `libLLVM`'s code during code generation, not in `dlopen`. In ld.lld
  mode the cold `dlopen` is short because the probe below has just paged
  `libLLVM` in through `clang`.
- ld.lld mode (bald-elf's default, and what `-fuse-ld=lld` gets) finds the
  plugin by running `clang -print-file-name=LLVMgold.so`
  (`bald_gcc_lto_discovery::installed_llvm_plugin`), since LLD-mode drivers
  pass no `-plugin`. That process takes 11-13.5 ms, starts 3 ms into the
  link and holds it up, and the plugin host is then a fresh exec rather
  than the prestarted fork: tiny Clang LTO links take 43-48 ms against
  30-37 ms in GNU mode. Starting the probe earlier could hide at most the
  3 ms before it. Links whose cache setting is on now remember the answer
  in the user's cache directory, per `clang` binary
  (`bald_gcc_lto_discovery`'s `remembered`): tiny ld.lld-mode Clang LTO
  links 47.6 -> 35.6 ms (full) and 54.1 -> 41.8 ms (thin), the 300-unit
  ThinLTO link 1.4% faster. `BALD_CACHE=0` still asks every time.
- The prestarted (forked) plugin host inherited the link's
  `M_ARENA_MAX=1`. ThinLTO's backend threads then shared one malloc
  arena: the 300-unit GNU-mode link took 1,750 ms with 523,000 context
  switches. Fixed in 9a26364605 (1,082 ms).
- The forked host's `dlopen` takes 2-3 ms longer than an exec'd host's,
  with more samples in symbol lookup; not investigated further.

## GNU-mode links against many shared libraries (i9-14900K, 2026-12-22)

With `--flavor ld.bfd`, links that name many `--as-needed` libraries were far
slower than in LLD mode: LibreOffice's libmergedlo.so debug 893 ms against
373, Blender release 383 against 162. Release Clang, Godot and Firefox were
1.3-1.4 times slower. A `perf` timeline by millisecond showed the difference
almost entirely in stretches with one busy thread.

| stretch | what it did | now |
|---|---|---|
| group pass seeds (24-42 ms a selection, twice) | concatenated and sorted millions of symbol events | an input's events share one visit: order the inputs, concatenate in parallel |
| `--as-needed` demand in groups (~100 ms) | 2,400 queries, each walking every input for the libraries and asking about 75,000 names a pass | facts, referrers and definers found in parallel ahead; names a kept library defines stay settled at later visits; one-library queries stay off the pool |
| undefined references of libraries, weak binding, loader scope (8-11 ms each) | every library asked about every name | parallel, hashing a name once |
| retained-library selection (~10 ms, twice) | as above, per event | answers for a run of events found in parallel |

Medians of 7 rounds, ms, fresh ext4 outputs, default threads, against main
at 4b8441869f:

| link, GNU mode | before | after | Mold 3.0 |
|---|---:|---:|---:|
| libmergedlo.so debug | 849 | 681 | 923 |
| libmergedlo.so release | 354 | 279 | 251 |
| Blender release | 381 | 327 | 267 |
| Blender debug | 1,397 | 1,355 | 1,886 |

Outputs are unchanged on 22 links in LLD mode, GNU mode and GNU mode with
`--gc-sections`, and on 50,000 random small links of objects, archives,
groups and `--as-needed` libraries.

Tried and dropped:

- Skipping the replay after a library is activated. A replay costs ~18 ms and
  usually selects the same members in the same order, but the rule that
  decides when is subtle. Asking whether each member's drawing reference is
  still visible (`DsoShadows::hides`), with the library's own references all
  settled before it is read, was still wrong in 3 of 5,377 random links that
  skipped one.
- Recording a name's definers over libraries hidden from the query that asks
  first. It looks more right, but on the few random links it changes, GNU ld
  2.44 agrees with the old answer slightly more often (7 to 4).

Still serial: the scan-order drain itself (12-14 ms a selection on Blender,
three to four selections), and the slowest single input's parse.

## Serial stretches of debug links (i9-14900K, 2026-12-22)

A frame-pointer profile of debug links, sliced by millisecond, found these
with one to three busy threads:

- The array of merge results was cleared by the allocator on one thread when
  it was 32 MiB or more, on the assumption that such blocks come from the
  kernel already zero. mimalloc clears a recycled block itself. With `bald`'s
  huge pages off for the heap that took 50 ms of Blender's link in 4 KiB
  faults (4 ms in `bald-elf`, which keeps huge pages). The pool clears it at
  any size now.
- Each merge section was scanned by one worker: 60 ms of Clang's link waited
  for a few scans of 10-16 MB `.debug_str` sections started last. Sections of
  2 MiB or more are cut between strings into 512 KiB parts
  (`bald-layout-bin-merge-parts`).
- 12 ms of Firefox's write came before its first copy: checking that a million
  jobs ascend and stay in their sections, and cutting them into pieces. The
  checks run on the pool and the cuts are found by bisection.
- Rebasing and checking the merged strings' write streams: 4 ms on Firefox.
- An executable that exports everything (Godot) hashed all its exports twice,
  to skip repeats and to check that no library refers to a hidden definition:
  ~14 ms. The first is a flag per global, the second looks for the few names
  the libraries ask about.

Multi-format `bald`, medians of 10 rounds, ms, fresh ext4 outputs:

| link | before | after |
|---|---:|---:|
| Godot debug | 488 | 460 |
| Blender debug | 976 | 928 |
| Clang debug | 1,565 | 1,542 |
| Firefox debug | 974 | 963 |

Release Chrome, ClickHouse, Firefox, Godot and Clang are level.

`bald` beat `bald-elf` by 1-4% on 9 of 14 links here: only `bald` turned huge
pages off for its heap on x86-64. `bald-elf` does too now (8-12 rounds):
Clang release 98 -> 94 ms, PyTorch release 124 -> 120, Godot release 89 -> 86,
Clang debug 1,573 -> 1,551, Firefox debug 979 -> 967, Godot debug 456 -> 449.
Of 15 larger links only Firefox release was slower beyond its interval
(+1.8% +-1.4), as it is in `bald`.

### The same on release links

Chrome's `--icf=all` spent about 25 ms on one thread around class refinement:
9 ms filling the section-to-candidate table (one entry per input section, all
fresh pages), 4 ms compacting fingerprints, 6 ms marking folded sections.
ClickHouse links with `--wrap`, whose debug sections read a second copy of the
value tables of files that refer to a wrapped name: 5 ms of serial copies,
each made twice. LLD mode also looked at every global for COMMONs (2 ms). All
run on the pool now. Medians of 14 rounds, ms: Chrome 866 -> 851 (-1.3%
+-1.3), ClickHouse 560 -> 552 (-1.4% +-1.2), Chrome arm64 1,053 -> 1,039
(-0.7% +-1.1).

Still serial there: the membership lists of ICF refinement (~4 ms), the first
partition of the link-order sort (~4 ms on ClickHouse), response file
expansion (4 ms on Chrome).

A trap in reading frame-pointer profiles: a leaf without a frame (`memmove`, a
page fault inside it) hides its caller, so its time shows at the call site
one level up.

## Costs of single ELF options (Ryzen 9 7950X3D, 2026-12-22)

A sweep of about 90 options over the README Clang release link (100 ms, about
117 MB of code), one or two at a time, against Mold 3.0 and LLD 23. Bald won
every row that all three accept, but some options cost far more than their
work. The sections below are the ones that were worth fixing.

### Compression ordering (`--bp-compression-sort`)

`--bp-compression-sort=function` took over two minutes on one thread. For
each node of the left half, every refinement round walked the right half for
a node whose exact swap would gain, and rounds had no limit, so the cost was
quadratic in the 165,000 functions. LLD takes 28 s.

The partition now works like LLVM's: a round computes each node's own gain,
sorts both halves and swaps the best pairs at once. Counts and gains are
dense arrays, a split passes its final counts to its halves as their totals,
and utilities that one node or all nodes have leave the lists as the
recursion goes. Large splits share their rounds between workers, small ones
run whole on one. Numbering the byte substrings is parallel too. As in LLD,
functions whose common substrings agree are placed next to each other first,
and only one of them is partitioned.

| link | order | before | now | LLD 23 | zstd size before | now | LLD |
|---|---|---:|---:|---:|---:|---:|---:|
| Clang release | function + data | > 140 s | 3.1 s | 32.3 s | | 47.71 MB | 47.63 MB |
| Godot release | function | 63.5 s | 1.9 s | 12.2 s | 32.85 MB | 32.92 MB | 32.80 MB |

Sizes are of `.text`; unsorted it is 51.51 MB (Clang) and 35.09 MB (Godot).
Things tried offline on the dumped Clang functions (seconds, zstd size):

- Rounds per split: 5 gave 1.8 s / 39.93 MB, 8 2.3 / 39.66, 12 2.6 / 39.58,
  24 3.7 / 39.55, 40 5.0 / 39.53. Twelve it is.
- Ending a split's rounds when under 0.2-2% of its nodes move: worse than
  fewer rounds at equal time.
- Holding back 1/4 to 1/32 of the nodes per round: within 0.2%. Holding back
  whole pairs is wrong: two halves with the same families in the same order
  then trade equal nodes forever.

### Linker scripts (`-T`)

With GNU ld's default script, Clang's release link took 181 ms against 101 ms
without one, 58 ms of it with at most three threads busy, and its debug link
3.7 s against 2.0 s.

Release links lost their time to serial passes over 190,000 script items.
Each reread the input's section header through its file. The item now carries
the section's type and SHF_MERGE, which the parallel per-file pass reads
anyway. Grouping by input description sorts compact keys and copies each
contribution once, in parallel (`bald-stable-buckets`). Pattern matching, the
search for `__start_` names and the merge checks run on the pool, and the
COMMON search runs only for scripts with an ONLY_IF output.

Debug links lost theirs to merging strings twice. Archive parsing hashed
every merge section for the default layout's merge, which a script that
replaces the layout never uses (extract 600 -> 110 ms on debug Clang), and
the script's own merge then indexed all 7 GB again. In ld.lld mode, byte
strings of 4 MiB or more now go through the grouped merge. The order of
strings inside such a section changes, as it already did without a script.

| link with GNU's script | before | after |
|---|---:|---:|
| Clang release | 182.5 ms | 159.1 ms |
| Godot release | 154.3 ms | 135.5 ms |
| Blender release | 259.5 ms | 235.4 ms |
| Firefox release | 659.9 ms | 514.6 ms |
| Clang debug | 3.68 s | 2.76 s |
| Godot debug | 1.06 s | 0.77 s |
| Firefox debug | 4.75 s | 3.10 s |

The grouped merge writes 32-byte records, 3.5 GB for debug Clang's 108
million strings. Deduplicating 128 MB of input at a time into reused vectors
took layout from 1.38 to 1.29 s and 3 GB off the peak memory, but only once
the hash tables were sized for the few distinct strings: sized for one
string in four, batches were slower (1.46 s). The default layout's route for
giant links still beats this (4-byte results, compact maps, scans beside
archive parsing); using it here needs merge maps relative to a block a script
moves, and is worth another 0.3-0.4 s on debug Clang.

With `-z pack-relative-relocs`, every script link laid the image out twice
(140 of Firefox release's 510 ms). A script's outputs may leave a relative
word off a word boundary, which changes how it is recorded, so the first
layout's count was only kept once a second one had seen the first one's
addresses. The first count already assumes word boundaries: it now stands
when each output that holds such words got one. The second layout also
repeated the first one's warnings.

Several passes asked the script where each section goes, only to learn that
it is not in `/DISCARD/`, not a KEEP root or not in an ONLY_IF output. They
now test the name's first bytes against those patterns first
(`bald_script_claim::NameFilter`). That filter's hash used to put nearly
every section name in three of its 64 bits; it spreads them now, which also
lets orphans skip the search. And one object with a versioned name made
the PROVIDE pass search every global's name for `@@` (30 ms on Firefox); it
reads the names of such objects only.

| link with GNU's script | before | after |
|---|---:|---:|
| Clang release, `--gc-sections`, RELR | 236.5 ms | 174.8 ms |
| Blender release | 235.4 ms | 229.7 ms |
| Firefox release (RELR) | 513.6 ms | 300.2 ms |
| Firefox debug (RELR) | 3.10 s | 2.05 s |

What is left on Firefox against 177 ms without a script is mostly matching:
two full searches per section, on all workers but with a serial tail where
one file holds many sections.

Still serial, a few ms each: `replay_script_section` (3.6 ms, two walks that
write every placement) and parts of the string merge.

Left alone: `--verbose` runs on one worker to report file opens in order
(500 ms); `--why-live` replays the link's decisions serially for a person to
read, as `--trace-symbol` did until it was reduced (see below).

### Symbol order files (`--symbol-ordering-file`)

Even a list of 1,000 names cost Clang's release link 17 ms: every input of
the outputs it named was hashed, sorted by a cached key and then laid out by
reading its header, on one thread. The named inputs now go first and the
others follow in the order they had, gathered per file in parallel and
seldom needing a sort; the headers are read on the pool too. Compression and
call-graph orders are placed by the same code.

A list of all 145,000 functions doubled the link. Its names are looked up on
the pool now, and the list keeps the file's text with ranges into it
(`bald-symbol-list`): a vector per name took 30 ms to fill, clone with the
arguments and free. `--call-graph-ordering-file` indexed every symbol of the
link by name to find its few; it searches for those names instead.

| link | order | before | after |
|---|---|---:|---:|
| Clang release (102 ms) | 1,000 names | 119.1 ms | 109.0 ms |
| Clang release | 145,000 names | 197.3 ms | 136.7 ms |
| Godot release (90 ms) | 145,000 of Clang's names | 146.7 ms | 112.9 ms |
| Clang release | 50,000 call-graph edges | 235.9 ms | 206.7 ms |

About 45 ms of the last is the clustering itself (`cdsort`).

### Debug options (`--debug-names`, `--compress-sections`)

A sweep of 30 options over Godot's debug link (575 ms) found two outliers.

`--debug-names` read the whole output back into memory, 1.1 GB, before
looking for a `.debug_names` section, which DWARF 4 inputs do not make. It
maps the output now, as splitting off a debug file already did.

`--compress-sections=.debug_str=zstd` expanded the fragment tables of the
merged strings one after another. A giant link leaves them unexpanded until
something reads them, normally the parallel write. They are expanded on the
pool now and the strings still copied by one thread: gathering and sorting
the 1.3 million fragments to copy them in parallel as well saved another 2%
here but cost `--compress-debug-sections`, whose other sections keep the
pool busy meanwhile, 1.2%.

| link | option | before | after |
|---|---|---:|---:|
| Godot debug | `--debug-names` | 1056 ms | 576 ms |
| Clang debug | `--debug-names` | 3.75 s | 2.04 s |
| Godot debug | `--compress-sections=.debug_str=zstd` | 943 ms | 668 ms |
| Clang debug | `--compress-sections=.debug_str=zstd` | 3.44 s | 2.38 s |

### GNU mode (`--flavor ld.bfd`)

GNU mode does work that LLD mode does not. Medians before this change, one
binary, page cache warm (ms):

| Link | LLD mode | GNU mode |
|---|---:|---:|
| Clang debug | 1967 | 2399 |
| ClickHouse release | 662 | 988 |
| Godot debug | 571 | 684 |

The largest extra cost was the kept twin of a discarded COMDAT section, which
GNU follows for `.debug_*` references into code and LLD does not. On Clang debug
it took about 3 s of CPU time and held up the write for 47 ms:

- The first relocation job to ask built the index of kept groups while the
  others waited. `RelocationLayout::prepare_twins` now builds it on the
  pool first, when the output has 8 MiB of `.debug_info`. Checking the inputs
  for debug sections instead cost Firefox 4.7 ms, more than the index does.
- Each file's twins were a hash map, and the comparison of the two copies'
  symbols collected and sorted every group member's names. A table by section
  replaces the map. Most members define one symbol, so its index is kept and
  the parser's name hashes are compared, without reading the names.

Smaller serial scans now use the pool or read parse-time facts: exports against
shared libraries (15 ms on Godot debug), the executable-stack check (17 ms on
ClickHouse), common-symbol warnings and the search for GNU symbol types. The
copy of the layout kept for a second `.eh_frame_hdr` count shares the dynamic
symbol tables; Godot debug exports 36 MB of names.

Result against the binary before: Clang debug -5.0%, ClickHouse release -5.4%,
Godot debug -7.5%; Clang, Godot, Blender and Firefox release unchanged within
noise or slightly faster. LLD mode is unchanged.

A second pass over what still ran on few threads:

- A PIE's calls to hidden definitions, which GNU makes local, were one list of
  a million rows on Clang debug: joined, copied and walked twice on one thread.
  Each file's list is now kept as it is, and a mark for each global replaces the
  walks. With the FDE ranges read for `.eh_frame_hdr` collected on the pool,
  layout went from 229 to 203 ms.
- Comparing an archive's symbol index with its members' own symbols takes the
  pool for name tables of 256 KiB: ClickHouse's expansion went from 85 to 74 ms.
- The check for `.stab` sections searched every section-name table, because the
  parser does not measure the names of relocation sections. It now uses the
  section classes (ClickHouse layout, -10 ms).
- Undefined functions named by FDEs, and the sections that markers select
  (ClickHouse has 800,000 XRay sections under two names), are found on the pool:
  GC went from 83 to 77 ms.

ClickHouse release gained a further 3.2%, Clang debug and Godot debug 0.8%.

What is left against LLD mode: the `--as-needed` extraction order (ClickHouse,
about 130 ms), GC (25 ms), layout (Clang debug, about 65 ms) and the twins
themselves in the write (Clang debug, about 60 ms).

## Serial tails in the README links (Ryzen 9 7950X3D, 2026-12-22)

Each link was profiled with warm inputs, counting wall time with at most three
busy threads. Warm them first: with 75 GB of inputs, one link evicts another's,
and a first run showed 50 ms of input pricing that was disk reads.

- **COMDAT shards start first.** Deduplication has 16 shards for 16 workers. The
  worker that took `resolve_phase1`, joined beside it, left the last shard to
  start after another had finished: 26 ms on Clang debug and 124 ms on Chrome
  debug where one round takes about 14 and 90. The shards are now queued ahead of
  that work in a FIFO scope. More shards had been tried and lost (32 or 48).
- **`.gdb_index` left its image mapped** until exit, which saved about 40 ms of
  unmapping for Chrome debug. Undone on 2026-12-24: the output then counts as
  open for a while after the link has exited (about 100 ms on a busy machine),
  so a relink right after it was refused the output's lease and linked in full
  instead of patching. The image is now unmapped on a thread of its own beside
  the header updates and joined before the link is done.
- **Dynamic symbols.** The PLT map is filled beside the rest of the dynamic
  metadata, imports are deduplicated with a bitmap, and flags of a dense
  preemptible set are finished on the pool.

By phase, against main with 1a36785a71 (interleaved medians): TensorFlow release
layout 177 to 169 ms; TensorFlow debug resolution 447 to 425 and layout 1614 to
1590; Chrome debug's index step 565 to 536. Resolution was level on Chrome
debug. Over the whole link only Chrome x86-64 debug is outside the noise, at
-1.2% [-2.9, -0.6]; ten other README links were level.

Not kept:

| Candidate | Observation |
|---|---|
| `--threads` 8, 12, 14, 16, 20, 32 on seven release links | the automatic width was best or level on each |
| `MIMALLOC_PURGE_DELAY=-1` | freed memory is returned in calls of up to 576 MB (25 ms on one thread), but turning that off was level on 11 links |
| `MADV_POPULATE_WRITE` for the merge tables, 64 KiB to 64 MiB at a time | level: the cost is allocating and clearing pages, not the faults |

Page faults remain the largest cost: 34-48% of a link's CPU time is in the
kernel.

## Smaller merge tables (Ryzen 9 7950X3D, 2026-12-22)

Clang's debug link merges 109 million strings, TensorFlow's 82 million and
ClickHouse's 47 million. Each string took a 28-byte scan record, 16 bytes in the
finished fragment table, 4 bytes of result and about 4 of order and lookup index:
5.7 GB on Clang. Filling fresh memory cost more than hashing the strings.

- **Finished tables hold 8 bytes a string** (`bald-merge-starts`). A relocation
  asks where an input offset went, and strings lie end to end, so where each
  starts in the input and in the output is enough. The full 16-byte table is built
  only for a caller that reads whole fragments: debug compression, a GC report.
- **Scan records hold 20 bytes.** The fragment index follows from the order table,
  now recorded for every scan. The length moved into the low 11 bits of the second
  hash; strings of 2,047 bytes and more (2,423 on Clang, 185,000 on Godot) are
  listed beside their section.

| Link | Before | Finished tables | Both |
|---|---:|---:|---:|
| Clang debug | 2,107 ms | -3.6% | -6.6% [-8.0, -5.3] |
| Godot debug | 575 ms | -2.4% | -5.6% [-7.8, -3.0] |
| Blender debug | 1,208 ms | -2.4% | -4.4% [-6.3, -3.2] |
| Firefox debug | 1,218 ms | -1.5% | -3.1% [-4.4, -2.0] |
| PyTorch debug | 1,257 ms | -0.8% | -2.9% [-3.4, -2.0] |
| ClickHouse debug | 2,067 ms | -1.5% | -2.2% [-3.9, +1.7] |

Twelve interleaved rounds against `d950a6055b`; outputs byte-identical. The relink
cache keeps the same records, so it shrank by a fifth (Clang 3.1 to 2.5 GB, Godot
738 to 599 MB), and a full relink that reuses it takes 9-10% less on Clang and
Godot and 3% less on Firefox.

The hash table still compares both hashes and the length, and its slots keep 24
bytes. They hold distinct strings only, a few percent of Clang's.

## After the smaller merge tables: what did not help (7950X3D, 2026-12-23)

Same host and README debug links, fresh ext4 outputs, no cache. Each row was
a prototype at `27b54937d0` or `8b497b55e5`; none was kept.

| Change | Result |
|---|---|
| 6, 8, 12 or 16 output preparation helpers instead of 4 (6 rounds) | Up to 58% more pages ready when layout ends, write at most 5% shorter, but layout longer by as much: totals level to +2% |
| Write on all 32 CPUs, on 16 physical cores, or on the smaller-cache CCD instead of the 96 MB one (9 rounds) | PyTorch +15%, +15%, +8%; Godot +4 to +6%; no link faster |
| `MADV_POPULATE_WRITE` over each copy piece and run of merged strings of a fresh output (7 rounds) | PyTorch +5 to +6%, ClickHouse +6%, Clang +2 to +5%, Blender +1 to +5%, Godot level |
| Prefetch the string lookups of debug relocations, 16 ahead in the radix and 8 ahead in the starts (15 rounds) | Level: Godot -1.1%, Firefox +1.6%, others within noise |
| Keep each worker's merge-scan staging buffers for the next section (9 rounds) | Level, as are page faults and Clang's `extract` phase: the allocator already reuses them |

Shrinking a symbol or relocation table as the merge records were shrunk has
no comparable target: on the release links page faults are spread out, and
the largest table (`GsymMeta`, 14-15 MB on Clang and Godot) takes about 6%.

What the profiles say about the write of a debug link:

- 41-56% of its CPU is in the kernel, mostly on output pages. All workers
  are busy, yet 16 workers finish it only 6-10% sooner than 8, on tmpfs
  too (7-11%), so the ext4 lock is not the whole limit.
- Every lookup from `.debug_info` into `.debug_str` in the objects sampled
  hits the start of a string. On Clang, Godot, PyTorch and Blender 97-98%
  are more than 64 strings from the previous one (Firefox 63%). In ClickHouse's
  `.debug_str_offsets` each hits the next string.
- To test placement, change the mask inside `enter_output_placement`. Under
  `taskset`, the write still narrows itself to one CCD, so eight threads
  on `0-3,8-11` end up on four CPUs and look 80% slower.

## Input shapes that grew quadratically (Ryzen 9 7950X3D, 2026-12-23)

116 synthetic links, each one unusual shape (one object with 80,000
sections, 4,000 version-script wildcards, 12,000 aliases of one copied
symbol, and so on), at sizes N and 4N, against LLD and Mold and in GNU mode.
Fastest of five, cache off. These searched a list per item:

| Shape at 4N | Before (ms) | After (ms) |
|---|---:|---:|
| GNU mode, 20,000 `.gnu.warning.SYM` sections | 2,179 | 35 |
| `--gc-sections` with `__start_`/`__stop_` of 12,000 sections | 652 | 19 |
| 20,000 symbols under `--warn-unresolved-symbols` | 391 | 35 |
| GNU mode, `--print-gc-sections`, 80,000 lines | 326 | 18 |
| Version script, 4,000 `*suffix` patterns, 16,000 symbols | 224 | 11 |
| Version script, 4,000 `prefix*` patterns, 16,000 symbols | 220 | 10 |
| 12,000 `--wrap` options | 183 | 25 |
| Copy relocations against 12,000 names of one address | 109 | 13 |
| 8,000 undefined symbols | 66 | 10 |
| Dynamic list, 4,000 `*suffix` patterns, 16,000 symbols | 53 | 10 |
| 8,000 symbols a shared library leaves undefined | 37 | 9 |

- `AnyPattern` (`bald-version-wildcards`) keeps `prefix*` and `*suffix`
  patterns in ordered sets in which no entry starts with another, so one
  search for the last entry not after the name answers for all of them.
- A search for a name through many libraries hashes it once
  (`bald_dynamic::first_definition`) instead of once per library. That one
  shows on a README link: Blender release (41 libraries) -2.1%
  [-3.4, -0.8] over 11 rounds. The other seven timed were level.
- `--print-gc-sections` wrote each line to standard error by itself.

Growth is still worse than linear, and left alone because no real
link has the shape: thousands of `--section-start` options (8,000: 0.4 s),
and scripts with thousands of wildcard rules, memory regions or output
sections that `ADDR` and `SIZEOF` name (8,000 of each: 0.3-0.7 s; LLD
0.4-0.6 s). ICF of call chains thousands deep was on this list (12,000: 2.0 s,
LLD 9 s, Mold 0.8 s) until `bald-icf-partition` learned to compare only the
members a split affects (`peel`).

Other shapes found later the same day (4-core cloud machine, CPU time and
peak memory, cache off):

| Shape | Before | After | LLD |
|---|---:|---:|---:|
| 10,000 Thumb functions, calls to labels without `%function` | 4.45 s | 0.07 s | refused |
| The same, 40,000 ARM functions | over 39 s | 0.48 s | 0.25 s |
| `--oformat=binary`, two sections 1 GiB apart | 1,172 MiB | 28 MiB | 53 MiB |
| `--fix-cortex-a53-843419`, 160 MiB of code | 1.27 s, 814 MiB | 0.21 s, 405 MiB | 0.27 s, 419 MiB |
| 2,000 `NAME.o(...)` rules, 4,000 files of 40 sections | 11.0 s | 1.8 s | 10.5 s |

- `MappedStates` (`bald-arm-symbol-state`) sorts an object's mapping symbols
  once. Each such call used to read all of the object's local symbols.
- A raw image with gaps of 1 MiB or more is written as runs into a sparse
  file, never assembled in memory.
- Erratum stubs of an output section beyond branch reach share groups of whole
  pages. A stub behind each input moved later code to other page offsets,
  which made new sites, and the link was laid out 88 times.
- `FileClaims` (`bald-script-claim`) narrows a script's rules to one file once
  that file's sections have tried as many rules as there are.

`subprocess.run(timeout=...)` in Python polls with sleeps that double up to
50 ms, so timings taken around it cluster at 7.6, 15.7, 31.8, 64 and
114 ms. Use `timeout 60 COMMAND` instead.

## Memory and Wasm shapes (4-core cloud VM, 2026-12-23)

Small or odd inputs under a 2,500 MB cap, at sizes N and 4N, against LLD.
Peak RSS (or CPU time) of the baseline release build and of a `ci-test`
build with the fixes:

| Link | Before | After |
|---|---:|---:|
| Wasm `-r`, 200 MB of objects, mostly debug sections | 1,097 MB | 592 MB |
| The same, `--no-gc-sections` | 864 MB | 505 MB |
| Wasm, 358 KB archive, `--threads=1000` | 2,053 MB | 33 MB |

- An explicit `--threads` is a limit for Wasm archive workers. They get
  64 KiB of input each, since every one takes a 2 MiB chunk.
- wasm-ld itself aborts or runs out of memory on most objects that declare
  billions of items, where Bald reports a truncated section.

## Unusual shapes in relinks and other formats (Ryzen 9 7950X3D, 2026-12-23)

The ELF shapes above again, each as a relink with nothing changed and after
a one-byte edit of code, and 82 Mach-O, PE and Wasm shapes against LLD.
Unchanged relinks took 3 ms for most shapes at either size. What cost more
than a full link:

- **Maps and saved state.** With `-Map` and a cache, an ELF link hashed
  every input on one thread, and read the map back, before it released the
  build, to keep a copy for the next link. It did so even for maps over the
  64 MB limit, which it then dropped, and for `--cref` links, which are
  never reused. The copy is now made only when it can be used, with its
  hashes on the pool, and after the release if there are more than 4 MB of
  map and inputs to read. (Always after it, 3 of 9,000 pairs of tiny links
  run back to back on a busy host linked in full the second time: a link
  waits for its predecessor's teardown for 50 ms at least but not for ever.)
  An unchanged relink no longer rewrites the copy it just checked.

  | Link with `-Map`, saving state | Before (ms) | After (ms) |
  |---|---:|---:|
  | Clang release (113 MB map) | 210 | 189 |
  | Godot debug (224 MB) | 968 | 859 |
  | Clang debug (788 MB) | 3,628 | 3,076 |
  | 80,000 sections, first link | 43 | 26 |
  | 80,000 sections, unchanged relink | 70 | 18 |

- **Library searches.** The relink check asked for each path a `-l` had not
  been found at. It now lists a directory with 64 or more of them once, as
  the search itself does. 200 libraries sought in 800 directories: 36 to
  23 ms. LibreOffice's 3,716 misses are spread over too many directories to
  change.
- **Wasm `--wrap`** scanned every symbol per option: 12,000 of them took 144,
  now 52 ms (wasm-ld 50 ms).

No other Mach-O, PE or Wasm shape grew faster than about four times for four
times the input, and none lost to LLD.

## Large MinGW links (Ryzen 9 7950X3D, 2026-12-24)

Until now the largest PE link measured on Linux was 40 MB of ripgrep. LLVM
built with `clang --target=x86_64-w64-mingw32 -g -gcodeview -O0` and ruff's
debug build for `x86_64-pc-windows-gnu` gave links of 0.2 to 2.3 GB, and
showed work that small ones hide. Medians of 7 interleaved runs, ms:

| Link | Before | After |
|---|---:|---:|
| Clang, debug sections kept in the image (614 MB) | 4,469 | 2,885 |
| LLD, likewise (235 MB) | 1,713 | 1,169 |
| ruff debug, DWARF | 204 | 141 |
| ripgrep, sqlite, zstd, 8,000 small objects | | unchanged |

- **The COFF symbol table** was made on one thread: 1.8 s of the Clang link.
  Each row looked its name up by hash, though extraction had recorded the
  name's ID. Runs of objects now gather rows in parallel. LLD lists a symbol
  where the first input names it, so rows compete for each definition with an
  atomic minimum of their input positions, and rows that lose are dropped
  before sizes and offsets are known. Names are packed in runs that start
  where no tail is shared, each by the proven `pack`.
- **Loops over every section or symbol for a few objects.** Import
  descriptors, import groups, auto-import candidates, `.refptr` sections,
  `/ENTRY`-like directives, the check for a DWARF tail and its shift each
  took 30-70 ms on one thread, mostly in cache misses. They now find the few
  objects in parallel and handle those in input order as before.

### PDBs, maps and Control Flow Guard

Medians of 5-9 interleaved runs, ms, over the changes above:

| Link | Before | After |
|---|---:|---:|
| Clang `--pdb=` (2.3 GB PDB) | 5,203 | 4,286 |
| LLD `--pdb=` (0.8 GB PDB) | 2,031 | 1,710 |
| LLD `--guard-cf` | 1,690 | 1,400 |
| LLD `-Map=` (727 MB map) | 2,945 | 2,005 |
| ruff debug `-Map=` | 238 | 222 |
| Mach-O rust-analyzer debug `-map` (108 MB) | 780 | 502 |
| Mach-O rust-analyzer release `-map` | 212 | 144 |
| `ty_wasm` `-Map=` (95 MB) | 556 | 514 |

- **PDBs** were built on the heap and written by one `write`. They are now
  built in a mapping of the file (`bald-output-mapped`), as images and large
  maps are. Eight threads fill it: `pe-pdb-msf` took 382 ms with 8, 535 with
  4 and 652 with 24, against 1,318 before.
- **The image's buffer** came from memory that earlier phases had freed, so
  the allocator zeroed it on one thread, with the room for a symbol table
  after it: 80 ms, or 340 with more freed memory (`--guard-cf`,
  `--export-all-symbols`). A large image is now zeroed in parallel, and its
  room not at all. Links whose buffer was fresh are unchanged.
- **Map text** is rendered in parts of 2,048 contributions (PE) or 4,096
  symbols (Mach-O) and joined. A Mach-O map also looked for each stub's and
  GOT slot's dylib through every export of every dylib.

### Exporting every symbol

`--export-all` for Wasm took 2.35 times the plain link, and
`--export-all-symbols` for MinGW 1.4 times. The Wasm sorts looked each
export's rank up by name at every comparison; each is now looked up once. The
MinGW filter runs per object in parallel, as does the reading of
`-exclude-symbols` directives, of which Clang writes one for every hidden
function in every object that has a copy. Medians of 5 interleaved runs, ms:
`ty_wasm` 825 to 545, its release build 317 to 196, `ruff_wasm` 486 to 338,
LLD for MinGW 1,736 to 1,479.

### Keeping relocations (`--emit-relocs`)

A Wasm link with `--emit-relocs` took 2.1 times the plain one, almost all of
it for the `reloc.*` sections on one thread. `bald-wasm-reloc-sections` now
translates and encodes them in jobs of 256 functions, 256 data segments or
one custom section. Compilers list relocations by offset and jobs follow the
layout, so the parts are only sorted if a check finds them out of order. The
module keeps room for these sections, where appending them copied all of it
once more, twice through temporaries. Medians of 11 interleaved runs, ms:

| Link with `--emit-relocs` | Before | After | rust-lld 1.100 |
|---|---:|---:|---:|
| `ty_wasm`, debug info | 763 | 477 | 1,308 |
| `ruff_wasm`, debug info | 389 | 267 | 701 |
| `ty_wasm`, release | 182 | 161 | 352 |

That is 1.3-1.4 times the plain link. The rest is mostly the larger module to
write and the symbol table, which is made on one thread.

## Large WebAssembly links (Ryzen 9 7950X3D, 2026-12-24)

ruff's `ruff_wasm` and `ty_wasm` crates, built for `wasm32-unknown-unknown`,
are the first real Wasm links measured here with more than 100 MB of input.
They used one or two CPUs in every phase. Medians of 7 interleaved runs, ms:

| Link | Before | After | rust-lld 1.100 |
|---|---:|---:|---:|
| `ty_wasm`, debug info (195 MB) | 594 | 357 | 923 |
| `ruff_wasm`, debug info (93 MB) | 320 | 222 | 535 |
| `ty_wasm`, release (37 MB) | 165 | 121 | 291 |

- **The pool was sized by the first archive read.** A small one gave a link
  of 490 MB three or four workers. Archives of 96 MB or more in all now ask
  for every worker. A lower limit is wrong for small Rust programs, which
  read little of the 25 MB of standard library they link: 24 MB made
  `core-rust-collections` take 7.5 ms, not 5.1. Reading the size of every
  object as well cost 256 small ones 0.6 ms.
- **Debug strings** were merged on one thread (80 ms of `ty_wasm`). They are
  now split into batches, made unique in 64 tables by hash, and laid out by
  `bald-string-tail`: sorted by their reversed bytes, a string that ends any
  earlier one ends the one before it, so each chunk is laid out on its own.
- **Joining custom sections, and writing the module.** The sections are
  copied in parallel, with room for the metadata that follows (without it,
  appending the names copied the whole module again: 80 ms). A module of
  16 MB or more is written through a mapping, by 4 threads: 49 ms, against
  87 ms for `write`; 22 threads took 53.
- **Export order** hashed every symbol name to rank a few exports. It now
  keeps only the exported names.

What is left is spread thin: about 180 ms of `ty_wasm` runs on one thread,
in 20 passes of 2-10 ms each.

### Reusing a link with a large map

A link whose map was over 64 MB was never reused, nor one whose cache left
out the hash of an input (with `--no-fork`, and always for Wasm, inputs over
4 MB). ELF, Mach-O and Wasm links now share one record
(`bald_relink_artifact::map`). It names the recording's generation instead
of a hash of every input, and a map over the limit by its file's identity
instead of a copy. Such a map is reused where it is, with a new time, if
nothing has touched it; if something has, the link is a full one.

| Unchanged relink with a map | Map | Before (ms) | After (ms) |
|---|---:|---:|---:|
| Clang release | 113 MB | 176 | 13 |
| Firefox release | 210 MB | 322 | 16 |
| Godot debug | 224 MB | 765 | 51 |
| Godot debug, `--no-fork` | 224 MB | 1,310 | 51 |
| Clang debug | 788 MB | 3,150 | 170 |
| Mach-O, 200,000 functions | 87 MB | 609 | 9 |
| Wasm, 100,000 functions | 89 MB | 431 | 7 |
| Wasm, 10,000 functions | 8 MB | 43 | 11 |

A one-instruction edit of the Mach-O link is now patched: 622 to 45 ms.
First links are level. What is left is hashing the output, which the record
also names: a patch that dies before it records its map must not leave the
old map standing for the new output.

PE links already proved large maps in place with their other side outputs
(90 MB: 17 ms). With `--no-fork` the cache left out the hashes of inputs
over 4 MB, although the link had just taken them for the record of those
outputs. No later link could then prove its copies of them, and each
unchanged relink made them again. The cache now gets the hashes: 201 to
20 ms.

A PE relink also renewed only the image's time. Ninja, told that a link
makes a PDB or a map, found it older than a touched input and linked again
on every build. A relink now dates those too, and leaves alone an import
library whose contents hold, as a full link does.

To test reuse, build the reference link in another directory: moving the
output aside and back changes its times, and every relink is then full.

### Caches that grew with every relink (4-core cloud VM, 2026-12-23)

Long histories of edits (40 files of 50 functions, `-g`, one line changed per
link). A link keeps the results of earlier ones for edits that are undone, and
only 128 MB of them was too much:

| Link | Output | Cache before | after | Relink before | after | Cold before | after |
|---|---:|---:|---:|---:|---:|---:|---:|
| Mach-O `-r`, 250 edits | 2.1 MB | 118 MB | 24 KB | 252 ms CPU, 313 MiB | 25 ms, 16 MiB | 19 ms, 15 MiB | 23 ms, 15 MiB |
| Wasm `-r`, 60 edits | 1.9 MB | 122 MB | 1.1 MB | 55 ms CPU, 106 MiB | 48 ms, 78 MiB | 20 ms, 40 MiB | 30 ms, 40 MiB |
| ELF `--gdb-index`, 100 edits | 2.6 MB | 15 MB | 9 MB at most | 19 ms CPU, 13 MiB | 26 ms, 14 MiB | 16 ms, 9 MiB | 19 ms, 15 MiB |

The figures are of the last edit. "Before" is a release build and "after" a
ci-test build on a busier machine, so compare a relink with its own cold link.
Wasm `-r` still cost about twice its cold link then; only the growth was gone
(see the next section).

- A cache (`bald-relink-store`) now keeps history up to twice the size of the
  output or of the link's own results, 4 MB at least, the last used first. Age
  by last write would drop a file's original result as soon as it is edited.
- `elf-reuse` and `pe-reuse` keep the 128 MB limit. Patches read their state
  there with `Session::retained`, which does not count as a use, and only a
  full link can make it again. Neither grew in these histories.
- Mach-O `-r` kept a record for each relocation and Wasm `-r` one for each
  chunk. As ELF `-r` already did, they now do so only for links with fewer
  than 1,024 relocations (`bald_relink_reuse::few_records`): looking a record
  up costs more than the addition it saves. Wasm `-r` has since stopped
  keeping any: at 90 chunks, making or looking up the records cost over twice
  the relocation itself, even with half of them reused.

### Winning back relinks after the audits of 23 and 24 December (4-core cloud VM, 2026-12-24)

Several correctness fixes had made incremental relinks slightly slower. None
was reverted; the relink path does less work around them instead. Figures are
millions of instructions under Callgrind (one thread, `--no-fork`), as the
machine was too noisy for times. All builds are release builds made the same
way. "Audits before" is e91a2a954, "after" 412b13ae1, and "now" is 412b13ae1
with the changes below. Each row adds up the relinks after edits to one source
file (five for ELF, two or three for PE).

| Relinks | Audits before | after | now | now against before |
|---|---:|---:|---:|---:|
| ELF x86-64, Lua | 33.27 | 36.25 | 31.25 | −6.1% |
| ELF x86-64, Zstandard | 68.15 | 70.45 | 62.25 | −8.7% |
| ELF x86-64, HarfBuzz | 86.30 | 100.37 | 80.98 | −6.2% |
| ELF AArch64, Lua | 38.17 | 40.30 | 35.11 | −8.0% |
| ELF AArch64, Zstandard | 112.44 | 115.41 | 108.27 | −3.7% |
| ELF AArch64, HarfBuzz | 152.94 | 159.60 | 143.35 | −6.3% |
| PE GNU mode, patches: Lua | 64.93 | 66.00 | 61.39 | −5.5% |
| PE GNU mode, patches: Zstandard | 52.40 | 52.95 | 48.84 | −6.8% |
| PE GNU mode, patches: HarfBuzz | 75.38 | 76.26 | 69.22 | −8.2% |
| PE LLD mode, patches: Lua | 41.73 | 42.04 | 39.71 | −4.8% |
| PE LLD mode, patches: Zstandard | 38.64 | 38.90 | 36.58 | −5.3% |
| PE LLD mode, patches: HarfBuzz | 35.58 | 35.77 | 34.63 | −2.7% |
| PE GNU mode with DWARF, planned again: HarfBuzz | 3,373 | 3,404 | 3,360 | −0.4% |
| PE LLD mode, planned again: HarfBuzz | 457 | 425 | 373 | −18.3% |

The changes left ELF cold links level (within 0.02%). Cold PE links with
`--incremental` became 1 to 16% cheaper, as they record the same state. The
PE outputs of all three builds were identical.

What the audits cost, each commit against its parent:

| Commit | Lua | Zstandard | HarfBuzz |
|---|---:|---:|---:|
| f8b2e61fe, pointers to a moved function, x86-64 | +7.4% | +1.8% | +12.2% |
| 1cc0ba88b, checksums of cache records, x86-64 | +0.6% | +0.2% | +0.8% |
| 92f22c330, old symbols of merged constants, AArch64 | +0.2% | +0.1% | +0.1% |

- PE in GNU mode lost 1.0 to 1.7%, not between e91a2a954 and 630b36d5c (at
  most 0.1% for GNU-mode patches) but later. In Lua it was mostly de7292ddf: it
  searched the image's contributions for every static symbol, though the
  answer matters only for objects placed again. The patch now asks that first.
- **ELF**: a re-placing patch hashed every name and address it met to find the
  few that matter. `bald-elf-replace-filter` refuses most of them with a small
  bit table first; whatever passes is still looked up exactly.
- **PE**: names of up to 240 bytes are hashed without copying the hash's
  default secret, small pieces of an archive's proof are gathered before
  hashing, and an archive's members are parsed for ELF objects only where a
  walk over their headers finds that one may be there.
- Part of the saving is memory that is no longer zeroed. Callgrind counts each
  byte of `rep stosb` as an instruction, so times gain less than these figures.

**Costs that remain, as the fixes need them**: comparing the checksum of a
cache part when it is first used, and following each pointer to a function
that moved. Leaving either out would bring back wrong output.

**`--gdb-index`** relinks did not become slower. The 19 and 26 ms above came
from different kinds of build. With the same kind, the 99th edit of such a
history costs 33.28 before the cache limit and 33.29 now, and an edit that
keeps the sizes 2.17 and 2.25. An edit that changes them links in full, so it
costs about as much as a cold link (36.8).

**Wasm `-r`**, one edit whose link falls back to a full one:

| Files | Cold, no cache | First link before | now | Relink before | now | Relink patched before | now |
|---|---:|---:|---:|---:|---:|---:|---:|
| 40 | 66.4 | 95.7 | 79.3 | 98.0 | 81.7 | 6.20 | 6.07 |
| 120 | 371.6 | 541.5 | 439.5 | 553.9 | 452.6 | 21.7 | 20.9 |

- A relink in full still costs 22 to 23% more than a cold link (it was 48 to
  49%).
  At 120 files that is mainly hashing the placed sections (about 46), which is
  part of the recorded format, writing the snapshot (34), and reading the old
  one before declining it (9).
- Most edits with `-g` fall back, because the recorded structure covers the
  contents of the debug sections. Treating `.debug_*` sections of unchanged
  length like data would let those edits patch. It needs a new format version
  and has not been tried.

## Options that still ran on one thread (i9-14900K, 2026-12-23)

A sweep of about 90 options over the README links, in both modes, looking for
options that cost far more than their work. Medians in ms, ext4, fresh output;
all outputs and reports are byte-identical except where noted.

| link | before | now | Mold 3.0 |
|---|---:|---:|---:|
| Clang release, `--build-id=sha256` | 227 | 121 | 184 |
| Godot debug, `--build-id=sha256` | 995 | 448 | 682 |
| Clang release, `-Map` | 184 | 156 | |
| Godot debug, `-Map` | 929 | 602 | 903 |
| Chrome x86-64 release, `-Map` | 1,951 | 1,627 | 1,872 |
| Clang release, GNU mode, `--separate-debug-file` | 276 | 156 | 185 |
| Godot debug, GNU mode, `--separate-debug-file` | 975 | 851 | 646 |
| Clang release, GNU mode, `--sort-section=name` | 204 | 142 | |
| Firefox release, GNU mode, `--sort-section=name` | 462 | 242 | |
| Clang release, `--cref` | 168 | 131 | |
| Godot debug, `--cref` | 727 | 583 | |
| Clang release, GNU mode, `--cref` | 241 | 183 | |
| Godot debug, GNU mode, `--cref` | 859 | 638 | |
| Firefox release, GNU mode, `--cref` | 484 | 351 | |

- **SHA-256 build IDs** hashed the whole file on one thread. Files over 1 MiB
  now hash as SHA-256 of their 1 MiB pieces' digests and the length, **so the
  ID of such a file changed** and is no longer `sha256sum` of the image. No
  user contract needs that: LLD and GNU ld have no such style, and Mold's
  `sha256` is a BLAKE3 digest.
- **Debug files in GNU mode** were as large as the program (220 MB for Clang,
  now 27 MB): GNU ld's layout has `.note.ABI-tag` after the code, and the file
  kept it at that offset behind a hole that was written out. Such notes now
  move towards the start, as objcopy does. Mold still won
  Godot; see "Debug files written with the program" below.
- **Map files** gathered their rows, symbols and extras serially.
- **Sorting by section name** looked up two cold section headers for each
  comparison. The names are now looked up once, in parallel. The sort of GNU
  mode's text groups shares the code, but plain GNU links stayed level.
- **`--cref`** filled one hash table and one buffer serially. Both modes'
  tables are now built in 64 shards by name and printed in parts. In GNU mode
  the shared libraries' names are still added on one thread.

### Tracing symbols in LLD's order (`-y`)

ld.lld mode prints a trace in the order LLD meets the symbols, which follows
its walk through the inputs and into each archive member at the reference that
pulls it in. Bald replayed that walk over every symbol with string-keyed sets
on one thread: 320 ms for Godot debug, the one option that lost to Mold.

The order turns only on the names that a linked archive member defines and
something strongly refers to. These and the traced names are now found and
numbered in parallel (`plan.rs` in `bald-elf-symbol-trace`), and the replay
visits their events alone, with arrays. Medians in ms:

| link | before | now | Mold 3.0 | without `-y` |
|---|---:|---:|---:|---:|
| Godot debug | 749 | 462 | 667 | 431 |
| Clang release | 183 | 106 | 192 | 91 |

Every line is the same as before: up to 200,000 names traced over nine of the
README links, and 12,000 random links of archives, commons, weak references
and shared libraries.

## Partial links (i9-14900K, 2026-12-23)

`-r` over the README links' own objects and archives took far longer than the
full link: 811 ms against 90 ms for Clang. Nearly all of it ran on one thread
or was quadratic in the number of section names, which a partial link keeps
(Clang's objects name one string section for each function; Godot debug's
output has 1,052,031 sections). Medians in ms, ext4, fresh output. Every output
is byte-identical, also under 25 option sets in both modes on three of them.

| link | before | now | GNU mode before | now | Mold 3.0 |
|---|---:|---:|---:|---:|---:|
| Clang release | 813 | 321 | 575 | 309 | 2,148 |
| Godot release | 488 | 246 | 519 | 255 | 1,129 |
| Godot debug | 1,656 | 1,232 | 3,881 | 1,424 | 4,311 |
| Blender release | 488 | 312 | 655 | 342 | 713 |

- **Merge section names** were found by comparing with every earlier name: 200
  ms for Clang. Past 16 names a hash index takes over.
- **Each merged stream was checked against a zeroed table of all output
  sections**: 115 ms of `memset` on all threads. A stream has one section.
- **Deleted unwind records** (any COMDAT loser in GNU mode) sent every
  relocation and every section's bytes down the serial path, 2.5 s for Godot
  debug. The surviving records are now counted first, and rewritten bytes wait
  for the parallel copy like the others.
- The section contracts, unwind edits, COMDAT groups, symbol table and
  relocation, symbol and header tables are prepared or written in parallel.
  The symbols moved to `bald-output-rel-symbols`.
- The output's mapping is left to process exit, as for other outputs (58 ms
  for Godot debug).

Later the same day, Godot debug went from 1,191 to 1,099 ms, and in GNU mode
from 1,367 to 1,234 (Blender 313 to 288):

- Binning reads each section's header, name and rules in parallel first and
  assigns output sections in input order after (about 100 to 60 ms).
- The output is faulted in large folios, which the `-r` writer had never asked
  for. Eight writers are still the most that pay: with all threads Godot debug
  takes 1,199 ms.
  Not with compressed debug sections, whose tables leave holes in the mapping
  that a folio dirties: that took Godot debug from 1.5 to 2.3 s.

**Left.** Assigning output sections, and the planning loop of the content copy
(24 ms), are serial.

## Debug files written with the program (i9-14900K, 2026-12-23)

`--separate-debug-file` wrote the whole image to the program, copied a
gigabyte of debug sections to the debug file and dropped them from the
program's page cache again: 240 ms on top of Godot debug's 440. Mold hides
this by finishing the file in the background after it has reported success; a
build may read the file by then, so Bald does not.

The image is still written through one mapping, but the part that is not
loaded, the debug sections and the symbol table, is now backed by the debug
file (`bald-output-split-map`). The split afterwards stores only headers,
notes and the program's copy of the symbol table. `--gdb-index` with it builds
the index from the same mapping and puts it in the debug file directly; it
used to rebuild the image twice on one thread. Medians in ms, ext4:

| Godot debug | before | now | Mold 3.0 |
|---|---:|---:|---:|
| `--separate-debug-file` | 678 | 482 | 657 |
| the same, GNU mode | 707 | 515 | |
| with `--gdb-index` | 1,547 | 569 | 686 |
| with `--gdb-index`, zstd debug sections | 1,150 | 749 | |

- **The move must be by 2 MiB.** With 64 KiB the links took 2.4 s: ext4 caches
  the file in 2 MiB folios, which the kernel maps at once only where address
  and file offset agree modulo 2 MiB. Elsewhere each 4 KiB page faults and
  dirties the whole folio under its lock. So `block_shift` leaves up to 2 MiB
  of zeros after the headers of a debug file with 64 MiB of contents or more.
- **One layout for every route.** One thread, a file system or an option that
  splits the image afterwards gives the same bytes: the layout of the debug
  file depends on the image alone, and the split stores whatever is not where
  it belongs already.
- With `--gdb-index` the build ID no longer covers the index, which only the
  debug file holds and which follows from sections that the ID covers.
- With `--gdb-index` the inputs' `.debug_gnu_pubnames` and `pubtypes` stay out of
  the debug file even when no index can be made of them, as they already stayed
  out of an unsplit output: libmergedlo's is 542 MB instead of 1,747.
- `--incremental` leaves room between debug sections; those are still packed
  into the debug file afterwards.

**Benchmark.** `scripts/bench-elf-options.py` now times options, `-r` and GNU
mode, which is how these had gone unnoticed. Its first run found the
`--gdb-index` combination above.

## A search for losses against Mold (i9-14900K, 2026-12-23)

Bald in both modes and Mold 3.0 over the README programs: about 60 options,
partial links, 1 to 8 threads, small links, relinking over an old output, and
tmpfs. What lost, medians in ms:

| link | before | now | Mold 3.0 |
|---|---:|---:|---:|
| ClickHouse release, `-r` | 54,163 | 2,125 | 7,247 |
| Godot debug, `--repro` | 3,881 | 900 | 2,449 |
| Clang release, `--repro` | 405 | 144 | 345 |

Chrome x86-64 release with `-r` did not lose, but went from 2,281 to 1,879
(Mold 3,053).

- **Ordering `SHF_LINK_ORDER` sections** was quadratic in the number of their
  outputs. A partial link has one for each section described, ClickHouse
  hundreds of thousands: finding the distinct ones, a vector of counters for
  each file and a pass over all files for each output took 52 s.
- **`--repro`** read all inputs into memory, joined them on one thread and
  wrote the result. The archive is now laid out from the files' sizes and each
  input is read into its place (`bald-reproduce-archive`). A file that shrinks
  meanwhile is reported and filled up with zeros.
- **Compact relocations (CREL)** kept partial links' relocation rewrite on one
  thread; they are decoded first now.

**`--unique` on AArch64 did not finish.** Mold has no such option, but the
sweep found Bald at it for 37 minutes on Firefox debug before it was stopped;
now it takes 12 s, most of it five layout passes. The veneer planner had been
written for a few outputs, and `--unique` gives every input its own: it
searched a list of outputs for each branch, read all inputs for each output
(for the boundary index, for each boundary query and to move the inputs), and
compared each veneer group's output with all others. More than 16 outputs now
get a sorted list of their inputs' starts from one pass. Ordinary links are
byte-identical, as are 150 random ARM and AArch64 links of 20 to 60 outputs.

**GNU mode with many shared libraries**, medians in ms:

| release link, `--flavor ld.bfd` | before | now | Mold 3.0 | default mode |
|---|---:|---:|---:|---:|
| Blender | 351 | 307 | 284 | 160 |
| libmergedlo | 289 | 256 | 256 | 157 |
| ClickHouse | 788 | 768 | 868 | 548 |

GNU ld's order is replayed once in full for each round of `--as-needed`
libraries that activate: five walks for Blender. Skipping a replay was unsound
when tried (2026-12-22). About half of selection's 164 ms was not in the walks,
though, and a walk repeats much that cannot have changed:

- **Which definitions and strong references a member has** is listed once, in
  parallel (`bald-resolve-extract-walks::lists`), for all walks. Most
  definitions of a C++ link are of names nothing asks for; each walk read them
  all, and looked each up in a filter to prove it unused. References are listed
  whether or not a shared library hides them, since activation can change that.
- **Group passes** number their names in one sharded table that replays share.
- **The needed-library query** passed over every input, archive members
  included, for each name to find the libraries and for each library to find
  its group's end: 7 ms of libmergedlo.
- Visits yet to come are kept unsorted until their turn.

Selection is unchanged: 25,000 random links of archives, groups and
`--as-needed` libraries gave the bytes they gave before. The lists are only made
for large links, so 20,000 of those ran in a build that always makes them.

**A repeated walk is not walked again** (`bald-resolve-extract-replay`), which is
14 of Blender's milliseconds. Each round is still set up in full, but if it would
start from what the last one started from (the members' resolved symbols, the
first references, the group passes and the shared providers of COMMON names), it
takes that one's end. Of Blender's five walks the last two are such, though
libraries had activated in between. This is not the skip that was unsound: what
follows a walk still runs with the new libraries.
39,000 random links favouring several rounds gave the same bytes and reused 413
walks; with the comparison of members left out, 33 of 10,000 differed.

**Tried and dropped: activating libraries in steps.** All that a selection needs
become active, the members are selected once, and the result stands if that
selection still needs all of them. It saved Blender 10 of 308 ms, and random
links refuted the argument for it twice, each time in about 1 of 20,000:
- A library in a group can hold itself in the link: the group is read again, so
  once active the library draws in the member that then needs it, and the check
  passes. GNU ld drops it.
  `an_as_needed_library_in_a_group_does_not_keep_itself` has the smallest case.
- A walk also reads which libraries the selection before it needed. In one step
  that is out of date, and walking again until it settles costs most of the gain.
  Settled, one link differed from the code of the time and agreed with GNU ld,
  which led to two selection bugs (fixed 2026-12-24, see compatibility.md).

Which libraries count as candidates varies between runs of one link: the filter
of queried names has false positives that depend on the process's hash seed.
Nothing refers to those names, so the output does not vary.

**Group trackers and the needed-library query** (12 ms of libmergedlo): events are
collected only for names that archives ask about, not for every definition of
every shared library, and the cache of a name's defining libraries is keyed by
the hash that searches use. Small links build none of these tables: to compare
them by fuzzing, force `lazy_shards`, `eager_member_resolution` and
`prune_lazy_definitions` in both builds.

**Is the order needed at all?** Yes, but it seldom changes these programs. Of the
names Blender refers to, 1,542 are defined by an archive and a shared library and
256 by several members (ClickHouse 82 and 2,202), so a proof that no name has two
providers never applies where walking is slow. The members selected are the
default mode's in Blender, one fewer in libmergedlo, and 253 differ in ClickHouse,
mostly copies of one Rust crate in several archives.

Not done: resuming in the middle. Blender's third walk differs from the second
in its last 5% only, but 134 members' symbols differ from the first third on, so
it is not enough to compare inputs, and a copy of the walk's state at some point
before would be needed for at most 8 ms. libmergedlo has two walks of 2 ms.

## Many ELF links at once (Ryzen 9 7950X3D, 2026-12-22)

32 Clang release links, all started together or a few at a time (seconds for
all 32, best of 3):

| at once | Bald | Wild | Mold | LLD 23 |
|---:|---:|---:|---:|---:|
| 1 | 4.40 | 5.81 | 8.04 | 12.71 |
| 4 | 2.84 | 2.96 | 5.36 | 4.67 |
| 16 | 2.74 | 2.53 | 4.81 | 3.35 |
| 32 | 2.95 | 2.51 | 5.08 | 3.38 |

From 8 links up the machine is bound by memory: both linkers move about
42 GB/s through DRAM, and a link that takes 1.3 CPU seconds alone takes 2.4.
Bald reads and writes 3.9 GB per link, Wild 3.3 GB, for a 224 MB output.
Bald's extra is spread over layout and resolution; the largest single costs,
zeroing, copying and hashing the output, are Wild's too.

Not kept: letting the output write use every CPU when other programs are
busy (`enter_output_placement` narrows it to the large-cache die, so the end
of a batch leaves the other die idle). It raised use from 27 to 32 CPUs and
CPU time by 16%, but 32 links ended only 2% sooner and 8 or 16 no sooner.
Only moving fewer bytes helps here.

## Static bald-elf (Ryzen 9 7950X3D, 2026-12-18)

Issue #47 asked whether a static bald-elf starts faster. bald-elf built
with `-C target-feature=+crt-static -C relocation-model=static` (glibc's
`libc.a`, GCC's `crtbeginT.o`, the hot-function order applied) against the
stock dynamic non-PIE build of the same source:

- `--version`: 1.11 ms against 0.74 ms (medians of 300 interleaved runs).
  A third of the static binary's cycles there are
  `classify_object_over_fdes` and `read_encoded_value_with_base`, called
  from `__register_frame_info` in `crtbeginT.o`'s `frame_dummy`: GCC 13's
  libgcc sorts every FDE of the 55 MB of code into its lookup tree at
  registration, about 0.35 ms each start. The loader work the static build
  saves is smaller than that.
- Links (scorecard, 16 paired rounds): musl and archive-01 5-8% slower,
  cxx-release 2-6% slower, shared-dso and rust-release within 1-5%
  either way.
- Correctness: native links and GCC's plugin worked, but the LLVMgold
  plugin host crashed (SIGSEGV) loading the plugin: static glibc cannot
  `dlopen` a library that needs `libc.so.6`, as LLVMgold, through
  `libLLVM` and `libstdc++`, does.

So there is no supported static configuration to adopt. Substituting
`crtbegin.o` for `crtbeginT.o` skips the registration but has no
correctness guarantee for unwinding, and does not fix plugin loading.

## Cloud-written Mach-O and ELF perf branches on real hardware (Ryzen 9 7950X3D, 2026-12-19)

About 40 `perf/*` branches were written and micro-benchmarked in a cloud
environment, then measured here in paired, interleaved A/B runs. The Mach-O
cross workloads (4-23 ms) are too noisy (±5-10%) to judge them. A
rust-analyzer arm64 cross link was used instead: debug 905 MB in, 435 ms,
about ±1.5%; and release. A synthetic 197 MB arm64 image covered islands.

Landed: `work-stealing-gc` and postorder export tries (RA debug -2.8%),
`single-pass-fixups` (byte-identical, CPU -1.5%), and `watched-islands`
(197 MB image -6% wall and CPU, every call resolving as before). Also new:
`__unwind_info` sized by placed entries, which took the RA debug output
from 218.5 to 211.6 MB (LLD: 211.4) at -2.5% wall.

Not landed, and why:
- Compressed `__unwind_info` pages landed separately (c27f624132), sized
  before addresses by the placed entries' runs and encodings: openssl
  101.8 -> 30.9 KB, sqlite 21.1 -> 8.1 KB, RA release 509 -> 463 KB, with no
  link-time change. Tables with 256 or more DWARF entries (Rust) are written
  in folded regular pages: lld's mixed pages come out almost all regular.
- `compact-unwind-layout` (+16-18%) and `unwind-reuse` (+10-26%) moved
  the unwind encode from relocation, where it overlaps the export trie and
  dyld planning, into layout, with at least two encodes. On RA it fell
  back anyway: 87% of its entries are DWARF mode, so compressed pages
  barely help Rust. LLD writes regular pages there too. The size gap was
  the discovery reserve, now fixed.
- `stream-output` (+6%): the early symtab contends with relocation
  (symtab -53 ms, relocate +30, commands +45).
- `live-icf` (+10% with `--icf=all`): ICF and the dead-strip walk already
  run in a join (ICF 13-15 ms, walk 10-11 ms). Walking first and folding
  only live atoms would need ICF under about 3 ms to win.
- `sparse-archive-index` / `adaptive-archives` (openssl +8%): rlibs are
  excluded, and C archives are rescanned serially during extraction. On
  openssl, scanning and extraction take under 1% of samples, so there is
  little to win.
- `dense-global-targets`, `symbol-bases`, `reloc-storage`, `compact-gc`,
  `dense-imports`, `temporary-local-names`, `unwind-cursor` and
  `split-relocations`: within ±2% on wall and CPU. Each trims the short
  side of a join or adds serial setup. `unwind-cursor`'s forward-only
  lookup also silently misses out-of-order relocations.
- `prepared-inputs` and `elf-persistent-session`: embedded (library) links
  only.
- ELF relink stack (`elf-relink-repair-growth` .. `elf-persistent-session`):
  ruff, RA, typst and cmake series totals within ±1%, with identical
  patch, re-place and full counts. The inspection-byte and size refusals
  stop links before the new repair paths run.
- `icf-refinement`: +1.5% on chrome-release `--icf=all`, otherwise level.

## Mac-side work on Linux, and live-only pulls for ELF re-placements (Ryzen 9 7950X3D, 2026-12-19)

The December 18-19 Mach-O commits, measured on Linux against d8ceab3720
(main just before them):

- Cross-built Mach-O full links (rust-analyzer arm64 captures, 41 paired
  runs): debug wall 0.972, CPU 0.936; release wall 0.970, CPU 0.946;
  release `--icf=all` wall 0.999, CPU 0.971.
- ELF series (40 steps; outputs equal): incremental totals ruff 0.979,
  typst 0.988, rust-analyzer 1.003; full links within ±0.6%. The shared
  changes are the refusal-cost rule (`bald-elf-replace-spaced`) and the
  inspection's parallel read of changed inputs.

Which of them ELF lacked (code review): ELF's GC marker, one-pass
relocation scan, island planning and archive member digests already do
what the Mach-O commits added. Still open: the GNU-mode common-name scan
(`common_names::potential`) walks every object's and member's globals on
one thread, without the per-object `commons()` flag; ELF's state read
(`Fetching`) starts before the churn proof and is not cancelled when the
attempt declines; the archive retention proof reads every symbol table
where the state could prove it first.

Ported: only live sections of an edited object pull in definitions (as
Mach-O's 88ab1beea4). An edited object's every undefined name counted as
a reference, so dead code in a Rust codegen unit named functions the link
had collected, pulled their objects in, and those objects' references
more: every "the edit reaches N MiB of objects" refusal of the series
came from these pulls. Under `--gc-sections`, in an executable that
exports nothing by policy (`gc::Collection::Unknown`), `Reach::live_only`
walks an edited object from the plan's roots (names the changed objects
defined in the image, intrinsic roots) and through other changed objects'
definitions. A name only unreached sections use no longer pulls an object
the link holds; one an unloaded archive member defines still loads it, as
a full link loads a member for any reference. Against main 3b8fd18d75:
ruff 0.941, typst 0.924, rust-analyzer 0.983 (incremental totals, outputs
equal). Typst's steps 25 and 28-30 re-placed in 117-169 ms instead of
declining at ~380; rust-analyzer's 7 and 36 likewise (139 against 253 ms).
The walk adds ~0.5-1 ms to `replace-scan` per re-place.

Also ported: the GNU-mode common-name scan skips objects whose parser
found no COMMON symbol (`SymbolFeatures::commons`), as Mach-O's
862738f4be looks for commons first: firefox-release 1.2 -> 0.1 ms,
clang-release 0.6 -> 0.4 ms (the rest is archive members' summaries),
outputs identical. Scanning each file on its own worker as well saved
another 0.1 ms on clang and cost 0.02 ms on firefox: not kept.

## Mach-O cold links on the Mac (Apple M4, 2026-12-19)

The scorecard links (`scripts/bench-macho-captures.py` captures, cache
and incremental layout off) against main 90dca908d4, with per-phase
`--stats` and samply profiles. The phases that use few CPUs: `extract`
(2.3-3 CPUs; 17 ms on rust-analyzer debug, 13 ms on clang), `parse`
(~3.7 CPUs), `macho-commands` (3-5 CPUs) and, on the C++ links,
`macho-blobs` (one CPU; 6 ms on clang, 2.4 ms on swift-format: the
chained fixups are gathered, sorted and threaded on one thread).

**Optimization hints in folded code.** A link with a folded code atom
applied every object's ARM64 hints on one thread, since a folded atom
sits at its representative where another object's hints also write.
Deduplication (on from `-O1`) folds code in every LLVM link: clang 9.8
ms, lld 6.0, opt 5.4, libLLVM.dylib 6.7 ms of serial hint work. A hint
rewrites only instructions of one atom, so now only the hints whose atom
is folded or a representative wait, and apply afterwards in input order;
the rest apply per object in parallel. Hint time 2.0-3.6 ms; wall, 21
paired rounds: clang 0.963, libLLVM.dylib 0.952, lld 0.976, opt 0.975,
the Rust rows unchanged, outputs identical. Test:
`arm64_hints_in_folded_code_relax`.

**Chained fixups beside relocation.** `macho-blobs` gathered every
chained fixup after relocation, sorted them with a stable sort on one
thread (clang: 203k fixups, 3.5 ms) and numbered the imports. A fixup's
offset and a bind's import do not depend on the relocated bytes, so
`plan` now numbers the imports and sorts `(offset, index)` pairs in
parallel while the image is relocated; after relocation, only the rebase
targets are read, in parallel, and the encoder's sort finds them in
order. Ordering by index keeps the stable sort's order for equal
offsets. `macho-blobs`: clang 5.8 -> 1.3 ms, swift-format 2.4 -> 0.6.
Wall, 15 paired rounds: clang 0.958, libLLVM.dylib 0.954, opt 0.969,
swift-format 0.968, lld 0.983, Rust rows 0.97-1.01; all 13 outputs
identical.

**Name interning, tried and not kept.** Interning the input names at the
start of `prepare` runs on one thread beside the atom split. Measured
while a build ran, it looked like rust-analyzer debug's critical path
(50 ms against the split's 28). On a quiet machine it is not. Two
designs, both with the serial IDs and identical outputs: 64 index shards
by hash bits 32-37 (serial interning over them took rust-analyzer's join
from ~50 to ~34 ms), and filling the shards in parallel then ranking
first occurrences (join 28 ms). Wall against main, 11 paired rounds:
sharded serial 1.010 geomean, parallel on top of it 0.995. The parallel
fill made clang and typst 2-5% slower when measured beside a build. Not
worth the code; the diff was not kept.

**ICF candidates.** `macho-icf` on clang (38-40 ms at 6.5 CPUs) waits
on code folding, not liveness: the candidates' hashes (`prepared`, 5-20
ms, parallel), then finding repeated hashes through two hash sets on one
thread (2 ms for 158k candidates), a serial compact-unwind scan (1 ms)
and fold inserts into an unreserved map (1.2 ms). The repeated hashes
are now found by sorting `(hash, index)` pairs in parallel, the scan
runs per object in parallel and the maps are reserved: clang 0.987 over
21 paired rounds, other rows unchanged, outputs identical.

**Tried and not kept.**

- Writing the output through a shared mapping. `macho-commands` is
  almost all a wait for the link-edit writers: one thread `pwrite`s the
  symbol and string tables (rust-analyzer debug: 96 MB in ~15 ms; clang:
  22 MB in 18-50 ms, beside the image tail's writer). On APFS, parallel
  `pwrite`s to one file do not scale (96 MB: 15 ms from 1 to 4 threads),
  while parallel copies into a mapping take ~7 ms standalone. In the
  linker (file grown once on the main thread, the image tail and both
  link-edit writers copying 1 MB chunks into mappings), every row got
  slower: 1.06-1.16, outputs identical.
- Choosing each name's definition in parallel (`graph::definitions`, 1.2-
  1.8 ms on one thread before reachability; an atomic minimum of
  weakness, object and symbol per name). Wall 1.00-1.02, geomean 1.006.
  The rest of liveness is parallel except `live_support` (1.3 ms); the
  walk is ~9 ms on rust-analyzer debug.
- `macho-icf` on rust-analyzer debug is bound by the serial name
  interning beside the atom split (33 ms; see above).

**Benchmark lessons.** A binary's start-up time depends on the file:
the same bytes copied to a new file ran `--version` in 2.28-2.60 ms. A
new build compared against an older file of main can look 2% slower on
small links (ripgrep debug) for no code reason; compare fresh copies of
both, or check with an A/A run. And no timing beside a Cargo build: it
moved rust-analyzer debug's main from 228 to 261 ms.

## Mach-O workers and patch pauses on the Mac (Apple M4, 2026-12-22)

The Mac is a fanless MacBook Air (4P+6E). Links run back to back throttle
it: rust-analyzer release went from 70 to 112 ms within a few minutes. The
cold-link figures below slept 0.35 s between links.

**A null link was noted as a link in full.** `bald_elf_replace_spaced::linked`
stores what the last link in full took, and `bald-patch-ledger` weighs
patches against it. The Mach-O driver starts that clock before it knows
whether anything changed, so a relink that changed nothing stored its own
2 ms. Every patch after it then counted as lost, and after two edits the
ledger paused patching for 4 links, then 8, up to 64. A paused link looks
for no change either, so rebuilding with nothing changed cost a full link
too. A resting link patched in place overwrote the time the same way. Such
links now call `stood_in`. ELF and PE start the clock only once a relink
is known to be needed in full, so they did not have this. Test:
`only_a_link_in_full_is_what_patches_are_weighed_against`.

One run each of a first link, then 11 relinks (one byte of the largest
object edited in 8, nothing in 3), default settings, total ms of the 11:

| | before | after |
|---|---:|---:|
| ripgrep debug | 241 (5 in full) | 93 (none) |
| ruff debug | 713 (5) | 146 (none) |
| typst debug | 994 (5) | 235 (none) |
| rust-analyzer debug | 2,817 (5; a noisy run) | 341 (none) |

Commit series rarely relink with nothing changed, so they showed little of
this.

**More workers while loading.** Links of 48 or more inputs loaded them on
the 4 performance cores and moved to a 10-worker pool only after `dylibs`,
if they had 750,000 relocations. `parse` and `extract` ran at ~3.8 CPUs for
that reason, not for contention. Starting with 8 workers, 17 rotated
rounds, 11 programs, against 4: 0.956 geomean (7 workers 0.963, 9 0.962,
10 0.983), every row's interval below 1. ripgrep debug gained most (0.902),
swift-format least (0.978).

Links side by side do not want them: 20 ripgrep debug links, 4 at a time,
were 12% slower with 8 workers each, 10 at a time 9%. So only the holder of
a lock on `bald-link.lock` in the user's temporary directory starts wide
(`bald-lone-link`); the rest keep 4. With the lock: 2 at a time 0.997, 4 at
a time 1.022, 10 at a time 1.006, within noise. Links of fewer than 48
inputs keep 4 workers: a Rust hello world was 10% slower with 8.

**A one-byte edit waited for a read it did not need.** 49109e2c09 had the
system read the whole incremental state (119 MB on rust-analyzer) while the
inputs were proved, for the general patch. A patch of plain bytes reads only
names there, and its own reads (old output pages, faulted in under a
`memcmp`) then waited for the disk: `patch-plain` 34 ms at 0.3 CPUs. Now the
first 8 MB are read then, and the rest once the stat sweep finds an input
of another size, which a plain patch always refuses (its structure hash
covers the length). Medians of 12 rotated rounds, ms, one byte of the largest object:

| | before | after |
|---|---:|---:|
| rust-analyzer debug | 41.7 | 13.1 |
| typst debug | 23.5 | 13.1 |
| ruff debug | 16.0 | 10.4 |
| ripgrep debug | 8.7 | 8.7 |

An edit that resizes the object: 0.99, 1.03, 1.00, 1.01, within noise.
With none of the state read before the sweep it lost 1-2 ms (1.01-1.07).
An edit of the same size that still needs the general patch (a changed load
command) now reads the rest late: 1.00-1.02 in the 8 MB prototype. Reading
the plain patch's output pages ahead gained nothing more.

**A patch left its own state cold.** After each patch the state was replaced
by a clone with the changed blocks written. The clone is a new inode: none
of its pages are in memory, so the next general patch read the whole state
from disk again, however soon it came. `replace_changed` now writes the
blocks into the file itself, under an exclusive `flock`. A link that maps
the state holds a shared one (`bald_output_clone::hold`), and then, or if
the file has a second name or is no longer the one read, the clone is made
as before. A write cut short fails the state's checksum, and the next link
runs in full. Medians of 10 rotated rounds, ms, an edit that resizes the
largest object:

| | clone | in place |
|---|---:|---:|
| rust-analyzer debug | 106.2 | 75.3 |
| typst debug | 50.2 | 37.2 |
| ruff debug | 32.4 | 26.1 |
| ripgrep debug | 13.5 | 12.2 |

These are relinks a second apart. After a build that fills memory the state
may have left the page cache all the same (not measured). Outputs of 7-step
edit sequences were byte-identical. 300 rounds of two links racing on one
cache, 36 of them with one killed, left a correct image each time.

The published image has the same trouble and cannot be written in place, as
macOS ties a signature to the inode. A rust-analyzer patch reads about
160 MB of its tables ahead (link-edit data 137, `__eh_frame` 17,
`__unwind_info` 9). Reading them in another order, or from a second thread
beside the state's, only moved the waiting between phases (0.99-1.00);
leaving them to page faults cost 4-19%.
With the state cached they are what a rust-analyzer patch waits for
(`patch-body` 39 of 75 ms at 0.3 CPUs, comparing the unwind table). Tried
again then: `__unwind_info` first, without `__eh_frame`, without the string
table, and all before the state. None was faster (0.99-1.16 on
rust-analyzer and typst, 0.96-1.03 on ruff, within its noise).

**Tried and not kept.** Building extraction's name index in 64 hash shards,
with a definition's global position as its ID: 0-1% on large links, where
the serial insertions had looked like the critical path. The loading pool's
4 workers were.

**Benchmark lessons.** `--threads=N` with N at or above the CPU count is an
automatic link, not one of N workers. Two copies of a binary can differ by
0.6 ms on a C hello world (8%), which has none of the changed code to run.

## Serial stretches of Mach-O cold links on the Mac (Apple M4, 2026-12-22)

**Interning starts when the objects are loaded.** Interning rust-analyzer's
932,700 symbol names (468,325 distinct) is serial. It takes 25 ms alone and
35-38 ms beside the atom split, which it outlasted by 18 ms on one core (4 ms
on typst and ruff, 3 ms on a release rust-analyzer). The names are final once
the archive members are chosen, so a thread of its own
(`bald-macho-names-ahead`) now starts there and runs beside the last object
checks and the reading of dylibs too. Links under 32,768 symbols, or with one
worker, intern beside the split as before. Medians of 37-40 rounds, ms:

| cold link | before | after | ratio (95% interval) |
|---|---:|---:|---:|
| rust-analyzer debug | 234.8 | 229.0 | 0.975 (0.970-0.984) |
| typst debug | 136.6 | 133.7 | 0.978 (0.972-0.984) |
| ruff debug | 92.9 | 89.7 | 0.965 (0.954-0.971) |
| rust-analyzer release | 69.3 | 67.5 | 0.974 (0.964-0.980) |

**Benchmark lesson.** With another job running `cargo` now and then, the same
two binaries measured 0.995 with intervals 5% wide over 30 rounds. Waiting
until no `cargo`, `rustc` or linker runs, and dropping a round in which one
appeared, gave the table above.

**Three threads intern the largest links.** With its own thread, interning
still outlasted rust-analyzer's split by 10.6 ms (at most 0.7 ms on clang-21,
typst, ruff and a release rust-analyzer). From 786,432 symbols, three threads
now fill one atomic table with each name's first position
(`bald_macho_names::shared`), and one pass in input order gives the same IDs as
before. The wait is gone. A quiet run of the prototype took 0.975
(0.963-0.985) of the old time on rust-analyzer debug; the finished change took
0.92-0.95 on a busy machine, where the control ranged over 0.97-1.03. Below
the limit the extra threads take cores from the split: typst was 1.019 (1.010-1.026), clang-21
1.008. Checking for `section$` names in the numbering pass read every name's
bytes again and took half of it, so the inserting threads check.

**Swift executables: one alias read every definition.** SwiftPM passes
`-alias _<module>_main _main` for each executable, and choosing an alias's
definition first made a map of every definition in every object, serially.
Now the objects are scanned in parallel for the aliases' names alone, by the
hashes the parse kept, and the hashes of the stubs' exports are computed in
parallel too. swift-format debug: 0.915 (0.881-0.958), 24 of 60 rounds kept.

What is left there is `Foundation.tbd` (5.6 MB): its parse takes 5 ms alone
and 8 ms in the link, about 3 ms after every other stub is done, and
`libswiftFoundation` then waits for it. Reading its longest list (5 MB, 41,000
names) from four threads took 3.9 ms alone and gained nothing in the link:
0.927 with it, 0.915 without. Splitting atoms meanwhile cannot hide this wait:
archive extraction asks which names the dylibs export, so the objects are not
final before it ends. It could hide only the later dylib phase, 3 ms here.

A profile with `--no-fork` over an existing output ends with some 40 ms in
`unlink`, freeing the old file. By default the forked child does that after
the linker has returned, and the fastest links over an existing output take
as long as those without one.

**Page faults on mapped inputs.** In a C program over rust-analyzer's 885 MB
of inputs, touching a page took 0.56 us with one thread and 1.7 us of CPU with
eight, which contend. `MADV_WILLNEED` takes as long with eight threads as with
one (26 ms), and `pread` twice that. After other work had evicted the files
from memory a touch took 10-100 us, so a profile with much time in `memchr`
or in parsing at one core may be of a link whose inputs were read from disk:
read the inputs once before profiling.

**Sleeping workers are notified after the unlock.** Rayon notifies while it
holds the worker's lock, so on macOS the worker woke only to block on it. The
fork now unlocks first. Up to 100 rounds with a second copy of the old binary
as control: ruff debug 0.973 (0.965-0.980; control 0.998), a release
rust-analyzer 0.974 (0.947-1.022), ripgrep debug 0.998 (0.947-1.058).

**Writing the output has a floor.** In a C program on the internal SSD, 256 MB
in 1 MB `pwrite`s took, ms:

| | write | `close` | total, with a clone |
|---|---:|---:|---:|
| in file order | 42 | 1 | 45 |
| four threads, a quarter each | 17 | 40 | 59 |
| shared mapping, 1 or 4 threads | 22 | 40 | 66 |
| `F_NOCACHE` | 55 | 0 | 55 |

Setting the length first did not help the out-of-order writes. So writes must
be in file order, about 0.165 ms a MB, and a change that shortens `pwrite` may
only have moved the time into `close`, which no phase timer covers. Leaving
the file open until the process exits moves it once more, to whoever clones
the output next: the link alone became 0.96, the link with a clone 1.06. A
rust-analyzer debug image is 202 MB, 132 of them link-edit data, so about
33 ms of its cold link is this write.

**Tried on the link's end and not kept.**

- Placing the string table's names without copying them, then copying,
  hashing and writing it in 1 MB blocks: 1.03 with each worker writing its own
  block (out of order), 1.00 with one thread writing them in order.
- The same, with the symbol table placed beside relocation: 1.00, and 1.02
  with the image and link-edit data as one ordered stream. After relocation
  the link then waited for the write alone (34-38 ms on rust-analyzer), and
  relocation, sharing the cores, took longer.
- Writing the image from another thread while it is relocated: 0.996 over four
  programs, although the trial did not wait for final bytes, so a correct
  version cannot gain more.

**Tried on interning and not kept** (both before it had its own thread and
before the filter below, so within a noise of 2-3%): a name table that
prefetches its slots, 0.99; the shelved parallel interner, 1.03.

**Tried on archive extraction and not kept.** Extraction takes 15.5 ms on
rust-analyzer debug. Numbering the members' definitions from many threads and
skipping the selection's marks for names whose first definer is loaded: 13.6
ms, but whole links only 0.996, 0.998 and 0.989 (rust-analyzer, typst, ruff).
Prefetching in the lookups of references saves another 0.7 ms on
rust-analyzer and nothing on ruff.

**Idle search length.** 12, 32 and 128 rounds before a worker sleeps are level
on the Mac (0.99-1.00); 4 costs 3% and 512 costs 9%.

**Benchmarking beside other work.** Waiting for a quiet moment fails when the
other job never stops. Reading the system's CPU ticks around each link
(`host_statistics`) and dropping runs a fifth above the binary's own floor
kept a third to two thirds of the runs. With 10-25 runs left the intervals are
still 2-5% wide, so a gain under 3% needs 100 rounds and a control copy.

## The first run of a new Mach-O image, and the room it keeps (Apple M4, 2026-12-22)

**macOS scans a new image before its first run.** `XprotectService` reads the
whole file, once per new executable or dylib: about 0.2 s and 5-6 ms per MB.
The second run takes 2-6 ms. A 468 KB program takes 0.36-0.41 s the first
time, and so does the first `dlopen` of a tiny dylib (a proc macro is one).
Apple `ld`'s output pays the same, and the signature's page size and style
make no difference. Only the file's size does, so a byte of padding costs
an edit-run cycle about as much as a byte of code.

**The Developer Tools setting removes the scan** (measured 2026-12-23, macOS
26.1). With Terminal switched on in Privacy & Security > Developer Tools and
the Mac restarted, the first runs take 3 ms (a tiny C program), 12 ms (ruff),
13 ms (typst) and 11 ms (rust-analyzer) instead of 370, 591, 864 and 1212 ms,
and `XprotectService` uses no CPU. Switched on but with the old Terminal still
running, nothing changed. Measure first runs from an app without the setting,
or they show nothing about file size. It lowers the Mac's protection for
everything run from that app, so it is each user's choice.

**Incremental images kept too much room.** Code slots took half again and 48
bytes, rounded up to a power of two or half way to the next, and each section
a quarter more at its end: ruff's 18.8 MB of `__text` became 49.0 MB. That
cost more on the first run (0.19-0.40 s) than the relink saved over a full
link (0.08-0.22 s). Now code slots take the roomiest level that adds at most
1 MiB or an eighth of the code, else the tightest (a sixteenth). A section's
end keeps a quarter up to 1 MiB, or a sixteenth where that is more
(`incremental_section_room`), and DWARF frames past 4 MiB get no slack of
their own. Programs with little code keep
the old slots.

Debug builds, file size and first run (medians of 5, beside other work):

| program | before | after | `--no-incremental` |
|---|---:|---:|---:|
| ruff | 92.4 MB, 1154 ms | 66.6 MB, 768 ms | 54.9 MB, 831 ms |
| typst | 165.8 MB, 1814 ms | 121.7 MB, 1434 ms | 102.6 MB, 1350 ms |
| rust-analyzer | 254.8 MB, 2495 ms | 229.2 MB, 2348 ms | 201.8 MB, 2130 ms |

(The frames' share came after this table: typst is now 118.9 MB and
rust-analyzer 227.0 MB.) The fastest runs differ less: 0.22 s on ruff, 0.32 s
on typst and 0.09 s on rust-analyzer.

Patches still fit. Over 100 ruff commits and twice 60 typst commits
(`bench-incremental-series.py --baseline`), the old and new layouts both tried
a patch on 166 links, and each was patched by both or refused by both; no
refusal was for room. On ruff both patched 83 of 100. On typst the new layout
patched 24 of 56 each time and the old one 27 and 29. Every difference was at
a step where one of them rested after refusals, which depends on measured link
times: two copies of the old binary also differ (27 and 29). A small effect of
the layout on the resting is not excluded; five lost patches cost far less
than the first runs save. `macho_relink_fuzz` (3 seeds, 100 steps) passes.

**Executables leave Rust's mangled names out of their exports.** Apple's `ld`
and lld export every global symbol of an executable, and Bald did: 5.6 MB of
ruff's debug image and 33 MB of rust-analyzer's, almost all of it strong
definitions with Rust's mangled names (248,471 of rust-analyzer's 248,474).
Those hold the compiler's hashes, so no program or plugin looks one up. An
executable now exports them only with `-export_dynamic` or an export list;
dylibs and bundles are unchanged, and the symbol table keeps every name.
`is_rust_name` in `bald-macho-exports` decides, and a patch follows it.
One exception: a strong definition is exported where a dylib exports the name
weak, or dyld would leave the dylib calling its own copy. The incremental state
records whether any dylib exports a weak Rust name, so that only then does a
patch read the dylibs for it.

| debug program | size | first run, fastest of 24 | link, first quartile |
|---|---:|---:|---:|
| rust-analyzer | 201.8 -> 168.3 MB | 1382 -> 1173 ms | 224 -> 210 ms |
| typst | 102.6 -> 94.6 MB | 834 -> 786 ms | 137 -> 132 ms |
| ruff | 54.9 -> 49.3 MB | 569 -> 535 ms | 99 -> 92 ms |

Exporting nothing (`-no_exported_symbols` as the default) saves no more and
breaks programs, some silently: a C++ program's own `operator new` is no longer
called by libc++ (dyld coalesces weak definitions through the exports), and
`dlsym` and plugins no longer find the host's functions. All of those work with
the rule above. So do panic backtraces, `dladdr`, `lldb` breakpoints, and
executables linked to Rust dylibs (`-C prefer-dynamic`). `-x` would save more
(rust-analyzer 71 MB) but loses the program's names and lines in debug
backtraces.

**What is left in a debug image, and was not cut.**

- Symbol names (80.5 MB of rust-analyzer's 168 MB): each string is stored once,
  merging shared endings would save nothing, and 78.6 MB are the function names
  the debug map's `N_FUN` entries need. `-x` is smaller because it drops them.
- `__eh_frame` (13.5 MB; ruff 3.4 MB): each of the 259,413 entries belongs to a
  function whose compact entry says to use DWARF, as with Apple's `ld` and lld.
  rustc asks for unwinding that is exact at every instruction, epilogues too,
  which compact unwind cannot say. About 94% of the entries follow one frame
  pointer pattern that a compact entry could describe in the body. Converting
  them would save about 14 MB (an estimated 80 ms of first run), but a profiler
  or signal handler that stops in a prologue or epilogue could lose a frame.

**Both changes on rust-analyzer's commits.** Over 50 commits the build before
them and the build after both patched the same 37 links. Relinks took 10.64 s
instead of 12.01 s (0.886) and full links 14.86 s instead of 17.04 s (0.872).

**Refused patches are not worth more work (typst).** In the series a refused
link took about 100 ms longer than the full link beside it. With the inputs of
four real commits kept and in memory, it is far less: a full link takes 165 ms,
a resting one 150-190 ms and a refused attempt 180-220 ms. The rest is reading
files that the compile pushed out of memory: a `--no-incremental` link that runs
first after a compile also parses in 33-41 ms instead of 20 ms. Compare arms of
a series at the same place in the order. `--stats` counts a check that ends in
"link in full" under `parse`.

## Patches of real rust-analyzer commits (Apple M4, 2026-12-23)

**Real patches cost four times what the synthetic edit does.** Relinks of 16
successive rust-analyzer commits (debug, 1,024,000 symbols), each link's
inputs captured from Cargo and replayed in order with everything already in
memory, took 48-189 ms, against about 13 ms for the one-function edit measured
before. The time was Bald's own work, most of it on one thread, and much of it
the same for 2 changed objects as for 55: the symbol table was decoded, copied
and encoded whole for a patch that drops 154 symbols.

What changed:

- The new symbol table is made of runs of the old one, copied whole, with the
  changed objects' entries between them (`table.rs` in
  `bald-macho-incr-symtab-stale`). Only entries that could go are examined.
- Names go by their recorded index, looked up once, rather than by a string
  lookup at each use: undefined names of changed objects, stale names, GOT
  slots, moved bodies.
- The state's checksum and the validation of its tables run at once, as do
  the table's copy and the function starts. The table's bytes are compared
  with the old file's pages on all threads.
- Atom keys are XXH3-64, not byte-wise FNV-1a (state version 4).
- The next snapshot's placed records are replaced after the link.

Medians of 8 passes, both binaries alternating, 14 patched links:

| commit | objects, symbols placed | before | after |
|---|---|---:|---:|
| 14 | 2, 154 | 48.4 ms | 38.7 ms |
| 16 | 2, 291 | 50.1 ms | 40.8 ms |
| 13 | 5, 2,161 | 54.1 ms | 41.8 ms |
| 02 | 4, 3,761 | 68.1 ms | 54.4 ms |
| 05 | 55, 6,117 | 91.0 ms | 67.1 ms |
| 06 | 27, 24,854 | 124.8 ms | 86.1 ms |
| 12 | 110, 33,247 | 168.0 ms | 123.9 ms |
| 01 | 45, 56,953 | 188.9 ms | 116.3 ms |

The fastest runs of all 14 sum to 1069 ms before and 790 ms after. All 136
outputs match byte for byte, and full links are level.

**Share of a build.** `cargo build` took 2.4-2.8 s for the smallest of these
commits and up to 22.7 s for the others, so the 10-14 ms saved on a small patch
is about half a percent of its build. Nearly all the rest is Cargo and rustc.

**Tried and dropped.** Writing whole 16 KiB pages of the output with
`pwritev`, which saves reading them first, saves 1-3 ms on the larger patches
and costs 5 ms on the smallest (commits 13, 14 and 16); the sum is level.

**Left.** Reading and checking the state (6-7 ms), the retention proof
(7-13 ms), the unwind table (5-12 ms) and hashing the signature's pages.
After the link, about 0.5 s of background work writes the next state; 270 ms
of it sorts a million names that are nearly in order.

**Comparing replays.** Outputs can differ between two passes when one binary
rests after refused patches, which depends on measured times, and links in
full. Compare them only where both took the same route.

## Smaller unwind tables in incremental Mach-O images (Apple M4, 2026-12-23)

An incremental image's `__unwind_info` was four times a full link's: 9.2 MB
of rust-analyzer's 194.7 MB against 2.3 MB, plus a quarter more kept for
patches. Now it is 2.4 MB and the image 186.3 MB (-8.5 MB, 4.4%).

- **Ends.** The room after each function's code made each function's end an
  entry of its own (608,695 entries for 304,323 functions). A function that
  fills its atom now ends where the next atom starts, whose entry replaces
  that end: only padding lies between (304,379 entries). An atom with branch
  thunks after its code keeps its real end.
- **Reserve.** The section was sized for two entries for each compact record
  and two for each FDE, though a DWARF-mode record and its FDE are one
  function. `bald-macho-unwind-scan` counts them once, and an end only where
  the next atom does not start with a function. Images with 100 MB of
  `__TEXT`, which may get thunks, keep room for every end.
- **Patches** put an encoding-0 entry at the start of each range they free.
  Without it the function before would lend its frame to a thunk or a
  function without unwind information put there. A changed object's own
  functions hide the mistake: test with an unchanged object before the range.

Link times: 90 cold incremental links of rust-analyzer are level (paired ratio
0.996, a second copy of the old binary 0.998), and 14 patched links take 3%
less together (789 -> 762 ms, medians of 8 passes). At first full links got
slower: ends at the next function's start, listed before it, left the entries
out of order for a sort that is fast on sorted ones. Ends the next entry
replaces are now dropped as they are met.

Checked on 17 commits, each patched or linked in full: every function's first
and last instruction find the same encoding, personality and LSDA as in a
`--no-incremental` link of the same inputs, whose own bytes did not change.

**What is left of the difference** to a `--no-incremental` image (173.3 MB):
8.8 MB of code slots, which let patches grow functions in place, about 1 MB of
frame slack and the room at the sections' ends. The debug map holds no spare
entry: its 1,024,000 symbols are each a function's symbol, its start and end
stabs, or a file or static.

## Hostile and unusual cold links in Mach-O and PE (4-core cloud machine, 2026-12-23)

About 170 synthetic shapes, at sizes N and 4N under a 2.5 GB cap, against
LLD 18, and every common option on one link of 60,000 to 100,000 functions.
Before is a release build, after a `ci-test` build without LTO.

| Link | Before | After | LLD |
|---|---:|---:|---:|
| PE, 1.9 GB of null `.data` | 1,923 MB | 22 MB | 52 MB |
| PE `/debug`, 32 KB PDB claiming 1 GB | 1,047 MB | 22 MB | 54 MB |
| PE, 20,000 `/merge` options | over 15 s | 0.13 s | 0.64 s |
| PE (MinGW), 20,000 `--wrap` names | 5.6 s | 0.4 s | 0.2 s |
| PE (MinGW), 160,000 auto-imports in one section | 8.7 s | 2.3 s | 1.1 s |
| Mach-O, `-why_live` of 20 names, chain of 12,000 | over 2,500 MB | 21 MB | 313 MB |

- Zero-filled data that a default or `/merge` rule moved was zeroed again in
  the output's fresh pages, which made each of them real. Only what lies in
  trap-filled code needs it.
- A PDB's streams may repeat blocks, so 32 KiB could claim gigabytes. A file
  whose streams together exceed it is refused.
- `-why_live` writes its report as it goes. A glob over a long call chain is
  quadratic in output, here and in LLD.

Left alone, as no real link has the shape: thousands of `-rpath` or
`-allowable_client` options (20,000: 0.3-0.5 s), and GNU scripts for PE with
as many exact section patterns as sections (20,000: 16 s; GNU ld 8 s).

## Mold 3.1.0 against Bald, ELF and PE (i9-14900K, Linux 6.17, 2026-12-24)

Bald `950e5374bf`, Mold 3.1.0 (`8293c8b8f5`), LLD 23.1.1; interleaved links,
fresh outputs on ext4, warm inputs, `BALD_CACHE=0`, no incremental layout.
Development comparisons, not qualification runs.

**Build.** Mold's `dist.sh` now relinks Mold with itself for `--icf=all`. A
plain `cargo build --release --locked --bin mold` gets the same folding, since
rustc links with LLD on x86-64 Linux: `.text` is within 0.3% of the official
binary's, and so were the link times (16 links, 1.660 and 1.658 over Bald).

**ELF.** Over 16 README links (8 rounds) Mold/Bald is 1.66, against 1.70 for
the previous pin `331ac66366`; Bald is ahead on all 16. ClickHouse debug was
too noisy to use. Mold 3.1.0 takes 0.98 of the previous pin's time: Godot
release 0.87, Chrome arm64 release 0.90, Chrome x86-64 release 0.93, but
Godot debug 1.07 and libmergedlo debug 1.09.

- ICF gathers its edges while it hashes sections (`22eb4e13f`), one pass
  instead of three: 206 -> 142 ms on Chrome release.
- The symbol shards' HyperLogLog used 32 of its 2,048 registers, because the
  hash bits that pick the shard also picked the register (`289964976`).
  `bald-cardinality` mixes the hash first and tests that case.
- mimalloc 3.7.2 (`9b7bdb265`): 8-14% less peak memory, by Mold's figures.

**PE.** Mold now links PE images and PDBs, and on this host it is faster than
Bald on every link tried:

| Link | Bald | Mold 3.1.0 | LLD 23.1.1 |
| --- | ---: | ---: | ---: |
| Godot, full PDB (9 rounds) | 1,041 ms | 601 ms | 2,342 ms |
| Clang, Debug (9 rounds) | 2,372 ms | 1,240 ms | 5,532 ms |
| Chromium `chrome.dll` (3-4 links each) | 29-39 s | 5.2-7.6 s | |

Mold's Godot runs under Wine. Tmpfs outputs give the same ratios. Chromium's
LLD repro lacks 2,821 thin-archive members LLD never loaded; Mold opens every
member, so they were empty objects for both linkers. Nothing here says how
the two compare on Windows, where the published PE results were measured.

- Width: with 8 threads Godot is level (1,035 against 1,099 ms); with 16 it
  is 960 against 565. Debug Clang goes 2,417 -> 2,340 ms, Mold 1,412 -> 1,187.
- By phase on Debug Clang: `pe-pdb-msf` 472 ms at 2.4 CPUs, against 223 ms for
  all of Mold's PDB writing. `pe-comdat-info` and `pe-comdat-select` take 429
  ms; Mold selects COMDATs from their keys before it builds any section
  (`0cef72bd2`), 83 ms.
- Mold sizes every PDB stream first, then encodes types, symbols and modules
  straight into the mapped file. Each stream is one contiguous slice; the few
  pages that belong to free page maps are moved at the end (`dd39c3289`,
  `b0a2b5452`, `a228fc422`, `f22f5a710`).
- Chromium: `pe-pdb-msf` alone takes 13-14 s at about 3 CPUs, with 1.6 million
  faults and no disk reads. The link caused 35,425 direct compaction stalls,
  and 23% of all samples were in a kernel spin lock. Memory was fragmented
  (46 days up). Without that phase Bald still takes about 17 s.

## Closing the PE gap to Mold on Linux, first round (2026-12-24)

Times are against `f306a19d86`, whose outputs are byte-identical on Godot, Debug Clang (each also
with `/DEBUG:NONE` and with `/OPT:REF,ICF /MAP`) and Chromium.

| Link | Before | Now | Mold 3.1.0 |
| --- | ---: | ---: | ---: |
| Godot, i9-14900K | 1,052 ms | 836 ms | 613 ms |
| Debug Clang, i9 | 2,366 ms | 1,852 ms | 1,242 ms |
| Chromium, i9 | 29-39 s | 8.6 s | 5.2 s |
| Godot, EPYC 9454P (6.8, loaded host) | 3,107 ms | 1,458 ms | 1,194 ms |
| Debug Clang, EPYC (loaded host) | 2,377 ms | 2,027 ms | 1,941 ms |

- **PDB in its own mapping** (4da382ebf0, by another session at the same time;
  here with large-folio advice, 2-5%): `pe-pdb-msf` 472 -> 110 ms on Debug
  Clang and 14 -> 4 s on Chromium, whose second 6.8 GB copy made the kernel
  compact memory. The free-page maps are marked after the copies: before them
  one thread faulted a 2 MiB folio per 16 MiB of file, 70 ms.
- **Workers.** Linux links past 64 MiB of inputs took the ELF-tuned sizing from
  an estimate that samples a long input list: Godot's 700 MB counted as 32,
  which gave it about four workers of the EPYC's 96 CPUs. They now price every
  input and run on 16 workers; 24 and 48 were slower on both hosts.
- **The type merge** has a pool of its own where CPUs are idle. In the shared
  one it held 11 of 12 workers for 600 ms while COMDAT planning ran on four.
- **Huge pages within a budget.** Only ELF links priced their huge-page advice
  against free memory. A PE link asked for them without limit, and on a host
  with fragmented memory each fault compacted it: 32,000 direct compactions
  and a quarter of Chromium's CPU in one kernel spin lock. With the budget and
  the watch on free blocks it takes 9 s instead of 20, with no compaction.
  Godot loses 2% while few huge pages are free, and nothing otherwise.
- **Rare kinds noted once** (`bald-coff-index`). Debug Clang selects 12.7
  million sections and 30 million symbol records. A dozen passes read them all
  to find import headers, `.edata`, weak externals or COMMONs, 10-30 ms each.
- **Serial stretches**, about 200 ms of Debug Clang: code padding filled on one
  thread (which first touched the image), the GC's setup, zero storage moved
  after each reservation, and GNU ld's section accounting in lld-link links.
  Then 3-5% more: the PDB's record stream zeroed on one thread (66 ms), the
  first alias copying a full name table (27 ms), and vectors of millions of
  names or ranges grown by doubling. `serial` profiles found them: bin samples
  by 2 ms and list what runs where at most two threads have any.

What is left is planning: linked with `/DEBUG:NONE /OPT:NOREF,NOICF`, Debug
Clang takes 960 ms against Mold's 490, and the type merge beside it adds some
300 ms of contention. 2.9 of Debug Clang's 12.7 million sections
survive COMDAT selection. Mold keeps only those from there on and reads
headers, symbols and relocations from the mapped file; Bald decodes about 130
bytes a section and 24 a symbol, and most passes walk every section. More
workers do not help: the passes are bound by memory traffic.

### Second round (2026-12-24)

Quick medians on the i9, outputs byte-identical to `f306a19d86`'s:

| Link | Before the round | Now | Mold 3.1.0 |
| --- | ---: | ---: | ---: |
| Godot | 765 ms | 681 ms | about 600 ms |
| Debug Clang | 1,660 ms | 1,537 ms | about 1,240 ms |
| Debug Clang, `/DEBUG:NONE` | about 1,200 ms | 948 ms | about 605 ms |

- **IDs, not names.** `NameMap` holds the names of the link's table in one list
  found by ID; the first definition is an atomic minimum of positions. Symbol
  resolution fell from 113 to 41 ms on Debug Clang and COMDAT selection, where
  almost every copy is ANY, from 143 to 17 ms without debug information.
- **Section headers in place.** They are read from the mapped object, and
  copied only if one changes: 500 MB less for 12.7 million.
- **ICF.** Half of `pe-icf-base` was address significance: a check of every
  symbol that the parser had made, and a search of every header for
  `.llvm_addrsig`. Exact comparison ran inside hash shards, where one large
  class held up the rest. The table of folds took 54 ms to hash and is now a
  sorted list. Comparison stays exact; Mold trusts a 128-bit digest.
- **ICF refinement over edges.** What a target is besides its candidate's class
  is compared once; the rounds then read four bytes a candidate instead of 24 a
  target. `pe-icf-refine` 127 -> 97 ms on Debug Clang without debug information.
- **Total CPU time was never the gap**: 26.6 s against Mold's 28.0 on Debug
  Clang, on 13 CPUs against 21. The gap is serial stretches and passes bound by
  memory traffic, which take as long on 8 threads as on 24.
- No gain: indexing symbols as they are decoded. The pass only moved.

### Third round (2026-12-24)

In one run of nine interleaved rounds: Godot 656 ms against Mold's 610, Debug
Clang 1,337 against 1,269.

- **Every full pass over a large link's records costs memory traffic, not CPU.**
  Moving work to idle cores did not help until there was less of it: reading
  slowed by as much as planning gained.
- **Symbol addresses are worked out when asked** (`bald-pe-local-rvas`), as in
  Mold. The table had 8 bytes for each of 30 million records and took a pass
  over all of them. `pe-symbol-resolve` 36 -> 19 ms.
- **Type records** took 24 bytes each and borrow nothing in 12 now
  (`bald-pdb-type-facts`): 5% of Debug Clang. So idle cores can parse and hash
  an object's types while the others are still read.
- **The GUID is a hash of the PDB**, as lld-link's and Mold's are, taken as its
  parts are copied, and written into the image last. Reading every input whole
  for it took 80 ms of Debug Clang and 3% of Godot. Links that record state for
  patches, or whose image holds a checksum or hash of itself, still hash inputs.
- The parser notes the `.debug$` sections, which five passes looked for among
  12.7 million headers: 2.5% of Debug Clang.
- No gain: the image in its output file's mapping beside a PDB (3% slower).

### Fourth round (2026-12-25)

One run of nine interleaved rounds, medians: Debug Clang 1,189 ms against Mold's
1,222 (1,271 before the round), Godot 587 against 586 (629). Chromium, three
runs each: 6.4 s against 5.4 (8.6 to 9.0 when last timed, two rounds ago). Debug
Clang without debug information: 855 against 611 (899).

- **Compare phases with Mold's (`/time`), not only totals.** Bald used a quarter
  less CPU time than Mold on Debug Clang and lost anyway. GC, ICF and section
  and symbol planning are what is slower: together 530 ms against 230 there
  without debug information. Loading and COMDAT selection are level.
- **Module streams go to the file as they are built** (`bald-pdb-msf-file`'s
  `place`), from the caches they are in. Kept in memory, they were written to
  fresh pages, read again for the global symbols and again for the copy: 5 GB of
  Chromium's. Rows get their blocks in order, so builders take modules in order
  (`bald-par-in-order`). The layout and the digests are the same with no mapping
  to copy to, so the PDB does not depend on the machine.
- A module's stream is built when its symbols are collected, not in a pass
  after. References to `/names`, which is known only later, are filled in then.
- **Each source file's path is kept once** (`bald-pdb-source-names`): modules
  had a string for each header they name, twice.
- **Contributions are sorted by their few distinct keys** in one pass
  (`bald_parallel_write::groups`). One section with a name of more than eight
  bytes had sent all 2.9 million to a comparison sort: 71 -> 12 ms. Merged
  sections move as blocks: 33 -> 9 ms.
- The symbol index is noted as symbols are decoded, not in a pass over 720 MB.
- A size hint after part of the output was lent out could cut the file and lose
  what was written past the hint. `EarlyMap` now only ever lengthens it.
- **`/guard:cf`, which only Chromium uses here,** kept a string for each
  relocation and merged millions of them. By the IDs of names, each asked for
  once per object: 290 -> 170 ms over its two phases. `counts::direct` still
  works by strings (about 100 ms).
- What is left on Chromium, against Mold: loading and archive selection (1.7 s
  against 0.75; the address-space lock for 43,000 `mmap` calls takes most of
  `pe-load`, but reading files of up to 512 KiB instead was no faster), GC and
  ICF (1.1 s against 0.4), and symbol planning. Its type merge ends 1.1 s
  before the image is done, so planning is what the link waits for.
- No gain: 20 to 32 workers for the PDB; copying it beside the symbol indexes
  from extra threads, whose start alone took 5 to 11 ms while pages were being
  faulted in; more early faulting while the copy was still a pass of its own.

### Fifth round (2026-12-25)

Medians of interleaved rounds. Mold's own times varied by up to 14% with the
state of the machine, so compare only within a row.

| Workload | Before | After | Mold 3.1.0 |
| --- | --- | --- | --- |
| Chromium | 5,865 ms | 4,665 ms | 5,880 ms |
| Debug Clang | 1,178 ms | 1,032 ms | 1,288 ms |
| Godot | 560 ms | 530 ms | 598 ms |
| Chromium, `/debug:none` | 3,767 ms | 2,470 ms | 1,400 ms |
| Debug Clang, `/debug:none` | 851 ms | 789 ms | 600 ms |
| Godot, `/debug:none` | | 290 ms | 262 ms |

- **Look at the link's own pool alone.** The type merge's pool kept every CPU
  busy, so a profile of the whole process hid the stretches where one thread of
  the link's pool worked and the others waited. Sampled at 3 kHz and cut where
  only one of that pool's threads was on a CPU, they added up to over a second
  of Chromium: rayon's `collect` of parts whose lengths are not known, flattening,
  frees, string-keyed maps of weak aliases, directives and output sections.
- **With debug information the memory bus is full.** Planning and the type
  merge together move 80 to 93 GB/s, all this machine has. Wider pools and more
  or earlier helpers gave nothing; only moving fewer bytes did.
- **One thread writing with `pwrite` beats a mapping.** One file on ext4 takes
  about 5.7 GiB/s however it is written, and faulting a mapping's pages in costs
  as much as writing them, before the copy into them. The PDB's streams are
  handed to one writer thread as they are made (`bald-output-early-map`'s
  `FileStream`), the types first, before the rest of the PDB is known. The file
  is the same as when nothing takes streams early.
- **Type records and shared symbol records are the same if their 128-bit hashes
  and lengths are** (`bald-hash-groups`), as merged strings already were. Bald
  compared the bytes before, which read each copy of a record from memory again.
  Mold trusts 128 bits here too, and lld-link's `/DEBUG:GHASH` 64. ICF still
  compares sections.
- The record hashes are grouped by shard with no locks: each source's records
  are split by hash, and one worker takes a shard of all sources.
- Directives keep a byte for which option each is, so passes that want one
  option no longer compare names. Rayon's `collect` copies long parts in
  parallel (`third-party/rayon/BALD-PATCH.md`).
- Inputs are not hashed for a CodeView record that nothing signs, and a
  dependency list is only built where one is asked for.
- No gain: the PDB on 20 to 32 workers; populating the output earlier, or with
  1, 2 or 4 helpers; more copying threads; `pwrite` and populated pages mixed;
  `fallocate`; a wider pool without debug information; huge pages everywhere;
  other limits for reading instead of mapping inputs.
- Left, without debug information: loading and selection (1.0 s of Chromium
  against Mold's 0.72) and planning (1.1 s against 0.67). Planning moves 120 GB
  against 73: each pass goes over all external symbols again, where Mold
  resolves each name once.

### Sixth round (2026-12-25)

Medians of interleaved rounds, before and after this round:

| Workload | Before | After | Mold 3.1.0 |
| --- | --- | --- | --- |
| Debug Clang | 1,125 ms | 990 ms | 1,220 ms |
| Chromium | 4,680 ms | 4,300 ms | 5,100 to 5,500 ms |
| Godot | 510 ms | 480 ms | 565 ms |
| Chromium, `/debug:none` | 2,470 ms | 1,960 ms | 1,370 ms |
| Debug Clang, `/debug:none` | 800 ms | 720 ms | 590 ms |
| Godot, `/debug:none` | 285 ms | 260 ms | 253 ms |

- **Planning is bound by memory, not by threads.** Its phases take as long on
  32 workers as on 16 while keeping all of them busy: they miss the last cache
  at 30 to 45 GB/s, which with write-backs is what this machine has. So a
  phase takes about 25 ms for each GB, and `longest_lat_cache.miss` samples by
  source line show what to change.
- **One pass gathers what the external symbols define and refer to**
  (`bald-pe-externals`): the definitions the image keeps, and by name ID the
  first of them and the first reference. Nine passes read all 8.2 million of
  Chromium's for that, a cache line each. Of those only 1.7 million define
  something in the image.
- An object's externals are together in memory, with their sections and
  values; COMDAT section definitions are noted as the symbols are read; and
  the four in five sections that lost to other copies have no placement.
- **GC reads the relocations of reached sections only**, and resolves each
  name for the first reference to it. It built the graph of all sections
  before. On Chromium that took 145 ms, and takes 65 now.
- **What a walk of archive members changes is mostly known beforehand.** Only a
  name's first definition and first reference matter, so the others are left
  out in parallel; and members parsed ahead get their name IDs and queue
  entries by every worker. The walk's serial time is a third.
- **A PDB's modules are built beside the image**, whose addresses they need but
  not its contents: they take the one thread that writes them longest.
- **The bound on huge pages has to come before the advice.** After a change that
  priced the inputs later, the whole heap was advised without a bound: 7% of
  Debug Clang.
- Input lengths come from `fstat` before the first read. Reading 4 KiB of
  every file to find out that it is larger took a third of `pe-load`.
- No gain: 20 to 32 workers for the link's pool, with or without debug
  information; two to eight threads that write the PDB through a mapping
  (11 GB/s alone against `pwrite`'s 5.8, but the rest of the link got slower by
  as much); a larger share of huge pages for the heap.

### Seventh round (2026-12-25)

Medians of interleaved rounds, before and after this round. Mold's vary more
from one session to another than Bald's.

| Workload | Before | After | Mold 3.1.0 |
| --- | --- | --- | --- |
| Debug Clang | 985 ms | 896 to 919 ms | 1,220 to 1,390 ms |
| Chromium | 4,290 ms | 4,020 ms | 5,100 to 5,760 ms |
| Godot | 457 ms | 427 to 442 ms | 564 to 620 ms |
| Chromium, `/debug:none` | 1,960 ms | 1,890 ms | 1,350 ms |
| Debug Clang, `/debug:none` | 720 ms | 660 ms | 605 ms |
| Godot, `/debug:none` | 260 ms | 244 ms | 260 ms |

- **The whole link misses the last cache at 63 to 74 GB/s**, about all this
  machine's memory gives, so a GB less is 15 ms less. Debug Clang's link
  moves 59 GB.
- **A PE symbol name is known by 128 bits of XXH3**, of which its table keeps
  102, and its bytes are not compared: that was a wait for the entry and one
  for the bytes, for each lookup. The ELF symbol table does the same. A slot
  has the hash and the ID, and is fetched twelve names ahead. 36 ms of Debug
  Clang's 930.
- **What the PDB's writing thread has left at the end is copied by all
  workers**, through a mapping with huge pages: with nothing else to do, eight
  threads write 11 GiB/s, one `pwrite` 5. The file's blocks have to be
  allocated first (25 ms a GiB), or it is 6. During the link, more writers
  only take memory bandwidth from the rest.
- Tables of all names grow by every worker, and libraries next to each other
  on the command line are read by every worker: 12 ms of Debug Clang had one
  thread fault pages in.
- Tables and records that a type merge reads out of order are fetched ahead
  (1 to 2%). Module streams are hashed by the worker that made them, and
  symbols converted where their stream gets them.

After this round, Chromium with `/debug:none`: 1,890 to 1,770 ms. Mold's
`/perf` says where the rest is: up to the selected sections both take as long
(730 ms, Bald 740), then Mold takes 70 ms for GC, 250 for ICF, 140 for all
planning after it and 110 to write; Bald 125, 370, 300 and 150.

- **A large link without a PDB finishes on every core of a hybrid CPU**: with
  one, types merge on the efficiency cores meanwhile. Loading and selecting
  stay on 16 workers, as they take 40% longer on more. `/threads:` with every
  CPU's number means the automatic width, so it does not show this; one less
  does.
- What `/opt:ref` reads of relocations it keeps, as a bit for each symbol that
  live sections refer to: import planning and the search for undefined
  symbols, whose answers follow from it for nearly every object, do not read
  the relocations again.
- 195 ms of that link had fewer than four workers busy, in 18 places. Gone:
  the layout of `.text`, whose offsets follow from the first of a run with its
  largest alignment; a table's copy, growth and drop; weak names and paths
  hashed one by one. Left: the walk's hash sets (35 ms), and weak aliases taken
  in order three times (12 ms each).

### Eighth round (2026-12-25)

Medians, with a pause of 1.5 s before each link of either linker: a link
right after one of Mold's starts at lower clocks (442 ms of Godot's, not 424).

| Workload | Before | After | Mold 3.1.0 | Ratio |
| --- | --- | --- | --- | --- |
| Debug Clang | 926 ms | 887 ms | 1,208 ms | 1.36 |
| Godot | 443 ms | 437 ms | 575 ms | 1.32 |
| Chromium | 3,950 ms | 3,946 ms | 5,167 ms | 1.31 |

Hours later the same builds of Bald were 4% slower and Mold's times had not
moved: 457 ms against 571 (1.25) for Godot, 936 against 1,215 (1.30) for Debug
Clang, 3,933 against 5,094 (1.30) for Chromium. What differs is not known:
Godot's link took 147,000 page faults then, not 55,000, as free memory was
fragmented, but lifting the bound on huge pages (40,000 faults, not 193,000)
changed nothing.

- Without `/opt:ref`, import planning looks at each object's undefined symbols,
  which are listed, not at all symbols: 7 ms of Debug Clang, not 25.
- The PDB's blocks are allocated by the thread that writes it once its modules
  have their places, its free-page maps are faulted in by every worker, and the
  linker's contributions are put together by every worker: 5 to 15 ms.
- No gain, each measured on these three:
  - more than 16 workers after selection where there is a PDB: 20 took 1% and
    28 took 7% longer on Debug Clang, as image copy and type merge slow down;
  - copying streams to the PDB's mapping as they are made, its pages faulted
    in ahead by 2 to 8 threads: the end of the link got 30 ms shorter, and the
    image phase as much longer;
  - allocating a guess of the PDB's size before anything is written;
  - a copy of the leader's symbol in each COMDAT definition: 20 ms longer, as
    parsing writes more;
  - tables in place of matching each symbol record's kind;
  - a budget for huge pages of a quarter to all of the input's size;
  - not reading, for ICF, the contents of sections that are alone with their
    flags, sizes and relocation count: few are.

### Ninth round: identical-code folding (2026-12-25)

Mold's `/perf` showed one part of Godot's link where it was ahead: folding, 41
ms to 71. Medians of interleaved rounds, before and after:

| | Godot | Chromium, `/debug:none` |
| --- | --- | --- |
| Whose addresses matter | 14 to 8 ms | 58 to 29 ms |
| Relocations, targets, edges | 20 to 14 ms | 122 to 66 ms |
| Refinement | 13 to 9 ms | 77 to 55 ms |
| The link | 441 to 414 ms | 1,780 to 1,640 ms |

- **One pass reads a candidate's relocations**, once its contents are known to
  have equals: a 128-bit digest takes each one's place, type and target, and a
  list the candidates among the targets, which alone change between rounds.
  Before, three passes read the relocations and three the 24 bytes kept of each
  target. Contents are still compared; the digests are trusted.
- **Rounds find the classes to compare again by going through the edges**, ten
  times at most, before they build the reverse graph: Chromium settles in nine
  rounds, whose graph took 42 of 76 ms. ELF and Mach-O links share this.
- Address significance needs the names of a section only if it has several or if
  the section's own mark matters: not those of COMDAT copies that lost, nor
  with `/opt:icf` those of code.
- A module's debug relocations are read once, to apply them and to find those
  of what the image leaves out.
- `vec![0; n]` of a table for all sections or names has one thread fault its
  pages in: 8 ms for 24 MB. `par.into_iter(0..n)` fills it by every worker.
- Freeing tens of thousands of small tables by every worker is slower than by
  one (9 ms, not 6), as they share the allocator's lists. A one-shot link now
  leaves its plan to the process's end.
- No gain: a module's symbol subsections in one buffer instead of an allocation
  each. Those come from memory still in the cache; the buffer grows into new.

### Tenth round: without debug info (2026-12-25)

Without a PDB, Mold was still ahead on Debug Clang (0.94x) and Chromium (0.83x).
Link time followed memory traffic: 89 GB to Mold's 73 on Chromium. Medians of
interleaved rounds with 1.5 s pauses, `/debug:none`, in ms:

| | Before | After | Mold 3.1.0 |
| --- | --- | --- | --- |
| Godot | 242 | 230 | 281 |
| Debug Clang | 628 | 557 | 602 |
| Chromium | 1,630 | 1,424 | 1,442 |

- **An object's symbols are read from its file each time.** Decoding 40 million
  of them took a gigabyte of zeroed pages that later passes then read back. Only
  what changes a symbol (LTO, import aliases) decodes an object's.
- **Names are what costs, not lookups**: finding the end of a C++ name reads
  several cache lines from anywhere in the inputs. That was 4 of 43 GB of misses
  by name, in passes that had the name's ID at hand. `get_at` and `contains_at`
  now take a closure, and a COMDAT's key is the index of its symbol or section:
  12 bytes for a section's role, not 24.
- **Only sections in the image have a placement**; collected ones take a bit.
  Passes over kept sections then read one table from start to end.
- Walks of relocations that were not needed: an import's first use is looked for
  only in the first object that needs it (22 to 9 ms); the names whose address
  is taken are gathered once, not twice; undefined symbols are checked among an
  object's externals, and local ones only where the collection met a doubtful one.
- **Folding trusts a 128-bit digest of a section's contents too**, as it does of
  its relocations. Comparing the contents read them all again.
- **Idle workers classify COMDATs while one thread selects members** (37 ms of
  Chromium's link). They start once the members were read ahead: any earlier, and
  they slow down the reading that the walk waits for.
- Stretches with one busy CPU, 1 to 8 ms each, added up to 150 ms of 1,600. Moving
  a list of 44,000 objects because one was pushed took 5 ms; collecting a list of
  `Result`s of large structures 6 ms; counting a table to compare its length 4 ms;
  a map keyed by names that a caller asked for one key 4 ms.
- Without a PDB, links of over 2 GB of objects also load on three quarters of the
  CPUs, and map small files instead of reading them.
- No gain: taking a member's deferred notes without looking it up in a map.

### Eleventh round: loading, names and the output (2026-12-26)

Medians of interleaved rounds with 1.5 s pauses, in ms, on the build that landed:

| | `/debug:none` | Mold 3.1.0 | | With a PDB | Mold 3.1.0 | |
| --- | --- | --- | --- | --- | --- | --- |
| Godot | 202 | 262 | 1.30x | 397 | 566 | 1.43x |
| Debug Clang | 501 | 594 | 1.19x | 835 | 1,322 | 1.58x |
| Chromium | 1,315 | 1,378 | 1.05x | 3,584 | 5,881 | 1.64x |

Mold's times fell by up to 5% when the disk went from full to 70% full; Bald's did
not. Chromium without a PDB now has as much memory traffic as Mold (75 GB).

- **Faults of a fresh file queue for one lock.** Each page without a block takes
  `i_data_sem` to reserve one: 27 workers spent 1.8 CPU-seconds in `osq_lock`. With
  `fallocate` before, and `MADV_HUGEPAGE`, 459 MB take 37 ms, not 72. Mold does both.
- **A memo behind one mutex** resolved each object's default libraries: 37 ms of
  Chromium's link. Each worker now has its own before the shared one.
- **Inputs are parsed as they are mapped**, with the symbol plan and the hashes of
  names: mapping waits for `mmap_lock`, which left 20 of 28 CPUs idle.
- The interner takes lists of names as they are, not joined: 24 MB less for each
  million names, and 20 ms.
- Copying 44,000 objects into a `Vec` with no room to spare moved them all again
  when one was pushed.

No gain:

- Parsing members of thin archives, 84% of which Chromium takes, on idle CPUs before
  selection asks for them. While the inputs load, both wait for `mmap_lock`; after
  that, numbering names slows down by what selection gains.
- Another width for loading (16 to 32) or for the rest (24 to 32): within 1%, but
  for 16 and 32, which are 3% slower.
- Checking thin archives for `/GL` members as they load.
- Folding's association lists taken from the collection, not found again: 2 ms.

What is left of Chromium without a PDB is spread thin: no source line causes more
than 2% of the traffic but reading symbols and sections, and no width of the pool
helps. Known ceilings: filling the padding of code with the copy, not before, 16 to
20 ms (measured by leaving it out); allocating the output beside the planning, 10.
The time that CPUs idle is a third in archive selection, which went member by member
until the next round.

### Twelfth round: selecting archive members together (2026-12-26)

Medians as above:

| | `/debug:none` | Mold 3.1.0 | | With a PDB | Mold 3.1.0 | |
| --- | --- | --- | --- | --- | --- | --- |
| Godot | 209 | 262 | 1.25x | 407 | 556 | 1.37x |
| Debug Clang | 489 | 597 | 1.22x | 847 | 1,207 | 1.43x |
| Chromium | 1,250 | 1,365 | 1.09x | 3,614 | 5,642 | 1.56x |

lld-link takes its queue of members one by one, and Bald must load the same ones. But
all that wait next to each other in the queue go before what they queue themselves:
in Chromium 35,597 tasks at once, then 20,795, and so on for ten steps. Their members
load together, and then each worker replays what they do, in queue order, to its own
range of the names (`bald-pe-extract-level`): what happens to one name never depends
on another. The fetches are sorted back into order. The members, their order and the
output are those of the serial walk, which `tests/runs.rs` of the queue compares it
with; it remains for short runs, one thread and ARM64EC.

- The first version gained nothing: most of the serial time was not in the walk's
  logic but around it. What the 30 ms (of 241 in `pe-archive-extract`) came from:
  short imports, not read ahead, cut each run short; dependency notes copied each
  path of a thin member, 13 ms; four tables were filled one after another, not side
  by side; the table of names grew by copying itself.
- **Jobs queued behind the walk go first.** Classifying COMDATs was a job for each 32
  objects, and thieves take the oldest: the walk's own parallel work waited for all
  of them. Now a worker goes from object to object and yields between them.
- The link gains only 20 to 30 ms, as classification used the CPUs that idled.

Definitions and contributions are now written where they stay: a list for each
object, joined after, wrote and read 40 bytes for each of 2 million names twice (10 ms).

## Slowdowns of the audits of 23 to 25 December (4-core cloud VM, 2026-12-25)

[BENCHMARKS.md](BENCHMARKS.md#before-and-after-the-audits-of-23-to-25-december-2026)
has the whole comparison. Each slowdown was traced to its commit, one excepted. The fixes and
their tests all stay.

| Commit | What it cost | Now |
|---|---|---|
| 325f6a5d6 | the archive engine compiled twice as often: 6 MB more program | compiled once for refinement, once for loading (`0b5d0e2f63`) |
| aa10fbbc1a | 4 MB more program: each `collect` of unknown length had its own parallel copy | one copy, by bytes (`c54505df23`) |
| aa10fbbc1a | a thread for each CPU at the end of a PE link over an existing output, whatever `--threads` said | up to 4,096 inputs are grouped where the check runs (`963646279a`) |
| 87c3765615 | up to 11% of a null link, looking for `*` and `?` a character at a time | a vector search (`cf66839a1f`) |
| d6fefe95be | edits ran in full where a library was named that nothing asks for, and of every C++ program with `<iostream>` since GCC 13 | patched again (`2f94046856`, `6af8a6a822`): Mold's edit -96% |
| 224cc07486 | Wasm patches of ripgrep +7 to 10% | +2 to 5% (`816ca79a24`) |
| 224cc07486 | Wasm edits that link in full opened each input again: six system calls for each | the state is asked first (`dd726b5468`) |
| 97fdac210d, 9e4afdba85 | patches of ripgrep's constants +38 to 42% | +14 to 16% (`41460ba8bd`) |
| MinGW's debug patches (several commits, not bisected) | a constant's patch +22%, as patches write the symbol table and base relocations again | +16% (`d457eaf4ab`); edits that ran in full are patches now |
| 3a38ef0922, 68f8792a4 | section names of COMDATs and long names in PE and MinGW links | compared by role first, and looked up once |
| 777710485, aa05093a7 | null and patch links of PE priced every input for huge pages | only after the relink check (`00d8deeb95`, `0e8f136c12`) |

What is worth keeping in mind:

- **Look at system calls and thread counts as well as instructions.** The pool of
  a thread for each CPU barely showed in the instructions of a small link, but
  doubled its memory. Anything parallel outside a pool starts Rayon's global one.
- **Generic code in the vendored Rayon is compiled for each call**: thousands of
  times in Bald. Keep what is added there free of the element's type.
- A list that is made of a few sorted runs wants a stable sort, which merges
  them. `sort_unstable` finds no runs unless the whole list is one.
- The generated programs of `bench-compare.py` have no `<iostream>`. Only the
  capture of Mold showed that such programs were no longer patched.
- A main that moves this fast gained two new slowdowns while it was measured.
- `scripts/bench-compare.py versions` builds two commits and compares the time and
  peak memory of full PE and MinGW links, on any Linux or macOS machine. Here
  (4 busy cores, `c54505df23` to `758d85cb9f`) one object with 300,000 external symbols
  took 351 ms instead of 217, and 245 MB instead of 273, in a link without an
  archive (now `pe-symbols-alone`; the reason is below).

**Costs that remain, as the fixes need them**:

- Null links +1 to 2% on small programs, 4 to 6% on Mold and ripgrep, at most 0.2
  million instructions: reading more options, and checking what a link recorded.
- ELF patches of 300 objects +1 to 8%, about 1.3 million: looking for a second
  definition of a name (`b8ec635f72`) and following pointers to a moved
  function (`f8b2e61fe`). Without them a patch accepts what a full link
  refuses, or leaves a stale address.
- Patches of constants in ripgrep +14 to 16%: finding out which archive member a
  full link would choose.
- Cold links of Mold with `-g` +2.6%: relocations, string merging and COMDAT tables
  written so that the proofs in Lean accept them.
- Mach-O edits that add a function +15% with `-g` (`253ca5eda0`): LLDB can step
  through the edited code.
- First incremental MinGW links of 20 objects +7 to 8%: they go through LLD's driver
  (`2542b146c3`).
- Small PE links with `/debug` and Zstandard +3%, by `aa10fbbc1a`, which makes
  links of large programs 5 to 34% shorter.

**PE links without an archive number their names twice.** Since `f1902eed81`
`Loaded::parse` makes a `SymbolPlan` and the `Hashed` names of each object while the
inputs load. Only the search of archives reads them, into the link's name table.
Without an archive there is no such table: `Externals::new` numbers the names in one
of its own (`3dd0ee6ed5`, `f5c188157c`), and `resolve_with_synthetics` finds them in
a third. In the link of 300,000 symbols, 1,696 million instructions, the unused plans
are most of the 174 million of `Loaded::parse`, and `Externals::new` takes 234.
A small archive that nothing asks for avoids that, with the same image, PDB and map
for the 300,000 symbols (4 cores, load 10; instructions with one thread):

| lld-link `/debug` | Without an archive | With one |
|---|---|---|
| 300,000 symbols in one object | 1,696 M, 882 ms, 232 MB | 1,427 M, 542 ms, 206 MB |
| 300 objects | 514 M, 184 ms, 79.5 MB | 484 M, 187 ms, 80.5 MB |

Neither of two proposals is made; real links nearly always have an archive:

- A: always make the link's name table, from the hashes made at load. It should gain
  about what the table shows, for 1 MB more in ordinary links. It changes where the
  driver decides that there is a table, and the names' IDs, so the order of the output,
  ICF and patches need a whole comparison.
- B: make plans and hashes only if the command has an archive or may load default
  libraries. That saves about 27 million instructions for 300 objects with
  `/debug:none` and, as an estimate, 130 million for the 300,000 symbols, but the
  second numbering stays. Default libraries are known only once `.drectve` is read,
  so some links would make their plans late and not beside loading.

With an archive the 300,000 symbols still took 416 ms, and 339 with `c54505df23`
(4 threads, noisy), mostly for loading and for collecting the PDB's symbols.

## ELF links of thousands of archives (EPYC 9454P, December 26, 2026)

Bazel links TensorFlow's library from 3,224 archives, two startup objects and
960 `-lpthread`, `-lm` and such. That shape made work that other links of the
corpus have none of, and all of it came before or beside reading the inputs:

- The incremental probe looks for an object with debug information. It opened
  every archive in turn to find that it was none, twice: 28 ms on one thread. It
  now passes over `.a`, `.rlib` and `lib*.lo` by name.
- The choice of the backend read the header of every input, since the only
  objects come last: 6 ms. Where the backend reports unreadable inputs anyway,
  the first few later `.o` inputs are now read first.
- In LLD's mode a linker script asks whether it lies in the sysroot. Each of
  the 960 resolved the links of all its parent directories, 38,000 system calls
  in all. They now compare device and inode, as LLD does.
- The version script has patterns of several literals (`*mlir*quant*`), which
  were each tried on every name. A name is now searched for all literals at
  once, and those patterns are tried only if the first literal of one occurs.

Together the release link takes 0.90 [0.87, 0.93] of the time before at the
default thread count (535 ms, 24 paired rounds) and 0.90 [0.88, 0.90] at 4
threads (1,217 ms, 12 rounds). The other release links of the corpus did not
change beyond their noise, and all 21 outputs are the same bytes.

### Version scripts on shared libraries with section GC (same host)

Parsing matched the version script against every input definition, including
duplicate COMDATs. GC then classified the resolved globals to find the exported
roots. It already saves these decisions by global index for layout. Skip the
per-object classifications on this route and go straight to the global table.
Names that GC did not classify and rewritten spellings still use the script.
Keep the parse-time work on other routes, where it saves reading cold names
during layout. A wildcard list without prefixes also skips the prefix tree.

Development comparison with `eb3bf5b36a`, plain releases, fresh tmpfs outputs,
fork mode, warm inputs, cache off, six balanced pairs per cell in
`bench-article.py`. The disk was below the free-space threshold for ext4
timings. Ratios are paired geometric means of new time over old with 95%
intervals. Each output matched byte for byte.

| Release link | 4 workers | Automatic |
| --- | ---: | ---: |
| TensorFlow | 0.926 [0.901, 0.952] | 0.979 [0.933, 1.027] |
| Firefox | 0.968 [0.931, 1.006] | 0.943 [0.900, 0.988] |
| Chrome x86-64 (executable) | 0.994 [0.991, 0.997] | 0.977 [0.943, 1.012] |

### Keep fresh output faults on one L3 cache (same host)

Workers adding and dirtying pages in the same file contend on its page-cache
lock. On the 48-core EPYC with eight L3 caches, keeping four preparation
threads behind the same L3 already helped. Six, one per core, did better.
Extra SMT siblings added CPU time with little change to throughput. This
only changes the placement of the dedicated preparation thread and the
workers it starts. Follow the scheduler's choice of L3 and intersect it
with the inherited CPU mask.

On Linux x86-64, try this for fresh reservations with at least three
helpers, at least 24 allowed CPUs, less than half in this cache and enough
distinct cores there. Keep the four-worker ceiling if placement fails.
Requests, helper budgets and jobserver leases still apply. Sparse, tmpfs,
reused and embedded links retain their previous policy.

Development comparison with `33813c4e46`, release builds, automatic workers,
warm inputs, fresh outputs, cache off. The host filesystem was nearly full,
so the output filesystem was a private 32 GiB ext4 on a preallocated file
with direct loop I/O. Six balanced pairs per release link (`bench-article.py`)
and scorecard link (`bench-scorecard-dev.py`), four per large C++ debug
link. Medians in milliseconds and paired new/old ratios with 95% intervals.

| Link | Before | After | Ratio |
| --- | ---: | ---: | ---: |
| clang-release | 115.3 | 95.0 | 0.823 [0.769, 0.881] |
| pytorch-release | 155.2 | 122.6 | 0.784 [0.747, 0.824] |
| clickhouse-release | 562.4 | 419.7 | 0.754 [0.722, 0.787] |
| blender-release | 159.2 | 149.0 | 0.961 [0.918, 1.006] |
| firefox-release | 182.4 | 181.8 | 0.978 [0.894, 1.070] |
| godot-release | 90.2 | 83.7 | 0.925 [0.877, 0.976] |
| libmergedlo.so-release | 148.3 | 143.6 | 0.967 [0.934, 1.001] |
| tensorflow-release | 410.7 | 393.8 | 0.956 [0.930, 0.984] |
| chrome-release-x86_64 | 702.7 | 696.8 | 0.999 [0.977, 1.022] |
| chrome-release-arm64 | 922.3 | 891.9 | 0.967 [0.932, 1.003] |
| rustc-driver | 107.0 | 96.3 | 0.971 [0.816, 1.154] |
| zed-debug | 617.0 | 471.0 | 0.765 [0.716, 0.816] |
| bevy-dylib | 1016.3 | 782.5 | 0.769 [0.738, 0.800] |
| mold-debug | 257.1 | 231.9 | 0.898 [0.836, 0.964] |
| w8-gc | 68.9 | 70.1 | 0.987 [0.859, 1.135] |
| w10-rust-dbg | 62.1 | 57.9 | 0.935 [0.799, 1.095] |
| clang-debug | 1762.0 | 1339.8 | 0.778 [0.723, 0.836] |
| pytorch-debug | 1467.8 | 1294.2 | 0.871 [0.810, 0.936] |
| chrome-debug-x86_64 | 2604.4 | 2034.3 | 0.782 [0.736, 0.831] |

### Identical-code folding on Chrome release (same host)

Hash static target identities while packing them. The initial partition can
use the low word of each callee's structural hash as its first class. Two
foldable callees must have the same seed. A collision still needs exact
comparison and refinement. This avoids comparing many callers whose
instructions match but whose destinations already differ. When bytes match
outright, compare the relocation sites in one pass. Unequal bytes still
need the checks for bits preserved by the target architecture.

Against `fde35e9b9f`, release builds, warm inputs, cache off. At four workers,
six paired runs with `--stats` and fresh tmpfs output took 372 → 356 ms in
ICF on x86-64 and 428 → 397 ms on arm64. Whole links below use fresh ext4
outputs on the same kind of private volume as above, without instrumentation.
Six balanced pairs per cell in `bench-article.py`.

| Chrome target | Workers | Before (ms) | After (ms) | Ratio |
| --- | ---: | ---: | ---: | ---: |
| x86_64 | 4 | 1873.0 | 1860.7 | 0.988 [0.977, 0.998] |
| arm64 | 4 | 2446.0 | 2417.2 | 0.988 [0.977, 0.999] |
| x86_64 | auto | 561.1 | 550.1 | 0.970 [0.942, 0.999] |
| arm64 | auto | 741.5 | 748.0 | 1.004 [0.970, 1.039] |

Both Chrome captures matched byte for byte across builds and worker
counts. Forcing `--icf=all` and `--icf=safe` separately also gave identical
outputs on Clang, PyTorch, Firefox, Blender and TensorFlow release.

### Leave room for ELF symbol tables after section GC (same host)

Both Chrome release links reserved 512 MiB and finished preparing it
before GC. The x86-64 image took 595 MiB, arm64 617 MiB. The workers
writing `.strtab` took most of the remaining output faults.

On Linux, when workers can prepare all of a fresh reservation from 512 MiB
to below 2 GiB, map room for up to another quarter. Leave the initial
disk allocation unchanged.
Once GC prices the live bytes, let a preparing worker extend the file up
to that estimate within the mapping. The x86-64 run requested another
84,525,166 bytes. Smaller initial limits, deferred starts, stripped
images, sparse files, tmpfs and reused outputs keep their previous
policy. A failed block reservation leaves
the old limit on faults in place. The writer retries at the final size.

Release links against `4611e70f5e`, same private ext4 setup with 24 GiB,
`bench-article.py`, fresh outputs, warm inputs, cache off. Twelve paired
rounds at automatic width, eight at four workers.

| Link | Workers | Before (ms) | After (ms) | Ratio |
| --- | ---: | ---: | ---: | ---: |
| chrome-release-x86_64 | auto | 560.2 | 533.1 | 0.944 [0.919, 0.970] |
| chrome-release-arm64 | auto | 729.1 | 707.3 | 0.962 [0.945, 0.979] |
| clickhouse-release | auto | 427.5 | 419.4 | 0.975 [0.938, 1.012] |
| tensorflow-release | auto | 346.8 | 344.5 | 0.997 [0.984, 1.010] |
| chrome-release-x86_64 | 4 | 1868.4 | 1837.9 | 0.983 [0.977, 0.990] |
| chrome-release-arm64 | 4 | 2400.7 | 2383.7 | 0.990 [0.987, 0.994] |

All 21 C++ captures matched the previous output byte for byte. With
and without `--fork`, limiting the file to its exact size still worked.
On a small test volume with 544 MiB free, the initial reservation
succeeded, the extension failed with `ENOSPC` and the link reported
the error without leaving a partial image.

### Skip ICF aliases when finding code padding (same host)

An ICF alias points back to its representative, so even a layout in
input order could send all of `.text` through a second scan and sort.
Both placements cover the same bytes. Ignore aliases in the gap walk
when relaxation has deleted no bytes. Still check the order of the
remaining contributions for shuffling and explicit symbol order.

With temporary counters, the Chrome x86-64 link went from sorting
1,161,936 ranges to none, arm64 from 1,147,458 to none. In separate
four-pair development runs the write phase took about a third fewer
page faults on both. Both Chrome outputs matched byte for byte,
including links over a poisoned previous output.

Release links with and without this change, same private 24 GiB ext4
setup, `bench-article.py`, fresh outputs, warm inputs, cache off.
Twelve paired rounds at automatic width, eight at four workers.
Times are medians, ratios are paired after/before with 95% intervals.

| Link | Workers | Before (ms) | After (ms) | Ratio |
| --- | ---: | ---: | ---: | ---: |
| chrome-release-x86_64 | auto | 531.6 | 521.1 | 0.977 [0.958, 0.997] |
| chrome-release-arm64 | auto | 710.1 | 695.8 | 0.979 [0.961, 0.997] |
| chrome-release-x86_64 | 4 | 1832.7 | 1802.9 | 0.989 [0.976, 1.002] |
| chrome-release-arm64 | 4 | 2386.3 | 2344.7 | 0.985 [0.975, 0.995] |

### Fill ELF code padding while copying ordered jobs (same host)

Fresh streaming links already have ordered jobs grouped by output
section. Reading placements and input section headers again to find
padding cost a second walk, a gap list, and stores to many pages
another core would soon write.

Each piece of the ordered copy now takes the gap before its first job.
The last piece also takes the section tail. Register exactly that
interval with the build ID gate and release it after the stores.
The gate must include even a gap that spans several digest chunks.

This requires full coverage of ordinary code inputs. Flag NOBITS
inputs in file-backed code during the existing scan. Keep the general
fill for these and for sparse job tables, deleted bytes, incremental
slots, stubs, nested sections, mixed code and linker contents, script
data in code, and sections needing padding with no job to own it.
The arm64 Chrome link, for example, has 28,199 stubs.

Release before and after the change at `90b0966237`, fresh files on
the private 24 GiB ext4 volume. Warm inputs, cache off, twelve paired
rounds at automatic width and eight at four workers. Medians in ms,
paired after/before ratios with 95% intervals. C++ links use
`bench-article.py`, Rust links use `bench-scorecard-dev.py`.

| Link | Workers | Before (ms) | After (ms) | Ratio |
| --- | ---: | ---: | ---: | ---: |
| chrome-release-x86_64 | auto | 639.2 | 644.9 | 0.998 [0.975, 1.022] |
| clickhouse-release | auto | 412.8 | 406.5 | 0.976 [0.957, 0.994] |
| tensorflow-release | auto | 372.1 | 370.3 | 0.995 [0.980, 1.009] |
| zed-debug | auto | 462.9 | 459.1 | 0.997 [0.968, 1.027] |
| bevy-dylib | auto | 800.9 | 791.5 | 0.994 [0.969, 1.018] |
| chrome-release-x86_64 | 4 | 2064.6 | 2060.1 | 0.995 [0.988, 1.002] |
| clickhouse-release | 4 | 1297.9 | 1286.2 | 0.989 [0.977, 1.001] |
| tensorflow-release | 4 | 942.8 | 926.4 | 0.978 [0.962, 0.994] |
| zed-debug | 4 | 1500.5 | 1483.8 | 0.991 [0.973, 1.010] |

At automatic width the interval excludes parity for ClickHouse. At
four workers it does so for TensorFlow. In separate eight-pair release
runs with `--stats` at automatic width, the Chrome x86-64 write phase
took 6.6% less CPU time and 21.7% fewer faults. TensorFlow's write
phase took 11.2% less CPU time and 11.8% fewer faults. Zed's write
phase took 11.8% less CPU time and 13.4% fewer faults. These phase
results include measurement overhead.

All 21 C++ captures matched the previous binary's output exactly.
So did 60 generated links with large alignment gaps, including
NOBITS alongside code, linker script data and shuffling, on x86-64,
i386, arm64 and RISC-V. Relinks over a poisoned file restored all
six tested images on the original inode.

### Finding merged debug strings from relocation addends (same host)

[FTLC's ELF writer](https://github.com/rysana-os/ftlc/blob/7e83658721a3a8f8b9e15603f3093cfc84bf8e0a/src/os/linux/elf.cpp#L129-L180)
keeps the pooled address at the original string index. An ELF section
symbol and addend give Bald a byte offset, sometimes inside a string.
The index gives a starting fragment for every 64 bytes of input. In
four-worker traces of `FragStarts` lookups the target was there or
within the next three entries in 98.8% of 155.6 million Clang debug
lookups and 97.1% of 22 million Godot debug lookups. The counters
collected complete groups of 200,000 per thread.

Compare those three starts independently. Since the starts are ordered,
the number at or below the requested offset is exactly how many entries
we can skip. Keep the existing walk for the rest, including the end
label after a reused last fragment. The tables and the cache stay the
same size.

Development comparison against `2466735bca`, release builds, warm inputs,
fresh files on a private preallocated 32 GiB ext4 volume, fork on, cache
off. Twelve balanced pairs per cell with `bench-article.py` for the C++
captures and `bench-scorecard-dev.py` for Mold, Zed and Bevy. Medians
in milliseconds and geometric mean of paired after/before ratios with
95% intervals.

| Link | Workers | Before (ms) | After (ms) | Ratio |
| --- | ---: | ---: | ---: | ---: |
| godot-debug | 4 | 1240.8 | 1185.5 | 0.945 [0.910, 0.982] |
| clang-debug | 4 | 4451.4 | 4297.8 | 0.969 [0.950, 0.989] |
| clickhouse-debug | 4 | 4367.1 | 4359.0 | 1.003 [0.996, 1.009] |
| pytorch-debug | 4 | 2646.4 | 2577.0 | 0.981 [0.964, 0.998] |
| firefox-debug | 4 | 2229.1 | 2249.6 | 1.003 [0.988, 1.018] |
| mold-debug | 4 | 385.9 | 383.1 | 1.003 [0.983, 1.023] |
| zed-debug | 4 | 1468.5 | 1468.9 | 1.007 [0.996, 1.018] |
| bevy-dylib | 4 | 2035.8 | 2003.1 | 0.986 [0.981, 0.992] |
| godot-debug | auto | 398.6 | 397.6 | 0.988 [0.968, 1.008] |
| clang-debug | auto | 1355.2 | 1361.2 | 1.009 [0.985, 1.033] |
| clickhouse-debug | auto | 1977.7 | 1939.4 | 0.990 [0.974, 1.007] |
| pytorch-debug | auto | 1304.7 | 1270.0 | 0.982 [0.954, 1.012] |
| firefox-debug | auto | 831.8 | 830.0 | 0.993 [0.960, 1.028] |
| mold-debug | auto | 227.0 | 233.0 | 1.015 [0.977, 1.054] |
| zed-debug | auto | 453.1 | 455.6 | 1.000 [0.980, 1.019] |
| bevy-dylib | auto | 787.4 | 795.1 | 0.998 [0.983, 1.014] |
| clang-release | auto | 92.1 | 89.3 | 0.971 [0.948, 0.995] |
| godot-release | auto | 81.7 | 80.4 | 0.974 [0.930, 1.019] |
| pytorch-release | auto | 118.7 | 114.3 | 0.963 [0.906, 1.023] |

At four workers Clang and Godot debug cleared the 1% margin. At
automatic width none of the intervals cleared it in either direction.

In one four-worker `perf stat` run per build on tmpfs, user-mode branch
misses for the whole link fell from 367.0 to 299.3 million for Clang
debug and from 82.2 to 67.3 million for Godot debug. Instructions rose
by 0.9% and 0.3%, respectively. ClickHouse debug had a smaller drop
in misses (169.2 to 159.5 million). In its trace 91% of requests were
for the fragment after the previous one, compared with 1% in Clang.

All 21 C++ captures and 18 scorecard outputs matched byte for byte.
Twelve C++ programs passed startup checks, including Arm64 under QEMU.
The other nine were shared libraries checked structurally. Five debug
links also matched at one and four workers and restored a poisoned
output in place.

### Repeated ELF library searches (same host)

[FTLC's result cache](https://github.com/rysana-os/ftlc/blob/2233c5577e30965c7735b2ea15bb3e5c34c0a0a5/src/driver/cache.cpp#L262-L297)
checks a filesystem observation once across several candidates. The
LibreOffice release capture has 269 `-L` entries with 44 distinct
spellings. In one four-thread trace Bald asked about a single missing
`libz.so` path 438 times.

Within one `-l` search a hit ends the search. Skip an exact repeat of
a directory unless reporting attempts or a rejected library. This keeps
the order of scripts, default directories and input files. Record the missing
paths for relinking, but build no path for a name known absent from a
listing when neither the cache nor diagnostics need it. On Unix check
for a missing directory on its fourth probe. Like a listing, that
observation lasts only for this search path in this link.

Against a21257ba5e, release binaries on the EPYC 9454P. On LibreOffice
release, pathname `statx` calls fell from 24,447 to 9,097. Fresh ext4
output, fork, warm inputs, cache off, 12 balanced pairs. Four workers
took 264.9 → 258.1 ms (paired ratio 0.977, 95% interval 0.967–0.987).
The debug link at four workers was inconclusive (0.984, 0.965–1.003).
With automatic workers, the first 12 debug pairs suggested a slowdown
(1.035). An independent 28 pairs gave 0.996. Across all 40 pairs neither
debug (1.008, 0.987–1.029) nor release (0.996, 0.976–1.016) resolved
a change.

A separate stress test searched 800 directories for 200 empty archives
in a final directory, with an entry object. Median ms, eight balanced
pairs, fresh tmpfs output.

| First 800 directories | Four workers | Automatic |
|---|---:|---:|
| 40 directories repeated 20 times | 47.4 → 9.7 | 25.1 → 10.9 |
| 800 missing directories | 490.5 → 16.1 | 432.1 → 37.3 |
| 800 distinct empty directories | 47.7 → 44.3 | 25.4 → 25.6 |

Both GNU and LLD modes retained all 24 warnings for a repeated incompatible
library. A cached link switched libraries when the earlier directory
appeared and switched back when it disappeared. Each image matched a clean
link. The two LibreOffice captures, Blender, Clang and Firefox release
and Zed debug matched the old binary at one, four and automatic workers.

### ELF dependency reports (same host)

FTLC [marks each definition with its block](https://github.com/rysana-os/ftlc/blob/2233c5577e30965c7735b2ea15bb3e5c34c0a0a5/src/backend/liveness.h#L25-L43)
and [caches the users of a header](https://github.com/rysana-os/ftlc/blob/2233c5577e30965c7735b2ea15bb3e5c34c0a0a5/src/driver/include_report.cpp#L289-L309)
when reporting includes. For `--print-dependencies`, remember the last
section that used a global in this file. That avoids clearing a large
set for each small section. Describe the provider and demangle the name
once per referenced global. The binding belongs to the reference.
Clang release prints 678,502 rows with 32,988 distinct displayed names.

Keep rows until every file's relocations have been read successfully.
Expand them in parallel into reusable buffers, at most 256 chunks of
1,024 rows at a time, and write in input order. Keeping every file's
formatted text at once was slightly faster on short reports but used
an extra GiB on Zed. The bounded version lowered peak RSS from 14.8
to 9.6 GiB there (4.96 GB report, four workers, no fork, tmpfs).

Against a3fce8a754, EPYC 9454P, release, warm inputs, cache off, fork,
fresh executable and report on ext4. Ten balanced pairs, median link ms
and 95% interval for the paired time ratio. Ordinary links skip this code.

| Release capture | Four workers | Ratio interval | Automatic | Ratio interval |
|---|---:|---:|---:|---:|
| Clang | 513.8 → 393.3 | 0.744–0.778 | 311.2 → 284.3 | 0.904–0.935 |
| Godot | 425.6 → 347.1 | 0.796–0.823 | 223.4 → 213.7 | 0.929–0.981 |
| Firefox | 759.6 → 622.3 | 0.758–0.840 | 497.1 → 467.8 | 0.918–0.963 |
| LibreOffice | 562.3 → 494.6 | 0.865–0.894 | 336.4 → 317.5 | 0.905–0.967 |

With `--no-demangle` on tmpfs, Clang and Firefox release still gained
about 8% at four workers. Automatic was inconclusive (four pairs).
The reports and executables matched byte for byte, including Zed and a
case with a large section followed by 24,000 small ones.

### Scanning versioned ELF archive names (same host)

[FTLC's byte scanners](https://github.com/rysana-os/ftlc/blob/2233c5577e30965c7735b2ea15bb3e5c34c0a0a5/src/support/scan.h#L12-L54)
check several delimiters per load. Here we can usually skip one search.
No archive symbol table in the Clang, Godot or Blender release samples
contained an `@` in its strings. Only 18 of 17,230 ClickHouse members
with globals had one. Check the string table once, then skip the version
test on each global if the marker is absent. A hit can belong to a local
or unused name, so it leaves the exact test in place. So do tables of
256 bytes or more per global, to bound the cost on sparse tables.

Against 3d9e88ce76, release, EPYC 9454P, warm inputs, cache off, fork,
fresh tmpfs output. One entry object with each capture's distinct archives
as arguments, pulling in no members. Median link ms and 95% intervals
for the paired ratio over 20 balanced pairs.

| Release archives | One worker | Ratio interval | Four workers | Ratio interval |
|---|---:|---:|---:|---:|
| Clang | 60.9 → 59.5 | 0.971–0.984 | 23.9 → 23.7 | 0.972–1.017 |
| Godot | 60.8 → 58.4 | 0.957–0.967 | 23.3 → 22.2 | 0.925–0.969 |
| Blender | 85.1 → 83.1 | 0.971–0.980 | 31.8 → 31.4 | 0.949–1.013 |
| ClickHouse | 304.3 → 294.1 | 0.964–0.969 | 103.6 → 101.2 | 0.964–1.005 |

With the full release links over ten balanced pairs, four-worker CPU
time in `expand` fell 1.7% on Clang, 4.6% on Godot and 3.7% on Blender.
Only Godot showed a clear change in wall time (159.7 → 157.6 ms, ratio
0.985, 0.974–0.996). Automatic worker counts were inconclusive for all
three. The outputs also matched for ClickHouse and Firefox release and
Zed debug, at one, four and automatic workers.

### Checking missing libraries on an unchanged link (same host)

[FTLC sorts cache dependencies by path](https://github.com/rysana-os/ftlc/blob/2233c5577e30965c7735b2ea15bb3e5c34c0a0a5/src/driver/cache.cpp#L392-L398).
Bald already sorts and deduplicates search misses before writing them.
Borrow runs of paths with the same parent from that list. This avoids
two hash lookups per path and keeps the original spelling available if
a directory entry needs an individual probe. A rename or subdirectory
can split a run. Short runs still use direct probes. As before, an
incomplete directory listing cannot rule a name out.

Against 3d9e88ce76, release, EPYC 9454P, fork, warm inputs, tmpfs cache
and output, `--stats`. Every timed invocation reported `null-link`.
Median elapsed ms and 95% intervals for the ratio in 16 balanced pairs.

| Search path or capture | Four workers | Ratio interval | Automatic | Ratio interval |
|---|---:|---:|---:|---:|
| 800 missing directories | 32.91 → 23.85 | 0.711–0.735 | 27.09 → 20.74 | 0.755–0.775 |
| 800 empty directories | 32.98 → 23.71 | 0.709–0.727 | 25.39 → 19.53 | 0.632–0.801 |
| 40 directories repeated 20 times | 5.99 → 5.63 | 0.896–0.979 | 6.87 → 6.49 | 0.929–1.004 |
| Eight directories and libraries | 3.76 → 3.57 | 0.911–1.044 | 4.26 → 4.06 | 0.891–1.058 |
| LibreOffice release | 14.31 → 14.32 | 0.988–1.016 | 13.29 → 13.19 | 0.966–1.033 |
| LibreOffice debug | 13.64 → 13.65 | 0.975–1.022 | 13.25 → 13.35 | 0.974–1.039 |

The first three rows search for 200 libraries in a final directory.
Only large lists of distinct misses clearly benefit at both widths.
In both GNU and LLD mode, introducing and removing a higher-priority
archive at six positions across split runs gave the same bytes and
exit status as a clean link at every step.

### Hashing the code in an ELF identical code folding candidate (same host)

FTLC [hashes a function body once](https://github.com/rysana-os/ftlc/blob/2233c5577e30965c7735b2ea15bb3e5c34c0a0a5/src/arch/x64/codegen.cpp#L8568-L8574)
and [includes the operand descriptions separately](https://github.com/rysana-os/ftlc/blob/2233c5577e30965c7735b2ea15bb3e5c34c0a0a5/src/arch/x64/codegen.cpp#L121-L153).
Bald's prefilter used to start a keyed hash for each span between
relocations. In sections of at most 64 KiB with three or more relocations,
mask the fields in one reusable copy and hash the bytes once. If all the
fields are four zero bytes, hash the input directly. Both paths still
include each offset and type. Sections eligible to fold have equal lengths
and relocation counts. Exact comparisons still check preserved bits,
targets and unwind records.

Keep the prefilter's 64-byte minimum. Including every shorter function
avoided about 74,000 additional target checks on Chrome x86-64, compared
with the 9.85 million already avoided. Lowering the minimum to 32 bytes
left folding time flat on both Chrome captures.

Against bbffc6181c, release on the EPYC 9454P, four workers, cache off,
warm inputs, fork, fresh tmpfs output and `--stats`. Eight balanced pairs.
Both Chrome captures request `--icf=all` already. The other three rows
add that flag. Median ms with paired time ratios and 95% intervals.

| Release capture | Folding | Folding ratio | Whole link | Link ratio |
|---|---:|---:|---:|---:|
| Chrome x86-64 | 381.3 → 371.5 | 0.974 [0.967, 0.980] | 1972.3 → 1965.7 | 0.994 [0.986, 1.002] |
| Chrome Arm64 | 430.1 → 412.1 | 0.966 [0.953, 0.979] | 2643.0 → 2623.2 | 0.992 [0.982, 1.002] |
| Clang | 37.9 → 36.2 | 0.959 [0.942, 0.977] | 193.3 → 191.1 | 0.989 [0.979, 0.999] |
| Godot | 45.3 → 44.1 | 0.969 [0.957, 0.981] | 202.3 → 200.3 | 0.989 [0.979, 1.000] |
| Firefox | 81.4 → 78.5 | 0.963 [0.952, 0.974] | 338.4 → 336.6 | 0.995 [0.977, 1.014] |

Folding improved on all five. Whole-link CPU time fell by 0.6–1.0%.
The two Chrome wall-time intervals include no change. Images matched
on both architectures, including explicit relocations with different
initial field contents, targets and instruction bits across the copy limit.

## Mold 3.1 on Mach-O (December 25, 2026)

Mold 3.1.0 has beta support for Apple targets. Links captured from clang-21
and lld (release, arm64), 21 interleaved rounds in a VM, medians:

| Link | Apple ld | Bald | Mold |
| --- | --- | --- | --- |
| clang-21 | 0.31 s, 565 MB | 0.18 s, 596 MB | 0.16 s, 508 MB |
| lld | 0.23 s, 338 MB | 0.15 s, 352 MB | 0.13 s, 308 MB |

Per round, Bald takes 1.12 and 1.24 times Mold's wall time. The machine was
busy, so single ratios are noisy. Folding is the largest difference: Bald's
`macho-icf` took 83 ms on clang-21, where Mold's address scan, literal
merging and folding took about 32 ms. Rust debug links are level, and so
is an LTO link, where LLVM takes nearly all the time.

**What the comparison found in Bald's output.** clang-21 was 1.9 MB larger
than ld64's and Mold's. Functions that ld64 folds stayed apart because
Bald compared what they refer to too narrowly:

- a call of a weak definition by name, although nothing outside the image
  could replace a hidden one. References now compare by the definition that
  wins (`bald_macho_coalesce::winners`), unless a copy of it is exported.
- a load of a literal by its object. Literals fold first now, and compare
  by the copy that stays.
- `__literal4`, `__literal8` and `__literal16` were not merged at all:
  clang-21 had 33,589 8-byte numbers, 866 of them distinct.

clang-21 is now 109.62 MB (before 111.50, ld64 109.65) and its `__text`
65.07 MB (ld64 65.10); lld 65.73 MB (before 67.04, ld64 65.82). The time
is unchanged within noise. An address in data that may be the end of one
number rather than the start of the next (a section-relative pointer) keeps
that object's numbers together, and a number a symbol names stays apart.

**Losing weak copies are not folded.** Folding took in every copy of a weak
function, and most lose to another object's and are left out of the image.
Now that the winners are known first, only they are candidates: on clang-21
`macho-icf` went from 83.0 to 59.5 ms (medians of 41 in a VM), with the
same output. A CPU profile then puts folding at about 35 CPU ms.

In that profile `__psynch_cvwait` leads with about 140 of 450 ms. It is
worker threads falling asleep and waking for lack of work, not a cost to
remove by itself: what is left to gain on this link is in phases that keep
few threads busy. File reads and writes were under 10 ms.

### Towards 0.77 times Mold's time (December 26, 2026)

Wall time of a link on the host, lower quartile of 21 paired rounds: clang-21
135.8 -> 123.4 ms, lld 77.3 -> 69.5 ms and a rust-analyzer debug link
209.2 -> 188.1 ms from finding relocation targets once per link
(`bald-macho-references`, `bald-macho-known-addresses`) and from the memory
objects below. In a VM (31 rounds, on a busy host) the medians are then 0.15 s
against Mold's 0.16 s for clang-21, and 0.11 s against 0.12 s for lld. The goal
is 0.77 times Mold's time, so most of the way is left.

- **macOS takes one kernel lock per memory object on a page fault.** Threads
  that fault in one large mapping wait for each other. An object per 2 MiB
  (`bald-vm-objects`) halves the system time of faults.
- **APFS takes writes to one file one at a time.** Writing 109 MB takes 10 to
  13 ms on one thread, so it has to overlap other work. The code of an image
  of 32 MiB or more is written while the rest of it is relocated and its
  unwind records and chained fixups are made. With hashes instead of a sort
  to find repeated strings (`bald-repeats`), clang-21 goes from 155.5 to
  146.1 ms and lld from 81.9 to 77.6 ms (41 rounds, on a busy machine);
  the rust-analyzer debug link stays level within noise.
- **The last close of a large file just written takes 4 ms on APFS**, and
  nothing else at the end of a link does. The process that lingers after the
  link closes it. macOS runs a file, and checks its signature, while another
  process still has it open for writing.
- Few serial steps are long now, but there are many of 0.5 to 1 ms. Starting
  a parallel step in a link costs 10 to 20 µs, so each of them is worth
  splitting. Dense tables make that possible where a hash map did not:
  archive symbols (`bald-macho-archive-numbers`), folded atoms
  (`bald-macho-folds`), hidden weak names. With these and the late close,
  clang-21 goes from 112.4 to 99.5 ms, the rust-analyzer debug link from
  181.6 to 176.2 ms, and lld stays at 64 ms (31 rounds).
- One performance core needs 375 ms for the clang-21 link, and all ten cores do
  pure computation about 6 times as fast as one: 63 ms at best, plus 11 ms
  for the process and the serial start. Seven to ten threads take equally
  long in paired rounds.
- A process costs 3.4 ms to start, and Bald's own start another 2 to 2.5 ms.
- Tried without gain: workers that spin or search longer before they sleep;
  interning the string table in shards; a chunked pipeline for debug maps;
  fat LTO; writes out of order or through a mapping; `mlock` or `WILLNEED`
  before the first access; sharing freed blocks of 4 KiB or more between
  threads.

### Where the rest of the time goes (Apple M4, December 26, 2026)

With a shared table for partitioning by hash, unwind records made during
relocation, and large buffers freed after the link has reported, clang-21 took
0.84-0.86 of Mold 3.1.0's time and lld 0.86-0.87 (61 rounds in a VM, both
forking). Sessions differ by about 4%. The aim of 0.77 is not met.

- Outside a VM the same changes took 1% off clang-21 (97.9 to 96.7 ms) and
  3.5% off lld (61.5 to 59.4 ms).
- Compare with Mold only in the default mode, which forks: `--no-fork` adds the
  time to free the inputs and buffers (`munmap` of 80 MB: 0.55-1.5 ms).
- Sampling with `samply` at ten threads misses most samples. Use it only with
  `--threads=1`.
- CPU counts per phase include Rayon's searching for work. Recording each
  worker's `start_looking` and `work_found` gives the true idle time: about 195
  core-ms of the wide pool's 850 on clang-21. Leave out the worker that waits
  in `install` for that pool, which otherwise looks idle throughout.
- About 9 ms of that link had nearly every worker idle: the second half of the
  code is written after relocation ends, by the one thread that APFS lets write
  to a file (about 10 GB/s), and 1 ms makes the unwind blob.
- 86% of the archive members of these links are selected, so avoiding the rest
  gains nothing.

Tried without a gain, on the local branch `macho-stream-write`: relocating the
code in 512 KiB parts, in order, while a thread of its own writes each part that
is final. The images were the same, but clang-21 took 1.000 and lld 0.986 of
the time before (30 rounds). Relocation still ended with 3.5 ms in which one
thread ran. What it waited for was not found: when each part ends and when
each write starts would show it.

### Branch islands of an image with room (Linux, EPYC 9454P, December 26, 2026)

An image over 128 MiB plans islands of branch thunks (`bald-macho-thunks`).
The room that a cached link leaves after each section put 75,136 atoms of the
Bald 1.0.0 debug build near the reach of a branch, against 28,810 without it,
and the planner scanned every branch twice and went five rounds: 300 ms at 4
threads. It now scans again only when the ends of a branch can have moved apart
by its margin, and the first round also gives thunks to branches that barely
reach. That leaves one scan and two rounds. A first link with the default cache goes from
1376 to 1157 ms at 4 threads and from 731 to 577 ms at the default count
(medians of 5); the image grows by 0.04%.

At `--threads=1`, Bald writes on its one thread since `d391bca70f`. Before, it
wrote on threads of its own beside it, so one-thread times from before that
commit are 3 to 7% lower than one CPU allows.

WebAssembly links with debug information resolved the symbol of every function offset in it to find the objects whose
code must not grow. In libc++ 89% of these name the same symbol as the one before, which are now skipped. C++ programs
with libc++ 18 link with 0.3 to 1.6% fewer instructions (callgrind, one thread).

A Mach-O relink with thousands of changed objects, as after an edit of a common header, found each one's recorded file and
object by scanning the lists of all of them. The first relink of 30,000 small objects with 3,750 of them changed took 1.83 s where a
full link took 0.36. From the fifth lookup on, both lists are now indexed by name (`ByName`), and it takes 0.38 s.

A relink whose inputs all have new names or times but the old contents, as after a move of the build directory or a fresh
checkout, wrote each recorded field with a `pwrite` of its own. Only relinks that patched the output mapped the cache for many
fields. Null relinks, the repairs before a PE edit, and patches of few inputs with many repairs now do so from 64 inputs, too. With 32,000 objects renamed, an ELF relink
went from 2.08 to 0.30 s (full link 0.4) and a Wasm one from 1.34 to 0.28 (0.7). With 30,000 touched, ELF went from 0.6 to 0.18 s.

A Mach-O relink compared every renamed or touched object by mapping it, since the hash without debug sections could not be taken
piece by piece (`bald-fast-relink-rehash`). The threads then waited for each other to map and unmap: 32,000 renamed objects took
2.07 s, a full link 0.36 to 0.43. Objects of up to 256 KB are now read whole into the storage that each thread keeps: 0.33 s.

`--section-start` was quadratic in the number of options and of output sections: about ten passes of the layout scanned the list
for each section. Most now look names up in a table (`Starts`). Parsing and `headers_apart` still scan it, as proofs cover that code.
With 16,000 sections, each with an address of its own, an LLD-mode link went from 1.83 to 0.53 s (0.36 with a script) and one in GNU
mode from 3.40 to 1.26 (0.35). LLD 18 takes 0.18.

`/print-symbol-order` walked an object's whole symbol table for each COMDAT that the profile names. It now walks each table once.
With 8,000 profiled COMDATs in one object, the link went from 5.0 to 0.05 s (LLD 18 takes 1.4 s for a similar one).

A Mach-O link that keeps a cache compared each atom's section with every `-sectcreate` and `section$start$`/`section$end$` name,
except in the parallel merge, from 16,384 atoms on, which does so once for each output section. Names that no atom goes to are now
left out first (`reached`). With 4,000 `-sectcreate` options and as many atoms, a cold link went from 0.23 to 0.04 s.

`--why-live` searched the whole graph of references from each symbol that its glob matched, back to the nearest root. One search from
all roots now finds the same chains (`Paths`), and the report is buffered: 4,000 functions that call each other as a tree take 0.03 s
instead of 0.46, a chain of as many (278 MB of report) 1.8 s instead of 7.2. Sections in a cycle that no root reaches had a chain to
wherever the search ended. It now ends at the cycle's first section.

Several passes compared two lists of names from the command line or a script name by name. They now use sets: `-u` with `--wrap`,
`--trace-symbol`, `--require-defined` and the PROVIDEs of a script (`used_roots` also went through all assignments again for each `-u` name),
`--wrap` with the names that a script reads, and `--ignore-unresolved-symbol` with weak names. With 12,000 of each, `--undefined` and
`--defsym` took 2.0 s and take 0.21; 32,000 `-u` and `--require-defined` names of archive members took 4.1 s and take 0.3.
`bald-undefined-diagnose` still scans the ignored names for each undefined one, as proofs cover that code.

In GNU mode, ALIGNOF of an empty section that the layout has not reached evaluates that section's ALIGN, which can ask for
another's ALIGNOF. `.a : ALIGN(ALIGNOF(.a)) { x = .; }` overflowed the stack, and in a chain where each ALIGN asks twice each
section doubled the time (20 took 1.2 s). `EmptySections::forward_alignment` now evaluates each once for a query, finds none for a section that
asks for its own, and follows at most 64. Each query also listed every address that the script reads: ALIGNOF of 8,000 sections
without statements took 4.5 s, and takes 0.09 with one list for a pass (`bald_script_empty_policy::References`).

`--verbose` wrote each line about a library that is not there to standard error in three pieces. One write for a line took a search for
1,200 libraries in 1,200 directories (2.9 million lines) from 3.0 to 1.8 s, and keeps the lines of parallel links whole.

A relink that patches the image did some work per symbol or section by scanning all of its object's others. After an edit that made
an object of 40,000 thread-local or zero-filled variables lose most of them, an ELF patch looked for each symbol among all of the object's
ranges (0.5 to 1.4 s, a full link takes 0.15). `bald_elf_replace_zeroed::ranges::Ranges` finds the first range by address, and scans only where
ranges overlap. A PE patch that lays a `$`-grouped table out again looked for each row's section among all of its object's: with 20,000
`.data$N` sections it took 1.3 to 2.2 s, and takes 0.2 to 0.45. New imports (PE, ELF, Mach-O) and RISC-V exports are now looked up in sets too.

More lists from the command line, scripts or objects are now looked up in sets: files that the `-T` scripts of a GNU-mode link INCLUDE (cubic:
2,000 scripts with one each took 6.7 s, and take 0.6, as each script still goes through all assignments), `-mllvm` and plugin options, `.deplibs` names,
`/manifestdependency` and `-allowable_client` (40,000 took 1.8 s, and take 0.04). `--cmse-implib` with `--in-implib` compared each secure
gateway with all others: 16,000 went from 1.03 to 0.04 s. `-rpath` still compares each Mach-O path with all earlier ones (40,000: 1.9 s), as proofs cover
that code.

`--call-graph-profile-sort=cdsort` wrote the address of each node of both chains for every merge it weighed. Nodes now keep their offset in
their chain, and the gain adds the first chain's size to those of the second. A function with 80,000 callers and callees went from 2.1 to 1.0 s
(LLD 18 takes 10.9).

Relinks that replace an object asked for each name it lost, gained or shares with others whether some other object refers to or defines
it, and read those objects again each time. ELF, PE, Mach-O and Wasm patches now ask for all names at once or keep sets for the patch. An ELF object of a
shared library that stops using 2,000 functions of another took 1.3 to 2.4 s, and takes 0.04. One that drops 6,000 COMDAT functions that another
object also has took 3.0 to 3.5 s (a full link 0.02), and takes 0.13. A Wasm patch looked for room for each new datum among all
places already claimed, from the start: 2,000 classes went from 0.8 to 0.03 s, as a search now resumes where the last one for that size and
alignment ended (`Searched`).

A PE link that keeps a state looked through all of an object's symbols for each associative COMDAT section, for one that others can name.
This also slowed the first link: a DLL with 30,000 COMDAT functions, each with a table of private addresses, went from 17 to 0.27 s.

A Wasm patch traced the names that several archive members offer back to the requests that lead to them, with a pass over all members for each
step. With a chain of 16,000 members, a relink took 2 to 3 s (a full link 0.09), and takes 0.1: after four passes it looks requests up by name
(`keeps_first`). The search for a direct request of such a name also uses an index after 16 names.

`--fix-cortex-a8` looked for the relocation of each branch at a page's end from the start of its section's: with 524,288 calls in one
section, it took 0.2 to 0.4 s longer than without the option, and now takes about as long.

A PE patch woke the thread pool several times for each small object it laid out, and for each step along a chain of new members. Objects of
fewer than 1,024 symbols are now read on one thread: an edit that loads a chain of 6,000 members went from 0.85 to 0.16 s.

In GNU mode, a group of as-needed libraries where each next one is only needed by a member that the last one draws in still selects all
inputs again for each library: 1,200 of them take 1.7 s, and 2,400 take 13 s (GNU ld takes 33 s for 1,200).

A tenth audit swept programs compiled for each architecture, edits of compiled objects, error storms and images of thousands of output
sections. An image of many sections made patches slower than full links, as each part of an edited object was looked up among all sections:

- PE: an edit of an object with 16,000 output sections went from 1.7 to 0.11 s. `Destinations` finds the output of a name, `Places` the
  section of a symbol, and `Headers::section_at` searches by address.
- ELF: an attempted patch with 24,000 output sections went from 1.40 to 0.33 s. `Image::places` indexes the image's sections; use it, not
  `Elf::find`, to look up as many names as an input has.
- `--section-start` for 40,000 sections went from 3.4 to 1.8 s (GNU mode: 6.1 to 3.3 s). It is still quadratic: each option is compared
  with those before it in `store_section_start`, whose state the proof of `bald-args-state` builds.

Errors past `--error-limit` are only counted, so their text is not made, nor their names demangled: 200,000 undefined C++ names in LLD mode
went from 1.07 to 0.16 s, 100,000 undefined Wasm names from 0.52 to 0.12 s, and 100,000 Wasm duplicates from 0.57 to 0.09 s and from 613 to
116 MB. `--ignore-unresolved-symbol` for 8,000 names with 40,000 undefined ones went from 0.33 to 0.03 s.

An eleventh audit swept edits that change thousands of one thing at once (imports, exports, types, table slots, members), edits of a few
thousand symbols in images of 100,000, and shapes of archive graphs:

- ELF archive selection: both planners (`bald-resolve-extract-onepass` and `-unordered`) lower load times until they settle, and pass each
  time that falls on again. Where many waves follow one another along a chain of members, that is quadratic. Two archives of 32,000 members
  that refer on to each other took 10.2 s (GNU mode 0.2), and take 0.17. With `--wrap`, 16,000 members of 80 references took 5.4 s, and take 0.23.
  After four visits per member on average, the planners now load the members in read order, as they did when a plan was not proved.
- Wasm patches compared each new function type with all of the image's and all new ones, and each new table entry with the other new ones:
  64,000 functions of new types took 5.4 s (a full link 0.1), and take 0.3; as many new table entries went from 1.7 to 0.57 s.
  `OutputTypes` and `NewSlots` index them.
- A Wasm patch that loads new members listed all names that the link's inputs use again for each, and scanned the chunk that refers to them from
  its start: 4,000 members went from 0.47 to 0.12 s.

A twelfth audit swept chains and cycles of aliases, names that demangle to much more than they are, hashes of similar names and contents, graphs of
identical code, and files that include each other twice. Most are linear or capped. These were not:

- PE links followed the chain of `/alternatename` names and weak externals again for each name and relocation. 24,000 names in one cycle took
  over 10 s (LLD 18 does not end), 16,000 in a chain to an undefined name 5.7 s, and to an import 7 s (with `/map`, over 10). They take 0.1 s: the
  search for undefined names keeps the ends of long chains, and `chains::shorten` lets each alias lead to its import at once. `resolve_name`
  itself is covered by proofs, and is as it was.
- rustc-demangle prints on behind an error, and a broken v0 name that refers back to itself cost up to 1 MB of text, or 5 ms. 2,000
  such names in errors or for a version script with `extern "C++"` took 10 s. Printing now stops at the error.
- In GNU mode, `--gc-sections` scanned all unallocated sections again for what the last scan had kept. In a chain where such sections and code refer
  to each other in turn, 8,000 links took 1.07 s, and take 0.04. After three scans, the chain is followed (`chase_metadata`).

The search for slow names also found a name with a letter outside ASCII (`??_7B@@6é@`) on which the demangler of Microsoft names panicked.

A thirteenth audit swept names that collide in hash tables, CodeView and unwind data, and options and script commands given thousands of times. The
rest were linear or as fast as the linkers they imitate. These compared each item with all before it, or all of another list:

| Given 16,000 times, if not otherwise stated | Before | After |
|---|---:|---:|
| File names of one hash in a PDB's `/names` (60,000) | 0.98 s | 0.11 s |
| Names of one hash in `--gdb-index` (60,000) | 1.82 s | 0.03 s |
| `PHDRS` declarations, each used by one section | 2.0 s | 0.36 s |
| `:name`s of one section (GNU mode) | 4.0 s | 1.17 s |
| Empty outputs with `AT` beside a `PHDRS` (LLD mode) | 0.67 s | 0.16 s |
| Empty outputs that define a symbol (GNU mode) | 1.18 s | 0.19 s |
| `NOCROSSREFS` groups | 1.53 s | 0.14 s |
| `--compress-sections` rules | 1.44 s | 0.12 s |
| Directories of a `/vfsoverlay` | 0.48 s | 0.06 s |
| `$ld$previous$` directives of a dylib | 0.92 s | 0.19 s |
| `/pdbstream` names | 0.41 s | 0.26 s |
| Wasm target features (80,000 in three objects) | 7.27 s | linear |

`bald_version_wildcards::rules::Rules` finds the last (or first) of many patterns that matches a name. Still quadratic, at 16,000: `-z
dead-reloc-in-nonalloc=` rules (4.0 s; their list is in types that proofs read), `MEMORY` regions (1 to 2 s; GNU ld takes longer, as does LLD
for `>`) and chains of `INSERT` (0.5 s; LLD 3.1).

A fourteenth audit gave every option and script command that takes patterns 10,000 of them, and as many names: exact ones, `prefix*`, `*middle*`
and `name?`. About 70 other shapes (copy relocations, groups, COMDATs, weak and lazy references, and so on) were linear. These tried each pattern
on each name, and now look them up with `Rules`, which finds exact names and prefixes by hash and the rest by four literal bytes:

| 10,000 patterns and names, slowest kind | Before | After |
|---|---:|---:|
| `--undefined-glob` (20,000) | 11.7 s | 0.14 s |
| Version script with a wildcard in each node | 5.0 s | 0.07 s |
| `--section-ordering-file` with `*(.text.name)` lines | 3.2 s | 0.04 s |
| Mach-O `-why_live` | 2.9 s | 0.04 s |
| `--unique=` | 1.9 s | 0.03 s |
| `--why-live=` | 1.05 s | 0.03 s |

Left as they are: 10,000 `*middle*` input patterns in a linker script (5 s; LLD 1.6, GNU ld 7.3; other kinds are indexed), and as many
`--shuffle-sections=` rules (0.8 to 1.6 s; LLD 1.1 to 5.1), each of which moves what the ones before it have placed.

A fifteenth audit linked 16,000 files in each format, nested about 90 kinds of input 100,000 deep, compared the CPU time of 320 shapes and options at N
and 4N, and tried layouts that settle late, graphs of shared libraries, 40,000 cached links, 48 links at once and low limits. Nearly all were
linear. These were not:

- Each Mach-O input stub searched the disk again for every library that it re-exports through others. The memo of such searches served
  only direct ones, though the answer for an absolute name is the same at any depth. Each walk also looked for the public libraries it had met in a list.
  With 1,000 stubs that each re-export the next two, the link went from 6.3 to 1.4 s. It is still quadratic, as each walk lists all that
  its input reaches (LLD loads each library once).
- That memo also kept every stub it found open. An umbrella with more direct re-exports than the process may have files open (256 by default on
  macOS) failed to link. `Memo::keep_open` keeps 64.
- In GNU mode, `AS_NEEDED(AS_NEEDED(...))` nested 100,000 deep overflowed the stack. The list is now read without recursion.

Chains in which each section's size follows from the next one's still take a round of the layout for each (2,400: 7 s; GNU ld and LLD stop before
their values are right). `bald_layout_script_replay::rounds` bounds them.

A sixteenth audit gave every option of each driver, alone, repeated and in random combinations, to inputs at N and 4N, damaged 30,000 secondary
inputs (shared and import libraries, resources, stubs, scripts, lists), and read the sources for searches of a list for each symbol. The last found
most. Shapes that reach such a search need an option and an input that name the same things. At 32,000 names:

| Options | Before | After |
|---|---:|---:|
| `--discard-section` for each of 40,000 sections | 1.89 s | 0.04 s |
| `--wrap=X -u __real_X`, 64,000 defined in an archive | 3.18 s | 0.79 s |
| `--wrap=X` of common symbols | 0.23 s | 0.09 s |
| `--wrap=X`, a shared library needs undefined X | 0.74 s | 0.12 s |
| `--wrap=X` and a script with `PROVIDE(X = .)` | 0.92 s | 0.36 s |
| `--defsym=X=__start_Y` | 0.71 s | 0.14 s |
| Script `X = __start_Y` with `--gc-sections`, GNU mode | 0.28 s | 0.14 s |
| `-r --section-start=X=N`, GNU mode | 1.07 s | 0.60 s |

Measure CPU time with `--no-fork`: otherwise the linker's work is in a process that `RUSAGE_CHILDREN` of its caller leaves out.
Left as they are: `--section-start`, whose parser and `note_groups` compare each name with every other (0.6 s; the Lean proofs state both
functions), and `--why-live=*`, whose report grows with the square of a chain's length (8,000 functions: 2.3 GB).

A seventeenth audit repeated the option sweeps of the last two with `--no-fork` (each list option of every driver, with N and 4N distinct values or
files), linked code for 15 architectures under 14 sets of options, and gave scripts many output sections whose calls need thunks:

| Link | Before | After |
|---|---:|---:|
| Script with 16,000 output sections whose AArch64 calls need thunks | 1.50 s | 0.22 s |
| The same with `-z force-bti` | 1.62 s | 0.42 s |
| The same for Arm | 1.36 s | 0.22 s |
| Script with 16,000 output sections that RISC-V relaxation shrinks | 0.60 s | 0.38 s |
| GNU mode, 24,000 `-rpath` (or `--just-symbols` that is not a file) | 1.72 s | 0.01 s |
| PE, 10,000 `/includeglob:name` | 0.20 s | 0.02 s |
| PE, 10,000 `/includeglob:*name*` | 2.50 s | 0.03 s |

Planning passed over the placements of every input for each output section with calls. `bald-layout-veneer` now groups them by output once.

It also found a PowerPC64 link that failed with an internal error. The plan reserves a thunk's entries for the largest length that its target's
distance allows; once placed, the islands themselves could take a distance past 512 MiB, or 8 MiB for a thunk that saves r2, where that bound is
larger though the thunk is as short as before. Such a thunk now keeps what the plan reserved.

Left as it is: `--bp-compression-sort-section`, which tries every pattern on every section (10,000 of each: 4 s).
