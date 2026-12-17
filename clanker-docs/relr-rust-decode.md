# From Rust MIR to a cold RELR read

An incremental link can close the file and forget every parsed object.
After reopening, the replacement code needs the two RELR directory
destinations, the old sites in order and their signed implicit addends.
[`RustImage.cold_outcome` and `restart_from_bytes`](../verification/RelrRustDecodeRestart.lean)
give two ways to check the next edit.
For either mixed RELR and RELA history supported by
[`Restart.Outcome`](../verification/RelrParsedRestart.lean), every schedule
produces the same finite file. Starting from those bytes, the translated
RELR reader and writer agree with the forecast transaction on **any next
patch**, including its prior queue and a possible refusal. This assumes an
accepted ELF64 input, the matching initial layout, the existing history
conditions and preservation of the ELF header and program header array.
The result does not require a second successful audit of the edited file.

The [Aeneas proof](#independent-aeneas-proof) starts with file bytes.
It recovers the RELR directory, decoded sites and signed addends. It
also checks [one edit](#editing-the-reopened-table), [repeated RELR
edits](#repeated-relr-edits) and [mixed edits with sparse or whole-table
RELA publication](#mixed-edits) in Lean 4.36 without the Python translators.
The Lean 4.12 checks also inspect the sparse iterator graph and schedules.

## What is compiled

The [proof script](../scripts/check-relr-proof.sh) asks the workspace
Rust compiler for MIR from three actual library crates. Three narrow
translators consume that MIR. They regenerate Lean definitions in memory
and require equality with the definitions used by the kernel.

| Translator | Rust bodies | Scope |
| --- | ---: | --- |
| [Decoder](../verification/relr_decode_mir.py) | 5 | Cursor initialization and read, bitmap construction and iteration, the two loops of `decode` |
| [Table](../verification/relr_decode_tables.py) | 8 | `Tags::read`, `table`, `relatives` and five closures |
| [Image](../verification/relr_decode_image.py) | 14 | `span`, three integer reads, `Segment::read`, `Elf::offset_of`, `Image::deref`, `Dynamic::get`, directory selection and scanning, including their closures |

The decoder translator follows basic blocks and symbolically evaluates
integer operations, state updates, option branches and arithmetic
assertions. For the loops and larger library expressions, the translators
recognize structured regions from the graph. They check operand bindings,
captures, normal successor edges, loop back edges, early returns, pushes,
drops and projections. Constants and selected fields become operands in
the generated program. Rust names some imported constants without their
definitions in MIR. The translators check those definitions and named
field indices against the corresponding source declarations.

The 51 translation controls change the input **MIR**. Twenty-four check
that supported changes alter specific expressions in the generated
program. Twenty-seven require the translator to reject an unsupported
change, such as routing a push to the wrong loop, reversing a checked
slice or using the wrong byte order. They test the translation boundary
separately from mutations of production Rust checked with Kani.

## Decoder contract

[`RustDecode.decode_exact`](../verification/RelrRustDecode.lean) quantifies
over every finite byte list whose elements fit in eight bits and whose
length fits in 64 bits. It proves equality with `readIncremental` from the
[codec proof](../verification/RelrCodec.lean). The translated reader
distinguishes an assertion failure or exhausted fuel from a Rust
`None`. Only the latter can occur under the theorem's hypotheses and
library assumptions. A trailing partial word, a leading bitmap or an
unrepresentable exclusive cursor end returns `None`. This includes a
padding bitmap with no set bits. A failure late in the input discards
the preceding output.

The proof uses the identity that clearing the lowest set bit with
`x & (x - 1)` removes exactly the site selected by `trailing_zeros`
from the bit-by-bit reference expansion. The 64 units of inner-loop
fuel cover up to 63 emitted sites and the final empty test. There is
no fixed bound on the number of input words in the loop proof.
Unsorted addresses, duplicates and literal resets are all allowed.

A nonempty table of n entries can produce at most **1 + 63(n − 1)**
sites. `decoder_peak_attained` reaches that bound with one zero literal and
all subsequent payload bits set when the final cursor fits. The Rust
reader initially reserves 8n elements. `vector_budget` gives a sufficient
size condition for that reservation and subsequent doubling at every
full-buffer push. If 512n is less than 2⁶³ then all such byte counts
are representable on a 64-bit host. The capacity argument assumes that
growth policy. It cannot guarantee successful allocation.

## Independent Aeneas proof

Run `scripts/check-relr-aeneas.sh ../aeneas` from Bald after
[building the pinned fork](relr-rust-encode.md#checking-relr-with-the-aeneas-fork).
It extracts the Rust reader from `Bitmap` through `relatives` together
with the ELF header and directory readers and the RELR editor. It checks
both overflow modes and audits the resulting theorems and translated
entry points for extra axioms.
This path trusts the compiler, Charon, Aeneas and its standard library
models. It imports the shared codec and [size bounds](../verification/RelrDecodeBounds.lean)
without using the Python-generated decoder.

[RelrBits](../verification/aeneas/RelrBits.lean) relates the actual
trailing-zero operation to the first set bit. Each iteration shortens
the remaining expansion by one. [RelrCursor](../verification/aeneas/RelrCursor.lean)
checks little-endian conversion, literal resets, mutable cursor updates
and rejection. [RelrWords](../verification/aeneas/RelrWords.lean) and
[RelrTable](../verification/aeneas/RelrTable.lean) cover the slice
iterator, partial words, first entry and capacity calculation.

The [decoder theorems](../verification/aeneas/RelrDecode.lean) distinguish
two kinds of failure. Rust returns `None` for malformed input. Aeneas
also models a vector length error if a push would exceed `usize::MAX`.
For every byte slice, `decodeTotal` proves either agreement with
`readIncremental` or that length error with a worst-case output larger
than `usize::MAX`. When the peak fits, `decodeExact` rules out the length
error and `decodeSpec` gives the exact acceptance condition and sites.
`decodePeakAttained` constructs a slice reaching the bound.
`decodeBudget` shows the 64-bit budget above suffices. Actual memory
availability remains an assumption.

[decodePublished](../verification/aeneas/RelrReopen.lean) runs the
extracted decoder on the exact section of a successful little-endian
ELF64 publication, with the same vector bound. If each exclusive end
fits, it returns the sorted distinct input sites. Otherwise it returns
`None`. For example, a literal near the address limit can fit while a
following padding word pushes the cursor past the limit.

[RelrLookup](../verification/aeneas/RelrLookup.lean) proves that the
reader takes the first `DT_RELR` and `DT_RELRSZ` rows and keeps their
row offsets. It maps the first byte through the first matching
`PT_LOAD` and checks the whole requested span against the file.
Each load segment must satisfy `offset + filesz ≤ 2^64`.

[tableLookup](../verification/aeneas/RelrImage.lean) combines these
lookups with `decodeExact`. Missing either tag means no table. An
unmapped address, invalid span or rejected payload produces the
malformed-table error. The vector bound applies only to a payload
that reaches the decoder.

[relativeRecords](../verification/aeneas/RelrRelatives.lean) proves
that both absent and malformed tables yield an empty vector. For a
valid table, each readable site contributes its address, symbol zero,
the requested relocation kind and the signed little-endian addend.
The [iterator proof](../verification/aeneas/RelrCollect.lean) checks
that skipping unreadable sites preserves order and duplicates.

[RelrFields](../verification/aeneas/RelrFields.lean) and
[RelrHeaders](../verification/aeneas/RelrHeaders.lean) check the little-endian
field reads, program header offset and count, checked stride calculation
and collection of the 56-byte program headers.
[RelrDynamic](../verification/aeneas/RelrDynamic.lean) checks the loop over
complete 16-byte rows in the first `PT_DYNAMIC`, including termination at
the first null tag. [RelrColdRead](../verification/aeneas/RelrColdRead.lean)
connects these two Rust paths in Lean. The slices retain the production
`Image::deref` and the closures borrowing through it.

The harness lifts the relevant parts of `Elf::parse` and
`Image::parse_with_rewrites` into functions. It supplies reduced structs,
binds the header count to a local, and keeps only the dynamic scan's error
text. The cold reader assumes an accepted little-endian ELF64 file.
The mixed replay also checks the identity and section bounds described
below. Full ELF admission, symbol handling, architecture selection and
initialization of unrelated caches remain outside this proof.

## Editing the reopened table

[rewriteTable](../verification/aeneas/RelrEdit.lean) checks the Rust
`Table::rewrite` loop with any total address lookup and removal predicate.
[The loop proof](../verification/aeneas/RelrEditLoop.lean) compares the
result against `predict`, which starts with the original queue and
specifies both refusals directly. In particular, even if a late record
cannot be mapped, Rust's `truncate` restores the exact preexisting writes.

* Keep old sites unless removed. A new record is packed exactly when
  its kind matches, its symbol is zero and its address is even. Other
  records survive in input order. Each packed record queues its signed
  addend in little-endian order, including repeated sites.
* [Finish](../verification/aeneas/RelrEditFinish.lean) uses the same
  extracted encoder as the full link. It sorts and deduplicates sites.
  Insufficient room restores the original queue. Otherwise the editor
  appends the address and byte count at the two tag value slots, then
  the encoded table. An empty table still updates both tags.
* [restartEdit](../verification/aeneas/RelrEditRestart.lean) starts from
  file bytes under the reader conditions below. It proves that the old
  sites are even. The tag additions must fit, and the number of old sites
  plus incoming records times eight must fit both `usize` and `u64`.
  The queue needs room for at most one write per input record and three
  publication writes. These conservative arithmetic bounds allow either
  outcome of the actual capacity and mapping checks.

[rewriteFile](../verification/aeneas/RelrRewrite.lean) checks the outer
`rewrite` body. It instantiates the address callback with the extracted
[lookup](../verification/aeneas/RelrEditOffset.lean). Existing load segments
take priority, then the patch's code, rodata and data reservations, whose
file ends must be representable. The result includes the updated RELR
extent, residual rows, error message on failure and entire byte queue.
When the table is absent, [withoutTable](../verification/aeneas/RelrEditAbsent.lean)
rejects exactly when packing was requested and a row is eligible. A
malformed table propagates the reader error. Both errors leave the input
state and queue alone.

The final specification uses `History.targets` and `History.publish`
from [RelrHistory](../verification/RelrHistory.lean). The lemma `historyEq`
relates the loop to filtering the entire input and publishing once. This
lets Lean check that duplicate sites appear just once in the table while
every corresponding addend is queued in input order.

The harness keeps just the four relevant reservations in `State` and
the byte queue in `Writes`. It lifts the private edit module into its
parent scope. Production `rewrite` borrows a generic removal predicate
and forwards it to `Table::rewrite`. The fork models calling through
that reference. Extraction keeps the production signature and the
proof requires the predicate to return its specified result on every
address. No dynamic dispatch is needed for the production closures.

## Repeated RELR edits

[replayEdits](../verification/aeneas/RelrReplay.lean) compares two runs
over any finite list of admissible requests. One reopens the current
bytes and calls the extracted Rust editor each time. The other uses the
reader specification and the history model's publication rule. Lean
proves equality of every report, the final bytes and the reservations.
Each refusal preserves the file and reservations for the next attempt.
A later table can be missing or malformed.

On success both runs apply the complete queue, including the supplied
prefix, in order with [Store.queue](../verification/RelrStoreCore.lean).
The initial file must satisfy the shared reader conditions and decoder
budget. Check the arithmetic bounds above against the forecast, and
require successful writes to fit the file and avoid the first 64 bytes
and the program header array. [preserved](../verification/aeneas/RelrSave.lean)
then proves the reader conditions survive all edits. No later file
needs an independent safety assumption.

## Mixed edits

[Mixed.replay](../verification/aeneas/RelrMixed.lean) compares two runs for
any finite history of admissible requests. Each step reads the current
RELR table and binds the patch to the section directory in the current
file. A queued change to a section header or name therefore affects the
next step. `Mixed.lookupEq` uses the extracted dynamic tag search to find
`DT_RELA`, `DT_RELASZ` and optional `DT_RELACOUNT`, then looks up the file
offset through the first matching load segment. The RELR editor returns
the records that still need RELA entries. The extracted caller tries a
sparse update only when there is neither an export rebuild nor a TLS
template. A final refusal preserves the old bytes and reservations.
Lean compares every attempt and the final state.

* [bypass and checkpoint](../verification/aeneas/RelrCaller.lean)
  check the Rust branch, queue length and `truncate` in `rela_dyn`.
  The extraction uses a callback for `in_place`. On the bypass path
  the callback need not succeed or even terminate. On the sparse path,
  [routeEq](../verification/aeneas/RelrMixed.lean) supplies the staged
  writes from the transfer and encoding proofs. Even when capacity runs
  out after staging, the whole-table writer starts with exactly the
  original RELR queue. The prior and tentative writes must fit in a Rust
  vector together.
* [sparseAdmission](../verification/aeneas/RelrSparseBounds.lean)
  checks the production extent macro. A missing count, mismatched
  address or size, invalid span, excessive relative count or more than
  4,096 nonrelative rows rules out an in-place update.
* [sparseTransfers](../verification/aeneas/RelrSparseFill.lean) checks
  the production `fill_relatives!` macro with a slice for old rows and
  a log for writes. Given the ascending indices of the removed rows and
  room for the index arithmetic, the three Rust loops produce exactly
  the [compaction plan](../verification/RelrSparsePlan.lean) in order.
  No donor lookup fails. The proof establishes that the indices are
  strictly increasing, as required by the trusted `usize` binary search.
  The first two loops use `for` because Aeneas cannot yet translate
  `for_each` borrowing a writer that already holds a mutable borrow.
* [sparseWrites](../verification/aeneas/RelrSparseWrite.lean) uses that
  log with the extracted arithmetic, encoder and capacity check.
  Success updates size and count only among the directory tags.
  [sparseResult](../verification/aeneas/RelrSparseResult.lean) reads
  the queue back from the byte store. For an initially partitioned
  table that fits, with the two tag fields outside the new data, the
  relative prefix is a permutation of the rebuilt prefix. The remaining
  rows have identical bytes in identical order.
* [rowTestEq](../verification/aeneas/RelrRetell.lean) checks the Rust
  predicates for replaced addresses, withdrawn imports and unread TLS
  slots. It uses the resolved section index from the same dynamic symbol
  table as the export rebuild. After TLS edits and new rows,
  [keepSymbolEq](../verification/aeneas/RelrCaller.lean) checks the
  removed-export test. An out-of-range index survives that filter and
  causes renumbering to fail.
* [symbolEq and payloadEq](../verification/aeneas/RelrChanges.lean)
  check the Rust symbol lookup and TLS refill functions. This includes
  the RISC-V wrapping bias, x86-64 module pairs and AArch64 descriptors.
* [Refills.buildEq](../verification/aeneas/RelrRefills.lean) derives
  the TLS edits from ordered access requests and the old pair and offset
  slots. The extracted Rust chooses a cached slot, rejects conflicting
  access kinds, takes the next old slot or requests 16 or 8 bytes.
  A module request and a variable at offset zero have distinct keys.
  The extracted release loop appends removals for the unused suffix
  of each old slot list. Lean models the binding maps, inserts, allocator
  calls and iteration over requests. A rejected request or allocation
  aborts the modeled rebuild.
* [localEditEq](../verification/aeneas/RelrSlot.lean) checks the Rust
  decision for each TLS slot. Creation appends the refill rows. Removal
  deletes every matching local row and fails if there are none. An update
  with a relocation changes only the first match. If it finds none,
  [slotEq and retellEq](../verification/aeneas/RelrRetell.lean) check the
  fallback to the first matching `.rela.plt` row, including the Rust addend
  address calculation and failure when that row is missing. The proof
  assumes space for at most one new row per slot and a bound on the
  second word of a pair. Replay derives the PLT bounds from the file.
* [Directory.readEq](../verification/aeneas/RelrDirectory.lean) reads
  the section table offset, count and section-name index. It handles
  extended numbering through the first section's size and link.
  Extraction projects `Section::from_record` onto name, type, file
  offset, size and link, using the ELF little-endian field readers.
  Lean models ordered iteration over the admitted 64-byte records.
* [Directory.locateEq](../verification/aeneas/RelrSectionLookup.lean)
  uses the first `SHT_DYNSYM` and its `sh_link` for the symbol and
  string tables. It selects the first `SHT_SYMTAB_SHNDX` by type and
  the first `.gnu.hash` and `.rela.plt` by name. An unreadable first
  match prevents reuse of later duplicates. Rust supplies the type
  searches, span and string readers. Lean models the link lookup and
  name traversal. `SHT_NOBITS` yields an empty slice. A missing GNU hash
  table can support an empty export list, while an unreadable one blocks
  a rebuild.
* [Directory.pltEq](../verification/aeneas/RelrSectionLookup.lean)
  follows the TLS caller's `unwrap_or_default`. A missing header gives
  no table. An unreadable section keeps its file offset and has no rows.
  [Mixed.pltRows and pltRoom](../verification/aeneas/RelrMixed.lean)
  show that each complete 24-byte record in the slice agrees with the
  record at its absolute file offset and that the addend address fits.
  The scan ignores a partial trailing record. A queued change to a
  section header or its name affects lookup on the next edit.
* [Dynsym.readEq and atEq](../verification/aeneas/RelrSymbol.lean)
  check Rust's `Symbol::read` and the read closure in `Elf::symbols`.
  Each complete 24-byte ELF64 row yields the name offset, `st_info`,
  `st_other`, section index, value and size. For `SHN_XINDEX`
  the closure reads the 32-bit word at the same symbol index in the
  extended table. A missing or truncated word fails the whole read.
* [Dynsym.tableEq and indexEq](../verification/aeneas/RelrDynsym.lean)
  use Rust's count, which ignores a partial final row. Lean models
  ordered collection and failure propagation for the sequential and
  parallel paths. Rust's parallel iteration and atomic flag are outside
  the proof. On success each index refers to the original row and
  keeps the raw name offset used by GNU hash lookup. An export rebuild
  requires a readable table. The relocation filter uses an empty list
  if the table is missing or unreadable.
* [Names.readEq](../verification/aeneas/RelrNames.lean) checks the
  production `string` function on any dynamic string table and 32-bit
  offset. It returns bytes up to the first NUL, including an empty name
  when the first byte is NUL. An invalid offset or missing terminator
  returns no name. Extraction models `memchr` by a fresh slice iterator's
  first matching position. The 32-bit offset fits both supported pointer
  widths.
* [Names.hashEq](../verification/aeneas/RelrGnuHash.lean) proves that
  Rust's `gnu_hash` computes the GNU hash for every byte slice. Starting
  at 5381, each byte multiplies the accumulator by 33 and adds the byte
  modulo 2³². The proof covers both the four-byte loop and the tail,
  including the bounds on the intermediate products in checked builds.
* [Gnu.shapeEq](../verification/aeneas/RelrHashTable.lean) checks the
  extracted `Shape::read` on arbitrary section bytes. It requires a
  `usize` wide enough for the largest ELF64 bloom filter. A missing
  section and a malformed header have distinct outcomes.
* [Gnu.storedEq](../verification/aeneas/RelrStored.lean) reconstructs
  hashes from the bucket heads and chain words. Rust supplies the byte
  reads, two candidate hashes, bucket predicate, cursor update and
  coverage check. Lean models the loops, indexing and vector updates.
  `recoverOriginal` proves that for at least two buckets the correct
  bucket and upper 31 bits determine the original hash. This result
  assumes those bits and the bucket are correct for the name.
* [Gnu.lookupEq](../verification/aeneas/RelrHashWalk.lean) checks the
  extracted name search loop. Lean computes the bucket and chain offsets
  and looks up symbol rows. The callbacks use the Rust word and string
  readers. A second match or unreadable chain or symbol requests a scan.
  An invalid name offset fails the name comparison.
  [Gnu.cacheEq](../verification/aeneas/RelrHashCache.lean) models `told`
  for retired names and added definitions. Any scan request discards
  the whole cache. A miss leaves it usable. The extraction script checks
  the source bindings for the modeled offsets and queries.
* [Candidates.buildEq](../verification/aeneas/RelrCandidates.lean)
  constructs the inputs to import selection and export ordering.
  Extraction keeps the Rust conditions for retaining an old definition
  and adding a new one. Lean models the symbol and definition loops,
  name-set membership, cache lookup and candidate insertion. A cached
  hash with no retired definition bypasses the name test. For an
  uncached export, the old name is recorded even if that export goes.
  A new definition is inserted at most once and takes the first matching
  position in the patch's numbered names. The projection checks the
  source bindings for the cache, name lookup and entry fields. It omits
  symbol payload changes and new string offsets.
* [Selection.buildEq](../verification/aeneas/RelrSelection.lean) derives
  the surviving and withdrawn import indices and orders export candidates
  before renumbering. Extraction turns the import branch of Rust
  `rewrite` into one decision per symbol. A canonical PLT entry in the
  hashed region counts as an export. Symbol zero stays even if its name
  is withdrawn. A malformed import name or an import among exports fails
  the scan. Lean models iteration and proves the surviving indices are
  in bounds. The proof checks the Rust sort key `hash % buckets` for
  nonzero bucket counts. The [stable sort contract](../verification/aeneas/RelrOrderingStd.lean)
  preserves candidate order within each bucket. Mixed replay assumes a
  successful scan, a matching hash header or no hashed exports, and
  representable table sizes.
* [Indices.buildEq](../verification/aeneas/RelrIndex.lean) checks the
  Rust loops that build the renumbering map. They number surviving
  imports, append new import indices and map both old symbols and
  newly numbered names to their final export positions. Unmapped
  entries retain `GONE`. The candidate proof shows that old symbol and
  numbered-name positions remain in bounds through insertion and sorting.
  Assigned numbers must be below `GONE` and table lengths must fit `usize`.
  Extraction keeps each candidate’s hash and two source positions.
  [rebuildEq](../verification/aeneas/RelrRetell.lean) uses the result
  to filter and renumber rows after TLS edits. The [library contracts](../verification/aeneas/RelrPlanStd.lean)
  cover vector extension and retention, slice head lookup and position
  search from the start of a slice. The proofs check callback purity.
* [orderedRows](../verification/aeneas/RelrOrder.lean) checks the Rust
  sort key and split predicate. The [library contracts](../verification/aeneas/RelrOrderingStd.lean)
  assume stable Boolean sorting and partition search on a partitioned
  slice. The proof checks both callbacks are total and preserve their
  captured state, and proves the exact order in each group.
* [encodeRow](../verification/aeneas/RelrWire.lean) checks the 24-byte
  ELF64 encoding. Extraction specializes the generic little-endian stores
  to unsigned and signed 64-bit words. `Mixed.readEncoded` proves that
  reading the stored bytes recovers every field.
* [residualWrites](../verification/aeneas/RelrResidual.lean) uses the
  extracted ordering, encoder and capacity check. Lean assembles the
  write queue and the values for address, size and optional relative count.
* [elfIdentity](../verification/aeneas/RelrIdentity.lean) covers every
  input length. [sectionBounds](../verification/aeneas/RelrSections.lean)
  composes the extracted field and array checks for a complete header,
  including extended counts in section zero. Mixed replay requires a
  valid section extent at each step.
* [mappedStore](../verification/aeneas/RelrMapped.lean) checks a sequential
  execution against the byte-level queue, including overlapping writes.
  Each operation calls the extracted Rust bounds check. A slice replacement
  models the unsafe copy. Rust checks complete ranges before dispatch, then
  checks each piece at the copy. The parallel scheduler, pointer operations
  and file I/O remain outside Aeneas.

Each step assumes an existing mapped RELA table with address and size
tags, valid arithmetic bounds and admissible committed writes. The caller
supplies the reservation, machine and relocation kind, membership predicates,
TLS requests, old slots and allocator results. For a symbol rebuild it
also supplies the patch's name lists and new import count. Replay locates
the PLT relocations, dynamic symbols, linked strings, extended indices and
GNU hash table in the current file. It decodes the symbols and computes
the stored hashes, retired names by index and existing-name lookups. Admissibility
requires a successful plan for each requested rebuild using those bytes.
Deciding whether a rebuild is required, writing the symbol sections, handling
missing RELA destinations and the unsafe row load remain outside this
proof. Lean models the collection of holes and
arrivals, iteration over whole-table filters and TLS requests, the PLT
scan, tag setters and queue assembly.
The [older pipeline](relr-pipeline.md) still checks the Rust caller's
publication sequence and sparse iterator graph. The [Rust replay
test](../crates/bald-elf-replace-tables/src/replay.rs) compares the
complete mapped file with sequential writes after every transition.

## Connecting the two Lean versions

[RelrReaderSpec](../verification/RelrReaderSpec.lean) defines a table
result from the file length and byte function. Its successful result
contains both row offsets and the ordered sites. Both toolchains also compile
the same compaction, scatter and byte-store proofs. The Aeneas script
updates the names of the mapping lemma and list flat-map operations in
temporary copies for Lean 4.36.

* Under Lean 4.36, [RelrReaderBytes](../verification/aeneas/RelrReaderBytes.lean)
  and [RelrReaderTags](../verification/aeneas/RelrReaderTags.lean) relate
  Rust's bounded integers, segment lookup and tag selection to that contract.
  [restartTable and restartRecords](../verification/aeneas/RelrRestart.lean)
  check the extracted table and records on the reopened file.
  [checkpointTable](../verification/aeneas/RelrCheckpoint.lean) needs only
  the shared `Safe` conditions and `peak (fileLength / 8) ≤ usize::MAX`.
  This conservative budget can be weakened to the actual payload bound
  when using `restartTable` directly.
* Under Lean 4.12, [ReaderAfter](../verification/RelrRustDecodeRestart.lean)
  proves that the final file satisfies `Safe` and that passing the shared
  table result to the existing edit code gives the forecast for every
  next patch. [Continuations](../verification/RelrPipeline.lean) and
  [Cold.Post](../verification/RelrCold.lean) carry this result for the
  same final file as the existing MIR proof, including adaptive updates.

Run both proof scripts to check both sides. Each Lean kernel checks its
own theorem. The connection relies on the shared definitions having the
same meaning in both versions. The old reader remains in the historical
simulation and gives an independent comparison.

## Reading physical records

[`RustImage.image_exact`](../verification/RelrRustDecodeImage.lean)
checks the generated image helpers under the load-map conditions.
Each complete dynamic row contributes its own starting offset, tag and
value until the first null. Duplicate keys select the earliest row.
The logical directory uses **value** offsets, eight bytes beyond the
row offsets returned by Rust. The writer adds those eight bytes back.
A second distinction is that Rust translates the first byte of a word
and checks the remaining bytes against file size. It does not check
the entire extent against the same load segment. The stronger proof
of mapped reads uses certified whole ranges.

[`RustTables.inspect_exact` and `relatives_exact`](../verification/RelrRustDecodeTables.lean)
characterize both reader interfaces given the directory and translation
contracts, including malformed input. Missing either key makes the table
absent. A bad range or failed decode makes it malformed. The public
record iterator returns an empty list in both cases. For a valid table
it filters individual unavailable addends and preserves the order and
multiplicity of all other records. `signed_bits` establishes that
interpreting each 64-bit word as signed preserves all of its bits.
On a valid, covered, readable checkpoint no site is lost.

[`RustImage.restore_exact` and `restored_records`](../verification/RelrRustDecodeRestore.lean)
connect these interfaces to a real ELF byte array. The first requires
the ELF64 [parser](../verification/RelrElf.lean) to accept. The second
also requires the strict packed-file audit and recovers the signed
records requested by its field manifest. Both use a file size plus
16 below 2⁶⁴ to justify the scan's final checked addition. This holds
for Rust slices on the target. The checks are for the relative-only
little-endian x86-64 fixture format described in the
[file proof](relr-files.md).

## Python translation trust boundary and reproduction

The kernel checks the generated Lean programs. The Python translations,
the pinned compiler's textual MIR format and its correspondence to
executed Rust remain trusted. The compiler runs in the development
profile with overflow assertions. Optimizer and machine-code
correctness, allocation, unwinding and the standard library contracts
for slices, byte conversion, iterators, options, results and vectors
are outside the proof. The header loop and the connection between
individual helpers are Lean adapters. They consume the file again
using ELF64 offsets and strides. They do not translate all of
`Elf::parse` or `Image::parse_with_rewrites`, including symbol and
architecture handling. The 64-bit host assumption and the size
hypotheses matter for the arithmetic assertions.

From the repository root run `scripts/check-relr-proof.sh` with the pinned
compiler and Lean 4.12.0. To check just this translation boundary each
of the following commands builds its own MIR.

```sh
python3 verification/relr_decode_mir.py --check --mutations
python3 verification/relr_decode_tables.py --check --mutations
python3 verification/relr_decode_image.py --check --mutations
```

The integrated script shares compiler output between checks. To inspect
an intentional Rust change, use the affected translator's `--write` mode,
review the generated Lean diff and rerun the kernel checks. An unknown
control-flow shape requires a reviewed translation rule first.
