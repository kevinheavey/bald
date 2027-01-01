# Zstd translation and decoder checks

See the [compression handoff](rattle-compression.md) for reproduction
commands, native imports, automatic translation of the reader, and
timings. Each batch has its own recorded revision and scope. Counts
increase as new cases are added. A successful strict check covers the
claims supplied in that build, with the listed preconditions. The
Cargo, staged and raw runs are runtime evidence.

## Native decoding and fallback

### Native Zstd selection, bounds and progress

`4053233e44` adds [the native audit](../scripts/rattle/translator/audit/zstd_native.py)
and [strict flow contracts](../scripts/rattle/translator/audit/zstd_native/flow/lib.rt.in).
The checks bind to the original input reader and preserve its order of
tests. The checked program has no codec linked. It takes the native
outcomes, including absolute input and output cursors, as data. It checks
the 4 GiB limit, 4 KiB bulk and 128 KiB streaming thresholds, the 8:1
gate, exact-size acceptance, the maximum window log of 23, the reserve
target, progress on either cursor, and the fallback selection including
the 4 MiB gate. There are 27 rejected mutations. The 30,359 probes
covered 8,496 over-limit and 1,828 empty requests. Other choices were
701 native, 3,458 direct and 15,876 streaming Rust decodes.

For the runtime comparison, 484 requests exercised direct calls to the
private native paths, both with and without an observation of the
individual native returns. This bypasses the public ceiling for a test
with a claim of 4,294,967,297 bytes. Only 524,288 bytes had to be
reserved for a short decode of 262,151 bytes. For 131,072 bytes, 16,383
source bytes select streaming while 16,384 select bulk. One growth
sequence for 524,289 bytes was 131,072, 262,144, 524,288, 524,289.
The corpus includes the accepted window limit and error −16 just above it.

Across 1,977 native calls, the independent libzstd replay matched
164,491,870 initialized bytes including errors. There were 51 declines,
43 bulk attempts (24 exact), and 390 streaming attempts (101 accepted,
31 short, 108 errors, 150 stalls). There were 885 reserves, 957 calls
moving just the input, six moving just the output and 508 consuming input
with a full destination. The 120 errors included codes −16 (11), −22 (96)
and −10 (13). Thirteen GDB traces checked DCtx creation and release,
initialization, setting window parameter 100 to 23, bulk calls, actual
capacities and both positions. These results concern the native codec
and unproved callers. The independent theorem concerns the decision
taken for a given trace.

### What happens after native Zstd declines

Commit `7c5b74e5f5` checks the retries. The public decoder, a separately
observed copy of the same functions, and the DWARF validator all run in
the release comparison. The observed reader records the native attempts,
direct destination even on error, decoder construction, each offered and
returned length, remaining input and accumulated output. An independent
replay checks that observing these operations preserves public outcomes.
GDB checks 24 pairs of paths, including the actual C calls on one side
and both instantiations of the Rust decoder on the other.

The strict executable links the projected, checked ruzstd reader. It
takes native results as arguments and runs the proved routing rules.
The additional total functions check frame and skip decisions, remaining
output plus one, read sizes and an entire trace against the original
header bytes. An accepted trace has consumed every byte, produced the
exact length and used all its rows. A successful step must advance
input. These contracts quantify over arbitrary rows. They cannot certify
the supplied external decoder results. The trace also cannot attest to
a foreign library's resource allocation. The application and validator
select the same ruzstd source and features. The release graphs differ in
the other algorithms enabled in twox-hash. The replay binds the actual
XXH64 source on both graphs.

The 789 comparisons include 361 readers, 361 observed readers and 67
validator calls. The native path accepted five. Eleven attempts used
direct decode (six exact, one short and four errors) and 338 went
straight to streaming. Replay covered 588 frames, 102 skippable frames,
2,920 reads, 19 cut skips, 126 initialization failures and 43 read
failures, 42 with a retained prefix. Of 38 size errors, two preceded
input exhaustion. The comparison checked 60,454,946 retained bytes and
all diagnostics twice. The validator accepted ten and rejected 57. The
strict client also matched 28,536 transition proposals and 3,420 read
size proposals. All 27 targeted mutations failed their own proofs.

The following one-CPU measurements use six trials of twelve 4 MiB reads.
Each entry is median MiB/s of declared output and maximum peak KiB.
The first and third rows include a failed native checksum and a successful
Rust retry. They document a difference in the decoders' policies. The
public path preserves that behavior. All three callers can invoke libzstd.

| Workload | Cargo | Projected Rust | Unproved Rattle |
| --- | ---: | ---: | ---: |
| 524,287 bytes, bad checksum, below the direct retry threshold | 439.94 / 22,928 | 438.97 / 22,860 | 1,009.34 / 22,892 |
| 4,194,414-byte stream, accepted bulk | 3,268.87 / 10,256 | 3,422.45 / 10,244 | 3,236.79 / 11,928 |
| Same size, corrupt checksum | 1,290.32 / 17,936 | 1,273.44 / 17,932 | 1,264.95 / 19,704 |

## Indexed storage and full frames

* `audit/content_sum.py`, `b46db07c82`. The validator's exact twox-hash
  2.1.4 XXH64 feature set, standard test target and ten upstream tests
  check in the strict program. A total contract for the 32-byte load
  proves the four little-endian words and rejects swapped lanes. The proof covers
  that load. Other XXH64 arithmetic relies on the runtime comparisons. A private rebind of the
  generated ruzstd dependency removes ten hash-related proof failures.
* `audit/ruzstd_history.py`, `8bfdff888a`. Twelve total functions in an
  indexed projection of preallocated raw ring storage. The proof covers
  exact 16-byte overshoot (including zero-length requests), overlap,
  repeat-in-chunks, dictionary boundaries, exact errors and state after
  rejection. The dictionary-only path preserves the original counter
  behavior. Preconditions include positive distance, a spare ring slot
  and no u64 total-count overflow. The two Rust versions, raw Rattle and
  strict Rattle agreed twice with a byte model on 69,049 cases. There
  were 67,012 successes, 1,197 too-distant and 840 short-dictionary
  requests, 600,915 overlapping operations and 2,158 zero-byte
  operations copying a full chunk. Nine mutations rejected.

* `audit/ruzstd_frames.py`, `92a39fa542`. Stock Rattle accepted the
  full projected ruzstd 0.8.3 package, public frame consumer, the
  validator's exact Zstd function and the upstream test harness. The
  release features are `default,hash,std`. Use the validator probe for
  its XXH64-only twox-hash 2.1.4 configuration. The broader linker
  hash unit still needs CPU detection and has different proofs. In a
  private copy, an initialized Vec uses the original logical cap,
  growth policy and spare sentinel. Byte offsets replace pointer
  arithmetic. No frame or block algorithm is changed. The loaded
  16-byte copy path survives code generation. The same 12 history
  contracts now apply inside the complete decoder. Conditional
  termination, no panic and exact postconditions hold on their
  specified domains, including sufficient spare space for the match
  proofs. These obligations do not establish that every caller is
  always in that domain, that the allocator succeeds or that all
  streams decode correctly. Mutating the zero-byte copy or the error's
  reported dictionary length fails the relevant property in both
  the library and its test configuration.
  Only the test target needs the zstd 0.13.3 development crate. A
  separate Rust process links the library from Cargo's upstream test
  lock. Two encodes and 208 decodes per run matched the Rust control
  byte for byte, including the requests to this process. Rattle and
  Cargo reported the same 61 passes and one failure in release. The
  expected panic in `catches_dirty_upper_bits` relies on debug assertions.
  The upstream lock selects twox-hash 2.1.2. The strict guest, including
  its tests, uses 2.1.4. No zstd library is linked into the frame client.
  Across 264 incremental sessions, 4,398 calls covered 726 checksum-only
  retries and 420 window drains. All 33,350,046 bytes of the state and
  output record matched the native block-length and prefix-hash model.
  In 528 calls that offered zero through three checksum bytes after
  the last block, `decode_from_to` reported four bytes consumed without
  advancing its byte counter. The harness records both values. The
  direct `decode_all` client compared 490 cases, 380 rejections and
  54 successes with a final checksum mismatch. All 987 calls to the
  validator (743 rejections) included comparisons of every destination
  byte. GDB saw 199 packed ring copy calls and two growth calls per
  repeated frame. The first corrupt trailer prevented a second frame,
  and a cut trailer stopped before the first checksum write.

## Methods inside the checked decoder

### Reverse Zstd fields

`audit/ruzstd_bits.py` in `48fe5c8373` checks the eight original
methods from ruzstd 0.8.3. Removing the ghost annotations recovers the
original module byte for byte. The full decoder keeps the same module
path, methods, inlining directives, feature choices and test. The
standalone Rust comparison uses the dependency-free module with private
state access. Its Rattle binary passed strict verification. The methods
establish conditional termination, no panics in the specified domains,
cursor advance, cached little-endian window including partial refills,
zero padding, exact fields from the high end of the bit string and the
signed number of bits remaining. Preconditions include valid reader
state, sufficient counter headroom and widths at most 56. The unchecked
peeks and consume also require the requested bits to be in the window.

The separate total loop proves the field values after any number of
triples within its bounds, including sums above 56. It takes fewer
than 2⁶⁰ input bytes and up to 2⁴⁰ widths, grouped by three, with equally
many output slots. No claim is made that every real caller meets its
preconditions. Original Rust and strict Rattle matched a separate bit
string model twice on 4,799 cases, 303,258 operations and 95,905 triples.
The test compared private state after each operation. GDB saw exactly
133 refills in the focused run. The proof rejected 32 changes, including
misaligned loads, different field order, skipped output writes and a
shifted branch boundary. Strict digest
`dd6f1dd59db0bddeae4c107de633e187b980a7a2fce1516000df0efff05338ec`,
response `3109b5a5734a61a483ee81f50979056a921280611f3dc4bf7e0aff8371187622`.

The full `audit/ruzstd_frames.py` comparison in this revision includes
the same conditional proofs. Cargo, staged Rust, projected Rust, raw
Rattle and strict Rattle also matched twice on ten new entropy and
error cases and two 133,149-byte streams with a 64 MiB history. The
last sequence has a 26-bit offset, 16-bit match length and either 14
or 15 literal length bits. The match points inside a nonconstant raw
block before the intervening RLE blocks. Independent libzstd and
libxxhash validated the fixtures. GDB saw the unsigned comparison
dispatch 0 and 56 bits to the packed path and 57 to three reads. The
uncompressed lengths were 67,191,477 and 67,207,861 bytes. Return
addresses for 425 other live refills led to 264 literal reads, 160
sequence reads and one Huffman weights read across two frames. Both
existing history mutations were still rejected.

### Forward Zstd fields

`audit/ruzstd_forward.py` in `b324228083` attaches contracts to the original
five forward reader methods, selecting the already active std error impl.
For a cursor in range and a bit length representable by usize, a read at
position i of width n takes bits i through i+n−1 of the little-endian input.
The proof joins an initial fragment, aligned bytes and a final fragment.
It covers the exact error fields, width priority over a short source,
unchanged cursor on errors and successful rewind positions. A zero-width
read with no byte left can panic. So can a return past the beginning.
Six separate processes per implementation checked these cases. Rust aborted
with the index and length on a bounds panic. Rattle raised SIGILL with the
shorter bounds text. Both reported the same excessive rewind message.

The standalone strict verdict was
`b9c3d25013061de95edae5e14510f1e106ae462fa2e9beb857d5954a3c976580`.
Twenty-five wrong edits each failed at their required obligations.
All 421 sessions matched both times. Of 56,391 operations, 31,285 read a
field, 17,686 returned bits, 5,558 ran short and 1,862 exceeded the width.
There were 332 unaligned 64-bit reads and 52 aligned ones. The frame trace
saw 52 direct calls from the four FSE table builds, with 26 one-bit
rewinds visible between calls. Four reads had other callers. Inlined
two-bit skip reads can leave gaps in the observed positions.

The complete frame verdict in this run was
`0437da0b028b5a6fac44683a884b865dad8f1690f54ecff73afea0c081a0cc76`.
The full five-client comparison repeated all frame, sequence and validation
cases from the reverse reader audit. Both history controls were rejected.
The 62 tests repeated the original one release-mode failure, with 208
matching Rust zstd decode and two encode calls in the dev dependency.

### Finite State Entropy (FSE)

`audit/ruzstd_fse.py` checks the selected ruzstd source with std error
branches and the original forward and reverse readers. It exposes the
private modules to the standalone test client. The full build retains their
visibility. Neither enables `fuzz_exports`.

At `0ed3c8b5f6` the ten attached contracts cover both constructors,
reset and reinitialization, symbol lookup, initialization and transitions,
highest set bit, next position and baseline calculation. For table size N
a power of two from 32 through 512, frequency f in 1..N and zero-based
rank r below f, the width w is log₂ N − floor(log₂(f+r)). The proof gives
baseline + N = (f+r) × 2^w and baseline + 2^w ≤ N. The spread step is
(p + N/2 + N/8 + 3) mod N. With an initialized table of the specified size
and a valid reverse window, initialization picks the state at the first
field. An uninitialized table returns TableIsUninitialized and leaves both
state and bits unchanged. A transition from a bounded entry consumes its
width and indexes the sum of its baseline and the decoded field. Both
proofs require space for up to 64 more padding bits. Allocation-sensitive
constructor and reinitialization results describe normal returns.

The independent table and bit model checked 8,338 requests twice.
The 3,004 successful builds gave 878,816 entries and 93,633 states.
Of 5,334 errors, 4,561 ran short. A header for [1, 30, −1] can report a
two-byte length while needing bit 17 as lookahead. With only two bytes the
error requests two bits with one remaining, leaving [1, 30]. A failed
rebuild can retain the old decode table while changing probabilities.
The focused trace saw 18 builds, five probability parses and five
reinitializations. Response SHA-256 was
`f5d05e1f9bf0092d9d35b6bcb52c7b4d580e3ff4b37f9775623f11cc85927416`.

The complete decoder traced four FSE descriptions in the checked frame.

|Stream|Input slice|Header bytes|Log limit|Maximum symbol|
|---|---:|---:|---:|---:|
|Huffman weights|679|3|6|255|
|Literal length|391|16|9|35|
|Offset|375|8|8|31|
|Match length|367|4|9|52|

`audit/ruzstd_fse_frames.py` adjusts enclosing lengths so each of 31
prefix cuts and 48 excessive logs reaches the intended inner parser.
It requires the full nested diagnostic, nine consumed bytes, zero complete
blocks, an untouched destination and the active checksum on an empty
prefix in the decode-all and validator clients.

The standalone executable and verdict had digest
`6d34fbfca3d71924f7c804995e0068eda12c725a72245fe9250d225bf2c3fc50`.
All 29 deliberately wrong edits failed at the specified obligations
in the library and its test build. The complete frame verdict was
`4b1db54c048c499296cd3831f43ce5e46d824f8549ea5c7d496d07a63af2d5aa`.
The five-client comparisons repeated the preceding frame cases and
the 79 new failures for each entry point. Both history faults were
rejected and the upstream harness repeated the known release failure.

#### Reading normalized counts

`a4f12b4e7f` attaches a proof to the actual `read_probabilities` and
the scoped conversion of GetBitsError to FSETableError. A nonempty
source sets the log to five plus its first four bits. The checked grammar
starts at bit four. With m equal to unassigned points plus one, the read
asks for b = floor(log₂ m) + 1 bits. If the low b−1 bits are below
2^b−1−m, the field uses b−1 bits and leaves the top bit for the next
operation. Otherwise the field uses all b bits and maps either the low
or high range. The count is one less than the decoded value. A zero
starts a run of two-bit groups, with each three requiring another group.
The proof follows the forward reader through the lookahead and the inner
loop, including strictly advancing bit positions on each iteration.

For a bit length fitting in usize and a log limit at most nine, the
parser is total and panic-free under the Rattle allocation model. On
success the probability list has this derivation, all values are at
least −1, magnitudes add up to the table size, and the consumed length
is the final cursor rounded up to bytes. The error branches specify
the unchanged log on empty input, excessive log, excessive symbol
count and the exact failing read with its prefix, request and remaining
bits. The previous table, symbol counters and symbol limit are unchanged
by the parse. The proof of this function ends before symbol placement.

The strict probability client produced
`e42bfcd0c42cd4bf44f10e0b1a9650e782797529ff393644d918f71ef23a0c32`.
Both builds rejected 46 deliberate faults. The two runs of 8,338
requests agreed with original Rust and the model. The full frame
client produced
`ca87dc6ac50fd452a52870c9760d69d804f8a5d710a0776e1a95915fc18b151d`
and repeated the five-way comparisons, the two negative controls and
the upstream release harness.

#### Building FSE lookup tables

`9b0dc9d138` completes the proof coverage of the 14 methods and free
functions in `fse/fse_decoder.rs`. This includes the three ways into
table construction, reinitialization, symbol iteration, and the actual
loop that skips positions reserved for rare symbols.

* For direct normalized probabilities the supported logs are 5 through
  9. Every count is at least −1 and the magnitudes sum to N = 2^log.
  The zero-log error preserves the old state. An excessive alphabet
  stores the supplied log and probabilities and leaves old counters and
  decode entries in place. For a wire description, a log limit at most
  nine and a bit length fitting in usize suffice. A failed initial four-bit read
  leaves the log at zero because the public method resets it first.
* The minus-one symbols are installed at high addresses in reverse
  order. Each takes the full log and has baseline zero. For the ordinary
  slots the permutation step is N/2 + N/8 + 3. Its inverses modulo N for
  32, 64, 128, 256 and 512 are 7, 3, 91, 11 and 363. The proof orders
  positions by multiplying by the inverse modulo N. A countdown to the
  return to zero decreases every time the inner loop skips a reserved
  position.
* An invariant over arbitrary weights on symbol numbers counts both
  the number of occupied slots and the occurrences of each symbol.
  A second invariant assigns the ordinal of each ordinary position
  to the correct interval of positive counts. This rules out a mere
  permutation with the right histogram and wrong order.
* The final pass visits physical slots in order. Its counters are the
  counts so far. For each ordinary symbol of frequency x and rank r
  starting at zero, the width is log − floor(log₂(x + r)), and the
  baseline plus N is (x + r) times two to that width. Both kinds of row
  meet the bounds needed by the next transition. The initial and next
  state contracts preserve the bounds when given such a table.

This does not assert safe direct construction from arbitrary invalid
probability arrays. The caller must establish the direct precondition.
The wire builder establishes normalization itself.

The full build with the spread proof produced strict client
`bc74ebba29d11cc27cfc8447c7263d3ae449ce8b56e8e1bc9cf8b30a12480fdd`
and upstream harness
`7c4f0c81bd3b660bc7e17e3f69cb4e9f7c4bad5559f15f3d5d3283fbbfc3bb88`.
Across five builds, 3,014 requests agreed twice. The 62 upstream tests
include the expected dirty-upper-bits failure and the interoperability
workload of 208 native decodes and two native encodes per pass.

### Interleaved Huffman weight limits

`f24674f2c8` builds real compressed literals from the distribution
[16, 16] with log five. Starting both states at 31 and reading one
bits keeps emitting ones. For the 257 case, starting the first
state at 29 emits one zero before joining 31. These bytes are written
independently, with a stop bit, then fed into the real frame parser,
the native decoder and the Bald reader.

The limit check occurs after two successful state updates. If either
update consumes padding past the high-to-low stream, the loop first
appends the opposite state's symbol and breaks. The following behavior
was observed with Cargo’s ruzstd 0.8.3. This checks compatibility
with that version. Zstd conformance is a separate question.

| Requested explicit count | ruzstd | Independent libzstd |
| --- | --- | --- |
| 252, 254, 255 | Accepts, implicit symbol is the count | Accepts |
| 253 | Rejects leftover 3 | Rejects |
| 256, 257 | Accepts, implicit symbol narrows to 0 or 1 | Rejects |
| 258, 259 | Rejects after 256 weights | Rejects |

The 96 frame and validation queries include both valid and deliberately
flipped checksums. They check the destination, guards, stored and computed
checksums, header and block counts, cursor, and exact nested failure.
When weight parsing fails the cursor is nine bytes and the destination
is untouched. The three larger versions select different paths. A
4 KiB frame goes through native bulk decompression. For 128 KiB the
short encoded length selects native streaming. For 4 MiB, 512 KiB
of stored bytes select native bulk and allow direct fallback when
native decoding fails. Size, ratio, the native calls and the direct
or streaming outcomes are checked separately.

The policy checks include these actual inputs. The fallback
run compared 840 requests and replayed 437 stream calls. The native
run compared 1,016 requests and replayed 2,006 calls. Their response
digests were
`6e228f11aaaa6e77614246ea8b8295b62119de23bbfdf1fe253613da2da39775`
and `413d3be77589da29ad53d010dd10cfa2e26a2918265fe08a7690ff32e14bc6ac`.
The native decoders were executed, and their observed results were used
to test the proved decision logic. Neither libzstd nor the captured
results are mathematical assumptions about the output of every decoder.

The five full clients agreed on all 3,110 requests twice. The 96
limit checks alone produced response
`f0e128c28ad48f14454ea28404bf5dde100c068e1552f015a0e5e0657bd92263`.
The checked full client was
`2c4d63646673fe9008d86f0f72dd748fec4b1daf05a49ae7a416a6a2cb096396`
and the upstream harness was
`0689aa62afb9d452db57f917933a0efdb327b0aa957c94bce465459d76c61cce`.

### Huffman descriptions and state updates

`7240fa2768` checks the upstream methods in
`ruzstd-0.8.3/src/huff0/huff0_decoder.rs`. The selected file and the
registry file have digest
`7f13a53fc1659bcca2e59d21531485be6c0f0642d7e4e3c3d03b0f791d35a1a0`.
The focused builds include the original readers, table builder, errors
and a read-only observer. The two crate roots have separate digest
checks because the generated crate root has a relocated documentation
include and a vector helper. Both supply the same verbosity macro.
The selected std branch is active inside that macro in the .rt copy.

* The direct interpretation covers an odd final nibble, high nibble
  first. On a short source, resizing preserves the old prefix and fills
  any extension with zeros. On the compressed path the real FSE header
  reader sees all trailing bytes. Its returned length is checked against
  the declared span before the first reverse bit read.
* The contracts check the end marker and the two interleaved FSE
  states, including which opposite state supplies the last weight.
  They cover both normal exits, zero-bit transitions, partial progress
  and the exact error for each failure path. The maximum explicit count
  on success is 257. The input bit count must fit in usize.
* The measure counts progress through the weight vector. The two FSE
  states may consume zero bits repeatedly. During this loop the table
  is borrowed through another field. The .rt projection names the
  disjoint weights borrow so that the measure can see its length.
  Seven uses in the loop region are checked. A second build uses the
  original field expressions with matching panic locations, without
  the new method contracts. The optimized executable and test harness
  must be byte-identical on the two builds. This is a code generation
  check on the measured targets.
* The decoder reads a window of m bits. With current state a, width n
  and next n-bit field d, its new state is (a × 2^n + d) modulo 2^m.
  The reader advances by n bits with the original low-end zero padding.
  Reinitialization copies rank indexes and leaves bit ranks empty.

For the runtime comparison the Python model rebuilds each table by
sorting code lengths and symbols independently of the rank cursors.
It extracts each window directly from the full integer. Original Rust
and both Rattle builds matched 6,474 cases twice, including 4,469 successful
tables, 2,005 errors and 2,119 warm starts. The 16,994,493-byte response
has digest
`373847a434f5c0b1df4aedec12aaeaa9d2deb83f2e26787ad39205a8b59af9af`.
There were 5,702,706 table entries, 114,356 observed states and 18,151
padded states. GDB recorded 34 weight reads, 30 table expansions,
10 reinitializations, 13 state traces, 42 forward reads and 98 reverse
refills on the small batch.

#### Canonical lookup tables

`84ecb4a352` extends the stock proofs through
`build_table_from_weights` and the public `build_decoder`. All
10 inherent methods and the free highest-bit helper have explicit
contracts. As elsewhere, a normal verdict on the harness does not
assert a functional specification of every Rust trait or helper.

For at most 257 explicit weights, the first pass rejects the first
weight above 11. A positive weight w costs 2^(w−1) slots and zero
costs none. If the sum S is zero, the actual error is MissingWeights.
Otherwise m is floor(log₂ S) + 1. The difference 2^m − S must be a
power of two. Its highest set bit gives the omitted weight.
The depth of each positive symbol is m+1−w. The last symbol and the
maximum depth are stored before MaxBitsTooHigh can be returned.
For each of the other three failures, the bits vector has been resized
and zeroed but the old maximum depth remains. The lookup table, rank
counts and indexes are unchanged on these internal failures.
The public method clears the lookup table **before** reading any weights.
The proof distinguishes a failed weight read from a successful read
followed by an invalid tree.

For valid inputs the code counts symbols at every depth, including
zero, and initializes the first slot of each positive depth to the
total number of slots for longer codes. The proof of the table-size
assertion uses the completed tree's exact slot sum. The cursor for a
depth d advances by 2^(m−d) for each earlier symbol at that depth.
The fill proofs establish the symbol number modulo 256 and code
length in every slot of each interval. Ranges do not overlap, every
slot is covered and no stale or placeholder entry survives. Every
returned width is positive and at most m, with m at most 11. Those
bounds are used for progress in the literal reader.

#### Literal headers and repeated use

`112a64670d` proves the constructor, block kind, header width and
`parse_from_header` of `blocks/literals_section.rs`. The first two
bits select the kind. Raw and RLE counts take 5, 12 or 20 bits.
Compressed and treeless pairs take 10, 14 or 18 bits each. The two
10-bit forms choose one or four streams. The parser requires that
eight times the source length fit in usize.

An empty source fails the first two-bit read with no state change.
A nonempty short header stores the new kind and keeps the earlier
sizes and stream count. Raw and RLE success clear compressed_size and
leave num_streams untouched. The focused client keeps both header and
Huffman scratch across calls, including calls after short headers.
The observer also compares complete target bytes and every table
entry on each decoding attempt.

The 927 sessions include 3,523 requests with 707 header errors, 492
successful decodes, 800 treeless attempts and 822 errors after partial
output. Original Rust and generated code agree twice on response
`a488751fd76bcabdf1026cbeef0a3a3f91f02891463c07f923e6b393d3fd1431`.
This includes 114 single-stream final overreads. The four-stream
loop reports a mismatch in the same situation. Instrumentation on
a smaller set recorded 14 parses, 33 forward reads, 11 calls to
decode_literals, nine entries into decompress_literals, five table
reads and 20 reverse refills.

#### Literal bytes and failures

`771aca96eb` adds contracts on both functions of
`decoding/literals_section_decoder.rs`. Raw extends the target by exactly
the declared prefix, consuming its length. RLE appends copies of the
first byte and consumes one byte, including for a count of zero. Both
preserve scratch. The append proof uses the stock iterator drain and
clone relations.

For compressed data, the theorem connects the actual table build
to the suffix inside the declared compressed size. Treeless reuses
the old table and starts at zero. The relation `LiteralCodes` begins
with the first stop bit, followed by a lookahead of table depth m.
An emitted byte is the current table row's symbol. For row width w
the next index is the low m bits of the old index shifted by w plus
the next w bits, with zero extension at the low end. The same cursor
gives a strictly decreasing distance to the end of the stream.

Three little-endian jump lengths partition the four streams. The
last takes the rest. `Joined` connects the four output prefixes and
requires the cursor to end exactly m bits beyond each physical
stream. One stream only requires reaching or crossing that point.
Successful length is the length of the whole destination including
any initial prefix. Consumption is exactly the declared byte count.

Errors include missing Options, reuse with zero depth, the underlying
table error and retained table state, short jumps, a jump beyond the
end, nine skipped bits, exact negative remaining-bit diagnostics
and the final count mismatch. A group failure can retain three
complete earlier groups and the partially decoded current group.

The caller supplies the complete raw or compressed prefix or the
first RLE byte. RLE growth must fit in usize. For entropy paths a
present compressed size is below 2^18, regenerated size below 2^20,
output prefix below 2^30 and a present stream count one or four.
Nonempty reused tables require legal row widths and the right size.
The proof assumes at least a 32-bit usize. It does not claim that
arbitrary scratch after a failed table build is safe for treeless
decoding. The frame caller propagates that error.

#### Literal reuse at frame boundaries

`34167a1206` places exactly packed codes in actual Zstd frames and
checks the frame API and validator separately. Each of 67 examples
runs with and without a preceding frame, with both checksum values
and in both APIs. Checks include cursor position, block count,
collectable data, both checksums, errors, guards and the destination
including the untouched suffix. A new frame cannot use the previous
frame's Huffman table. Reuse after an intervening block in the same
frame does work.

Two compatibility cases have different native results. A single
stream can finish a partially read final symbol with zeros. Four
streams can produce all the bytes in the first stream and none in
the remaining three. In both cases ruzstd accepts the frame and
libzstd rejects it even with the correct checksum. The native and
fallback audits also exercise these differences at 4,096 bytes,
128 KiB and 4 MiB.

The 536 responses use 275,336 bytes with digest
`b9f422c21a0a21774c02dc54840b1a6de0d2996323dcd91c6c283dabb591fe9b`.
All five programs agreed twice across 3,646 cases. The separate
62-test upstream comparison matched twice including the expected
dirty upper bits failure. The restored strict client and harness
from this run have digests
`af114f8ad77cdff6036c280c3d6b1bb2fcce9ba84c3ffdc05c39ac4dbb604015`
and `1d3c0be04b4ef8689678b06234f935392a0726657d63eaaa930ad4f7a3276a4a`.

### Sequence headers and length codes

`09ba43bc27` uses the actual sequence parser and decoder with both
readers, all three FSE tables, the three run-length fields and the
original update and copy operations. The header proof covers
the three count formats, exact header width and fields on both success
and truncation. A leading 255 requires four bytes before the count
is written. A medium count can be stored before the mode byte is
found. Both encodings of zero keep the previous mode. The two low
mode bits are ignored.

The literal and match code proofs cover every lookup in the original
match arms. The independent generator walks successive widths instead
of using those bases. The legal intervals are contiguous from 0
through 131,071 for literal lengths and 3 through 131,074 for matches.
GDB counted both packed exits at width 56 and both split exits at 57
and 63. The latter uses all 31 offset bits and both 16-bit lengths.

The 4,328 sessions include 6,897 requests, 1,137 successful decodes,
3,945 decoder errors, 641 short headers and 1,174 other header
parses. There are 225,556 sequence records, 258 copies of scratch
state, all 256 mode bytes and all extra-bit widths from zero through
63. The responses matched twice on 6,457,628 bytes with digest
`22940e5e978e7c578a0e966f85421aeebec1998b4fdc69646c77a3c92b684d77`.
The upstream harness includes the default table test and its 64
printed rows.

#### Both optimized sequence loops

`d51d09bdc1` proves the original bodies of `decode_sequences_with_rle`
and `decode_sequences_without_rle`. A column either uses a bounded
run-length value, has a zero log or has a nonzero log at most nine,
exactly two to that power rows, safe transitions and in-range symbols.
A reader over at most 128 KiB must start in its reverse window and on or before the end.
The sequence count must be positive and at most 98,047. The proof
requires at least a 32-bit usize.

The initial states come from LL, OF, ML. The next fields are OF,
ML, LL. The OF value includes an implicit leading one and fits in
u32 including the 31-bit case. A nonfinal iteration updates LL, ML,
OF. Each RLE column skips both its initial read and its updates. A
final iteration keeps every state. The trace relates each emitted
record to these exact row selections, fields and cursor advances.

An uninitialized active table can fail after earlier state reads and
before clearing the original vector. Insufficient data after a push
keeps the decoded sequence including its zero-extended fields. Extra
bits after the full count report the exact remaining count. Success
requires the requested count and an exact bit endpoint.

`578c2c58b0` adds twelve deliberate changes to the sequence loops.
The test changes one body at a time, even for fragments identical in
both. These cover swapped initialization and updates, the wrong
table or guard, field order, each emitted value and error details.

#### Updating the three sequence tables

`2f2f606549` checks the original `maybe_update_fse_tables`. It
requires that the source bit count fits in usize, the three symbol
limits are 35, 31 and 52, and the already active codes obey the
sequence loop bounds. Success preserves those bounds. LL, OF, ML
use successive suffixes and contribute exactly the lengths of
their descriptions, including zero bytes for predefined or repeat
and one byte for RLE. The custom table case gives the parsed
probability prefix, log, resulting FSE rows and byte rounding.
Predefined mode fixes all 36, 29 or 53 probabilities and the log.
Repeat keeps the entire table and RLE state.

The error relation covers a missing mode byte, a missing or oversized
RLE byte and nested FSE table errors. It identifies successful earlier
choices and unchanged later columns. In particular, an oversized RLE
byte uses the missing ML byte diagnostic even when LL or OF failed.

#### Selecting the reverse stream

`8cf62e645e` connects the table reader and both loops through the
original `decode_sequences`. Given a positive count at most 98,047,
at most 128 KiB, ready scratch tables and a target with at least
32-bit usize, its contract covers the endpoint of the consumed
table prefix, the exact padding and one-bit marker in the final byte,
the decoded sequence trace and the final bit endpoint. Invalid
padding reports nine skipped bits, keeps the original records and
preserves the new table choices. A table error, an initialization
failure and a later length mismatch each carry their own state.

`a4bcc9a326` adds eleven changes to the table reader and seven
to the marker and branch selection. The 47 sequence mutations now
cover the header, both loops, both length lookups and the caller.
For example, the offset RLE branch actually reports
`MissingByteForRleMlTable` for an excessive code. Reporting the
corresponding offset error in its place has to break the proof.

#### Sequence execution and retained state

`ce3ee5e0c3` checks the actual `execute_sequences` and
`do_offset_history` in the validator's release closure. The raw,
staged and indexed controls all use Cargo's release flags. The first
two link the selected XXH64 library and the last uses the same
indexed hash projection as the verified program. The observer is
added to private copies. No decoder source in the registry changes.

The guard requires a valid preallocated circular buffer with one
spare sentinel, at least 33 address bits, a positive first history
entry, positive encoded offsets, room for all literals and all
matches, and headroom for that sum under the u32 sequence sum
and u64 output counter. Nothing requires a match to fit in the
available history. The proof covers the no-literals repeat codes,
including subtraction from the first offset. The current sequence's
literals precede a zero or distant offset error. If there are too
few literals, the offset history has not changed yet. Dictionary-only
matches keep the old output counter. Crossings count the full match.
Success includes the trailing unused literals and the final assertion
on the difference in live buffer lengths.

The corpus has 1,601 sessions, 3,058 blocks and 117,814 sequences,
including a 98,047-record block. The 2,164 successes, 521 literal
shortages, 178 short dictionaries, 167 distant offsets and 28 zero
offsets check both Display and Debug messages and retained data.
There are 68 dictionary-only matches, 95 dictionary crossings and
46,303 speculative bytes in the separate physical model. The response
contains 2,585,670 bytes with digest
`e6103e45eb460cedefc7a0f61c28995d57045102ec5aeb7935fc35554eb539ee`.
The measured strict client and harness digests were
`aa0a59cc12835351fd4dd38e39543f1166450993034e14b815af5ce5a6ff0ff3`
and `4e44c50b1fe4df86ffb421461b4e7b19f27920c3496497218ab82c47c68d072b`.
GDB counted 12 repeats, six dictionary entries and 22 physical
copies. There were 12 executor entries in the raw guest. The indexed
guest inlined the executor and made ten direct calls to repeat,
with two more from dictionary recursion. Its ring function contained
45 vector loads and 45 stores. These counts and physical snapshots
come from execution, separate from the logical copy theorem.

A later complete execution audit rejected all 12 mutations in both
proofs. The restored executable and harness matched the digests from
the start of that run,
`1117e4f847fa02e514590afcdb1f02b35caa0d0b4da945920fb1a0cf7e8a00c6`
and `b939c41292c70b5186bff755e9ba8271884cff91a178b34bf642cb2f1b62543b`.
The response and GDB counts were unchanged.

#### From a block header through sequence execution

```sh
python3 -B audit/ruzstd_block.py "$probe" --gdb gdb
```

The [block client](../scripts/rattle/translator/audit/ruzstd_block.py)
uses the validator release selection. In a private copy of the pinned
reader, two helper boundaries immediately follow successful
`read_exact` calls. The first contract covers all three header bytes,
including the last flag, reserved type, the 128 KiB limit, raw sizes,
the one-byte RLE input, the unknown regenerated size of a compressed
block, the reset and the next decoder state. The second follows the
compressed body from the literal header to the trailing literal copy.

For that second theorem, the loaded length agrees with the header
and is at most 131,072. It needs at least 33 address bits, a positive
first repeat offset, ready FSE state and a usable previous Huffman
table if present. The capacity condition uses the literal count and
all match lengths determined by the input. Their sum must fit u32
and the preallocated buffer and output counter must have room.
There is no assumption that each offset can be satisfied. A malformed
literal header, insufficient payload, a truncated sequence header,
an entropy failure and an impossible match leave different parts of
scratch updated. The error constructors record these distinctions.
With no sequences, extra bytes fail before touching the history or
clearing the old sequence vector. This path reports eight times the
number of remaining bytes.

The model checks 658 sessions with 1,423 header and body requests.
There are 47 failed headers, 243 raw, 228 RLE and 905 compressed
blocks. Of all requests 1,058 succeed and 365 fail. They include
111,142 decoded sequences, a block producing exactly 128 KiB, the
one-, two- and three-byte count boundaries, both reverse readers,
truncated transfers, history wrap and reuse after failures. Replies
include the unread suffix, header and state, diagnostics, retained
literals, sequences and entropy tables, the offsets and the entire
physical ring. The 16,041,864 bytes agree twice across the original,
staged and indexed Rust controls and the raw and strict guests.
Their SHA-256 is
`a4da6bd9571b9555dd81b3ad913be63ea0efa8e8d5386269aa8bb0042486049d`.

The measured strict executable and harness digests were
`92ebc25aaab8a5e3bdf7155695ecdf7415cf5e056c2832ebaea5b90168675723`
and `c84279350a0ebba7c7f368416916184e58bf30b28aa2f4295bea8dfdf7e0d9dc`.
For four sessions GDB saw eight literal decodes, seven sequence
decodes, six executor calls and five repeats in the raw guest.
The indexed guest inlined the literal and execution helpers. It made
eight calls to the checked body, seven to the sequence decoder and
five each to ring extension and repeat. Reader transfers, allocations,
raw and RLE body handling, spare capacity writes and correspondence
to the original pointer operations remain runtime comparisons.

The extended transfer cases use 745 sessions with 1,750 requests.
They cut raw reads before, at and just after the boundary between
the two physical ranges. They retry on the same decoder, fill the
ring up to its one spare slot and check the output counter, which
raw and RLE leave unchanged. There are 462 raw, 336 run-length and
905 compressed blocks and 47 header failures. All five executables
agreed twice on the 1,309 successes and 441 failures, including the
entire ring on short reads. The 16,152,137 reply bytes had SHA-256
`8f7b476e38f4031563e81cd74d80ad7a537683b68504dfbc865f70fd236f5274`.
The first negative test now identifies the RLE size calculation next
to the compressed size arm. The observer also encodes RLE as 1,
which made the earlier search ambiguous. The shared audit checks
the uniqueness of each edit against the staged source before building.

#### Frame header reads and exact consumption

The [header client](../scripts/rattle/translator/audit/ruzstd_frame_header.py)
uses the validator probe. The projection keeps the generic reader and
adds a copy specialized to `&mut &[u8]`. It expands the inclusive range
test and six error conversions into explicit branches. The strict verdict
covers the executable and the upstream test harness. The total contract
for the specialized reader relates each result to the initial bytes and
the remaining suffix. It covers the sizes of all three optional fields,
little-endian values, the two-byte size bias, zero dictionary IDs, the
two skippable magic boundaries and every short read. In particular a
short skippable length gives the descriptor read error. A complete
skippable header consumes eight bytes and leaves its payload in place.

The window calculation is separate. The single segment case returns
the content size, even at the maximum 64-bit value. Window descriptor
255 reaches the exclusive limit and reports 4,123,168,604,160. The
reader still accepts that header. The [cases](../scripts/rattle/translator/audit/ruzstd_frame_header_cases.py)
check both operations and include reserved flags. All 256 descriptor
bytes and all 256 window bytes occur. The 3,481 distinct requests
produce 1,537 headers, 43 bad magic numbers, 128 skip results and
1,773 short reads. The latter comprise 58 magic, 209 descriptor,
128 window, 449 dictionary and 929 content size errors.

The original, staged and specialized Rust builds, unproved guest and
strict guest each agreed twice with the independent model. The 501,264
reply bytes had SHA-256
`836137d3333ca78c51e12cfacb11d0354051441d4e01fa3d7b9404b9e0f98a6e`.
GDB observed nine calls in each guest. The strict application verdict
matched `c5f9c0a2c9af1f316e6fcdb823e1ccd8077c0207d52365438b484c6945ad2ece`.
Nineteen individual edits failed their library proof obligations,
including skipping a magic endpoint and misreporting which field ran
short. Correspondence to the generic implementation is a runtime check.

#### Block reads into a retained ring

The [block client](../scripts/rattle/translator/audit/ruzstd_block.py)
now follows the bytes through the read itself. The generic methods remain
available. Private copies for `&mut &[u8]` expose the slice read contracts
to the proof. They reuse the same header parser and compressed body.
The original and staged Rust controls and the raw guest use the generic
reader. The indexed Rust control and the checked guest call the slice
methods. The same input, including the two physical ranges in a wrapped
ring, reaches both implementations.

* The header consumes three bytes or exhausts the input. On a short read
  it reports the read error and leaves the decoder state unchanged.
  The contract leaves the short header buffer unspecified. Reserved tags
  and excessive lengths retain the three bytes. An accepted header clears
  them and moves the decoder to the body.
* Raw and run-length writes preserve the live prefix, tables, offsets,
  other scratch and total output counter. A successful raw block consumes
  its declared size. A run-length block consumes one byte, even for a
  zero-length output. A short raw read can already have written part of
  a physical range. The tail stays put and no new bytes become readable.
  The model still checks the whole physical ring at runtime.
* A short compressed read preserves the resized length and reports
  `BlockContentReadError`. Its scratch bytes are unspecified on that
  path. If all bytes arrive, the existing success and failure relations
  apply to scratch loaded with exactly the requested prefix. Errors from
  a failed decoder and a decoder still expecting a header consume
  nothing. The latter two contracts allow direct calls in those states.
  In particular the pinned decoder has no ordinary transition to
  `Failed`.

These are conditional totality and correctness results. See the
[preconditions](../scripts/rattle/translator/audit/ruzstd_block_read/ruzstd/specs/Lib.antt)
for the preallocated ring and the state needed by the compressed path.
The library theorem passed with the frame header and block observer
installed. Thirteen further changes failed the targeted obligations
in separate runs. They include skipping the second range, advancing
the tail incorrectly, using the wrong input length, changing the output
counter and swapping the raw and run-length read errors.
