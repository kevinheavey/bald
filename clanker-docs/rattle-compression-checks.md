# Adler, DEFLATE and zlib checks

See the [compression handoff](rattle-compression.md) for the release
configuration, reproduction commands, measured timings and the remaining
native imports. The individual counts and digests below refer to the
listed builds. Private proofs and differential comparisons have
different scopes. A strict executable verdict alone carries no assertion
that all its functions have total, functional specifications.

## What was checked strictly

These are isolated proofs with named boundaries. Each group below has a
corresponding Rust comparison. Tamper tests change private stage files,
then restore them and re-run verification.

* `audit/adler_combine.py`, `ab8a3cdb12` and `2ca24c808e`. Total result
  of the upstream combination function, including unrestricted u32 words
  and a u64 length. Also checked the corresponding implementation used in
  the framing experiments. Both match the modular formula for canonical
  halves below 65521. For arbitrary halves the bounded reductions and
  bitwise packing matter. For example combining 0xffff and 0xffff with
  length zero returns 0x1000c. An extra reduction breaks just the
  unrestricted claim. 114,135 cases, two control mutations.
* `audit/codec_proof.py --frames`, `d8883db9cc` and `f28187c357`. Total
  scalar Adler, including short and empty inputs, Bald zlib header
  arithmetic, combination, worker and shard size conditions,
  exact Zstd block scanner and partition into frames. The latter proves
  the accepted byte language, boundaries, the required frame count and
  exhaustion before parallel decode. It treats frame bodies and trailers
  as opaque. Independent libzstd and real Bald frames check the boundary.
  830 scalar, 114,135 combine, 256 header, 1,295 scan, 1,624 gate and
  199 partition records including the maximum block size. Fourteen
  mutations rejected.
* `audit/adler_vector.py`, `79e0cfbaaa` and `e22e361043`. Nineteen total
  functions. The optimized AVX2 loop satisfies the same two mathematical
  residues as scalar Adler for every u32 and slice. The proof bounds
  individual products by 8,160, saturated adjacent sums by 16,065 and
  the high accumulator by 4,271,103,375 for at most 173 vectors per
  reduction. It accounts for deferred sums of prior stripes and weighted
  contributions from 32 bytes. The strict client computes the same
  prefix alignment and uses split slices and arrays in place of the
  unsafe align_to. The automatic translation keeps align_to and runtime
  detection. Original Rust, Rust with the split, automatic translation
  and strict executable matched twice on 7,622 cases, all alignments and
  both sides of the 173-vector cutoff. Seven mutations rejected.
* `audit/adler_assembly.py`, `702d5cc25d`. Stock x86-64-v3 assembly
  attached to a reference calling the same extracted 32-byte helper.
  The packed output is unique for the block preconditions. The proof
  checks the calling convention, addresses, lane order, saturating
  arithmetic, deferred sums, horizontal reductions and the exact
  reciprocal quotient for division by 65521. Both strict executables
  select the checked instructions, including vpsadbw, vpmaddubsw,
  vpmaddwd, vpaddd and vpslld. GDB counted 74 assembly calls covering
  10,793 stripes across 31 inputs and checked the stripe count at each
  entry. Compared all 7,622 cases with the other four implementations
  twice. The shard executable also repeated all 722 decisions below.
  Nine instruction changes failed verification. These are private
  projections. The release rule continues to use stock SIMD.
  Rattle's assembly model excludes signal handlers and timing.
* `audit/adler_shards.py`, `9401f7a6d7`. The actual ordered
  `sums?.into_iter().zip(out.chunks(SHARD))` fold, including the initial
  1 and big-endian trailer, yields the checksum decision for the whole
  concatenation under the contract that the worker results match the
  corresponding pieces. The strict driver can compute those results using
  the proved AVX2 implementation. Scheduling and DEFLATE correctness
  remain outside the theorem. 722 decisions, 312 accepted and 410
  rejected, including runtime probes of inconsistent zip lengths outside
  the worker preconditions. Seven mutations rejected.

## Reading, validating and expanding DEFLATE data

* `audit/inflate_bits.py` verifies 19 BitReader operations and three
  compositions, with offsets replacing raw pointers. The full-word refill
  preserves input position including buffered bits. Reading ahead more
  than once cannot introduce a spurious high bit when the input has not
  changed. For a clean sub-byte initial buffer the speculative and slow
  paths agree through 56 bits. The loop accepts exactly the maximal
  prefix of a width list permitted by the 15-byte guard, even for zero
  widths, and returns unused whole bytes. The proof accounts separately
  for short `need_bits`, the 64-bit mask, reset, sync search and output
  of Read. It takes the Huffman widths as inputs.
  Commit `dea3a796e5` compared 28,359 cases (114,757 steps and 90,165
  codes) in both raw Rust versions, unproved raw Rattle and strict Rattle
  twice. That includes 5,691 input shortages, eight load alignments and
  320 sync cases with speculative high bits. Eleven negative checks
  rejected. Restored verdict and executable SHA-256
  `e8bb0b882bd01a9e060c28a4d1d4d415ba8e175fc09965134b0157411a5c93d7`.
* `audit/inflate_writer.py`, `420b7c99af`. Sixteen total operations in
  the indexed writer prove logical match periods by induction. They bound
  and describe every speculative write, including the first full chunk
  snapshot for overlaps, later reads of just-written chunks, empty
  lengths and the difference between the strict threshold for matches
  and the inclusive one for windows. For this proof, all spare bytes are
  initialized, window sources have 64 bytes of padding and the writer
  has room for the logical bytes. Both Rust controls, raw Rattle and
  strict Rattle agreed twice with an independent model on 15,757 cases,
  36,585 steps, 11,597 overlaps, 8,934 wide overcopies, 556 reads into
  padding, 501 into spare output and 1,256 into a previous chunk's
  writes. Includes 540 zero-length operations, six 256 KiB outputs and
  a 32 KiB window. Ten negative checks failed as expected. The reader
  suite passed again with the shared harness.
* `audit/inflate_match.py`, `10d8b12227`. The paired theorem uses the
  preceding Writer and proves that the independent fast and slow copy
  branches agree up to the smaller filled position. A match starts in
  the circular history or in the current output. Each subsequent byte
  refers to an earlier byte in that output once the distance allows.
  The proof checks exact stopping conditions, residual length and the
  priority of a full output over an invalid distance. Inputs assume
  ordinary SANE operation, an initialized window satisfying its cursor
  invariant and a decoded distance 1–32,768 and length 3–258. The strict
  paired executable matched 3,179 cases twice. Eight mutations failed.
  Original Rust, staged Rust and the translated release API agreed twice
  with exact progress checks and an independent zlib decoder. Across
  6,358 streams, 8,840 Ok, 1,659 BufError, 5,554 StreamEnd and 804
  DataError steps. Traces include the output beyond the logical end
  and hash to `c9b9d34289599ad2674405483a5eeb20cc592b2c1346ece2ec6b1063318454a7`.
  GDB counted six fast entries with 260 bytes of room and zero with 257
  in each implementation. When there is no room, 79 bad distances
  produce BufError and then DataError on retry.
* `audit/inflate_window.py`, `b7a88fb8cd`. The indexed version of
  Window keeps an initialized buffer, at least 64 spare bytes and
  the original reverse distance convention. The contract checks the
  circular position, logical history and untouched spare bytes after
  each extension. The entire input contributes to Adler, even when a
  long write displaces its own prefix. The AVX2 assembly proof is used
  for the digest. The interruption proof joins these results with the
  Writer and the two match implementations. For an initially valid
  distance within the window, an interrupted slow match followed by a
  retry in fresh output equals the uninterrupted fast match and gives
  the same checksum. A distance larger than the window can still be
  valid in the original output. The retry then reports a distance error
  and retains the checksum of the prefix. The theorem starts at a
  decoded match, with a valid cursor and enough room on the second call.
  The clients reject 10 window mutations and six interruption mutations.
  Rust, staged Rust, raw Rattle and the checked projection matched a
  physical byte model twice for 2,685 sessions of 16,235 steps in total.
  They include 1,214 wraps, 5,940 replacements, 2,423 clears, all 32 input
  alignments and 9,581,964 dropped bytes. The three raw controls also
  matched gzip CRC for the same schedules. That uses native PCLMUL.
  Another 992 interrupted matches covered all residual lengths 1–258,
  301 cases of lost history and 96 corrupt trailers. Across their 1,984
  public streams the raw translation matched both Rust records twice,
  including 3,440 Ok, 992 BufError, 1,496 StreamEnd and 488 DataError
  returns. For a concrete regression, with a 512-byte window a distance
  of 513 can initially work. Giving a length-258 match just 17 bytes of
  room causes BufError and then DataError on retry.
* `audit/inflate_trailer.py`, `cec09cbd4e` and `db6f0ee871`. The
  projection extracts Check, Length for zlib, the error setter and
  the return path. It uses initialized indexed storage, an already
  allocated window, the reader, writer and history proofs and the
  assembled Adler routine. The proof starts in Check with validation
  enabled and zero through four aligned buffered bytes. It covers the
  exact big-endian comparison, each cursor and count, both wrapping
  totals, bit buffer, data type, status, error text and fresh and
  existing history. The two-call theorem allows a split before any
  of the four checksum bytes, more data after the trailer, and a
  zero-capacity retry. It proves how the checksum of a prior prefix
  composes with the final payload, and the earlier payload is counted
  once. It does not establish equivalence of the raw pointers and the
  private projection, decode the input up to Check, or verify gzip.
  The checked executable rejected 15 mutations and reproduced its
  verdict. It matched 1,927 two-call records twice, including 199
  checksum errors, 482 BufError, 432 Ok and 814 StreamEnd outcomes.

  The independent fixture parser walks stored, fixed and dynamic
  DEFLATE blocks, predicting the wide match writes in spare space.
  The three full raw clients read the actual compressed wire and
  append private state observers. They matched every output and
  history byte in 2,688 sessions of 8,610 calls twice. These include
  every bit flip in Adler, gzip CRC and gzip length, all five flush
  modes at a retry, adjacent members, 900 sessions ending short and
  2,082 repeat calls after a terminal result. GDB checked 103
  nonempty AVX2 calls in each of original Rust and raw Rattle against
  the exact input lengths and incoming checksums. The checked client
  begins later in the stream. Its selected calls produced 39 nonempty
  folds and 173 assembly invocations at the expected stripe counts.
  On a short check the epilogue publishes the previous Adler value
  before extending history. For example the first call ending just
  after DEFLATE for `abc` shows 1 but internally holds `0x024d0127`.
  On a complete check, including a bad one, the epilogue owes zero
  output bytes and leaves history untouched.
* `audit/inflate_tables.py`, `5dd14e8be2`. The isolated library
  includes the exact selected `inftrees.rs` and `inffixed_tbl.rs`, the
  original Code and constants, and a private observer. Stock Rattle
  accepted the ordinary partial contracts and the upstream three-test
  harness. A separate total checker proves code length counting,
  histogram validation and a bound on the canonical prefix-space
  calculation. At depth r, let q be the number of open prefixes and
  s the number of leaves allocated through r. When q is positive
  the proof establishes 2^r ≤ q × 2^s. This requires at least three
  short leaves for the 286-symbol literal/length limit at r = 10
  and six for the 30-symbol distance limit at r = 9. Counting the
  remaining branches, rounding up whole prefix groups and using
  even table sizes yields bounds of 308 and 80 entries beyond the
  respective roots. Both are tight. The proof covers empty,
  incomplete single-symbol and full trees as well as rejection.
  Correctness of the actual builder with respect to that space
  formula is tested at runtime. The checker does not replace it.

  All three upstream tests ran twice. The two Rust controls,
  unproved raw translation and checked client matched the independent
  canonical expansion twice on 3,238 cases, including 374 invalid,
  85 root capacity failures and 42 subtable capacity failures. These
  cases include all 1,525 complete histograms for up to 19 metadata
  symbols of at most seven bits. The clients check every array slot,
  sorted symbol and unused byte. The checked client additionally tests
  2,492 allocation estimates at the selected root widths. The harness
  rejects nine mutations. The Python test indexes every slot in both
  tight tables by trying all 32,768 input words per table.
* The expanded `audit/inflate_tables.py` in `ed1238de1b` also proves
  the selected
  `inflate_table` function with the [builder contracts](../scripts/rattle/translator/audit/inflate_builder/inflate_tables/Contracts.rt.in).
  Stock Rattle exposes the concrete numeric contracts when the two
  `Ord` calls spell the receiver type `usize`. This change is confined
  to the proof copy. Rustc emitted identical MIR and object bytes
  before and after at O0 and O3 with overflow checks, and at O3 without
  them, with debug assertions off and x86-64-v3 in all three runs.

  The total contract applies to up to 288 literal/length or 32 distance
  widths of at most 15 bits, or 19 metadata widths of at most seven
  bits. Work space must cover the input. It assumes 592 destination
  entries for distances and 1,332 for either other kind. It places
  no completeness condition on the histogram. The proof counts
  positive widths, locates the extremes, clamps the root, checks the
  remaining prefixes and ranks each symbol by width then input order.
  It tracks the suffix of scratch space and all changes to the table.
  The overfull and incomplete cases leave both arrays intact. The
  root capacity failure comes after sorting, before any table write.
  Later capacity failures retain the exact earlier writes.

  Each symbol has a left-aligned canonical position and a reversed
  32-bit index. The proof checks the subtable width search, link
  targets, literal and match entries, reserved codes, replicas and the
  final invalid entry of a singleton. It preserves lookup for previously
  filled prefixes as new entries arrive. On success the table supplies
  the payload decoder's `Usable` contract, including short reads through
  a root or a child. Even the empty alphabet supplies two invalid entries.
  The formula in the separate space checker remains an independent test
  of allocation.

  Both Rust controls, the raw unproved translation and the strict
  executable matched twice on 13,913 complete table and scratch images.
  Of these, 13,412 succeeded, 374 were invalid, 85 exhausted the root
  budget and 42 ran out while opening a subtable. This adds 10,675
  small-root requests to the earlier suite. The three upstream tests
  passed twice and the checked client also matched all 2,492 estimates.
  The strict client digest was
  `4b9c8a4c05d024e302f02318f352dd9002242548852a88b92a5280e47937a78c`.
  Sixteen builder mutations target the empty and singleton cases,
  histogram failures, scratch permutation, literal and end codes,
  replica stride, reversed counter, both capacity failures, child
  link offset and width, and final usage. Each failed at the intended
  obligations in direct theorem checks, without a tactic limit. The
  driver repeats them on the library and its upstream test target,
  in addition to the nine estimator mutations.
* `audit/inflate_headers.py`, `3f2ba9edf1`. This extracts the
  Table, LenLens and CodeLens phases from the selected zlib-rs.
  The indexed proof covers taking exactly the required bytes, shape
  limits, permutation and zero padding, and rechecking the metadata
  table after a one-byte refill. Each symbol transition proves the
  repeat count and value, exact changed interval, preserved prefix
  and suffix, unconsumed bits and failure message. The total loop
  preserves the unbounded logical bit suffix, proves termination and
  checks that length 256 exists and is nonzero. The caller checks
  the metadata bounds before use. In this earlier header client the
  table builder still has its default partial contract. A real corner case occurs when the
  first code is 16. The decoder peeks two more bits but rejects
  before removing them. One witness retains nine bits with value 3.
  Another stalls on code 18 with ten bits and 138 lengths, leaving
  the entire operation for the retry.

  Each variant matched twice in 6,321 sessions across 226 streams.
  There were 5,869 suspensions, 37,022 raw calls including payload
  and repeated terminal calls, and 18,059 indexed header calls.
  For each cut the clients check all 320 lengths, the 288-element
  sorting workspace and the three full tables on success, plus
  byte position, held bits and errors. The raw client also checks
  output guards, status and where the next member would begin.
  Twenty malformed examples give six distinct error paths in 266
  sessions. Valid blocks include all 140 legal repeat operations
  and four nonzero runs crossing from literals to distances. With
  a 32 KiB stored seed, all literal values and the lower and upper
  ends of each length and distance code, both maximum-table blocks
  expand to 36,726 bytes. The explicit and run-coded headers take
  170 and 66 bytes, with six and one bits held. GDB observed one
  AVX2 fast-loop entry on each, one on each of the 24 single and
  double payload examples at all eight alignments, and none on any
  malformed example, in both Rust programs and the raw guest. Eighteen mutations
  failed the library and test checks. The optimized payload after
  the header and equivalence to raw pointer behavior are observations.

* `audit/inflate_payload.py`, `bc3c96fac0` and `688f3eb52b`. This
  covers two-level literal, length and distance lookups, partial codes
  and the optimized loop. The total entry guard checks bounds on every
  reachable entry, including replication of short terminal codes. The
  slow read checks root and subtable availability after each refill.
  On a visit with zero output space it establishes the pending state,
  consumed bits, retained operand and error selection. The proof of a
  fast iteration includes up to two unrolled literal writes, length
  and distance extra bits, cached root lookup, the optional extra
  distance refill, history and the 32-byte match writer. Admission
  needs 260 output bytes. A match can have only 258 left after both
  literal writes.

  The total loop proof relates each iteration to the same logical bit
  stream. It specifies the bytes produced, backreferences into existing
  and newly produced bytes, circular window wrap, end and error cases.
  It bounds consumption by 1–68 bits per iteration. On returning unused
  bytes it gives the exact input pointer, held bit count and residue.
  Every continued iteration starts with at least 15 logical input bytes
  and 260 bytes of space. A normal return to Len has exhausted at least
  one of these allowances. This assumes the checked table conditions
  and the window and reader invariants. Canonical construction of the
  tables, dispatch, raw pointers, any slow-path continuation and the
  entire outer Inflate machine remain outside this theorem.

  The unmodified decoder bodies ran in both Rust builds and the raw
  translated guest, with private probes in disposable source copies.
  The fourth program is the strict indexed implementation. All four
  matched the independent bit-at-a-time and byte-copy predictions twice,
  including physical spare writes. The 20,024 requests comprise 12,461
  stalled and 7,563 fast calls. Of 30,512 fast iterations, 12,691
  copied matches, 96 consumed the full 68 bits and 183 wrapped the
  window. The complete maximum uses 10 + 10 + 15 + 5 + 15 + 13 bits.
  On a 256 KiB piece, 1,016 matches of 258 bytes leave 16 bytes for
  slow decoding. Three other cases filled the piece exactly in 1,020
  iterations. On 64 boundary probes GDB saw the same ordered schedule
  of 64 initial, 96 per-iteration and 32 additional distance loads.
  There were 24 entries where the previous cache held fewer than ten
  bits of the next root. The separate raw dispatch probe counted 24
  AVX2 calls for 24 eligible jobs and none for 72 full destinations.
  Twenty-seven changed programs failed their designated obligations
  in both library and tests.

* `audit/inflate_continue.py`, `cc3921324b`. This composes the validated
  reader, table lookups, fast sweep and slow writer into one call to
  `len_and_friends`. It starts in Len with empty pending fields, fewer
  than eight clean buffered bits and a valid indexed history. The
  specification distinguishes fast-only, slow-only and fast-to-slow
  returns. A continued slow token must increase the filled length.
  The proof checks each leftover field, including the previous match's
  offset and length when a later literal stalls. With a full writer the
  decoder still reads the next symbol. It checks available distance
  only once there is room for the copy. A fast invalid distance returns
  Continue in Bad. The slow path can return DataError for the same
  bytes. The raw observer records these separately.

  The 14,653 calls include 13,512 slow-only, 238 fast-only and 903
  transitions. There are 4,390 partial matches, 393 wrapped history
  reads and 1,012 Bad results. One 256 KiB piece takes 1,016 full
  matches followed by a 16-byte copy and leaves 242 bytes pending.
  Three tables test the same boundary and an exact match end with
  no room for further output. The oracle compares all destination
  bytes, including spare writes, cursor, retained bits, result, error,
  pending operands, bit count for the current symbol and output length.

  In the strict executable the fast step inlined into payload. GDB
  recorded the three optimized SHLX sites there. For the 32 dispatch
  probes, every raw build entered the AVX2 helper eight times. The
  checked binary had eight initial refills, eight per-round refills
  and 112 slow symbol reads. Another 64 calls, with long distances
  on the second match, gave 64 initial refills, 96 rounds, 32 additional
  distance loads and 176 slow symbols in the expected order.
  The strict executable digest was
  `dc50b5e6d361ca3047171414ff25d4584b5535c213ec7d9ea481931a46be7d96`.
  The corresponding raw unproved query had digest
  `d0748887f638ba1123fc13d20c7ce2bc936ee5df341b9b1f583dc263332c5907`.

* `audit/inflate_resume.py` extends the previous experiment across
  interruptions. In the Rust controls and the unproved translation it
  enters the original `State::dispatch` with `InflateFlush::Block`.
  A call can start in Len, Lit, LenExt, Dist, DistExt or Match. It
  stops at Type before the next block. Replies distinguish a return
  from the dispatcher from the outer stream API's adjustment to BufError
  on no progress.

  The [proof](../scripts/rattle/translator/audit/inflate_resume/Resume.rt)
  covers one resumed step, including a pending operation and its
  transition back into the optimized loop. A partially copied match
  can have just one or two bytes left. An interrupted Huffman code
  can retain eight through fourteen bits, in which case the prefix
  must still be incomplete. The proof checks the condition for
  skipping the first refill and the exact change in the cursor.
  Registers that survive the preceding operation matter. A fast
  end can retain the old back counter where a slow end sets it to
  `0xffffffff`.

  The checked client now installs the proven `inflate_table` in the
  same unit as the reader. For a successful dynamic build it derives
  the reader's lookup precondition from the builder postcondition.
  The client checks the input width bounds and validates the two
  constant fixed tables separately. It checks resume preconditions
  at each step. The caller reconstructs the reader and history for
  each invocation and carries the actual pending status between
  calls. This experiment does not establish an induction over
  arbitrarily many calls or a proof of the outer stream API.

  Both Rust controls, raw translated code and the strict guest
  matched twice over 4,415 sessions and 12,766 calls. There were 520
  Bad returns, 1,613 partial matches, 739 fast entries after a resumed
  write and 133 fast entries with a wide prefix. One block emits
  528,384 bytes. Splits at 256 KiB leave 242 and then 226 bytes of a
  258-byte match at distance 32,768. The tests also split one byte
  either side of 32 KiB and 256 KiB. On seven wide prefixes GDB saw
  seven fast entries with only two initial loads. On 64 additional
  probes it saw the same 64 initial loads, 96 rounds and 32 distance
  refills in order. In this build the strict executable and test
  harness had digests
  `daa6fc7c0760beb310b53a8c9942180b6823c359f5301028c818e92a7c04d660`
  and `96fd0495dd0da4a2eb2242e5b140e4ac05efcd26e036e2593c32cfa761e269d0`.
  All three upstream table tests passed twice. Eighteen edits test
  width and root handling, partial operands, retained registers,
  transitions and error reporting.

* [Live DEFLATE streams](../scripts/rattle/translator/audit/inflate_stream.py)
  keep one Rust decoder state per session. Calls rebind slices and
  prime the new bit reader with the previous unread bits. The Rust
  controls and the raw translation use the original dispatch and
  window extension with Adler enabled. The driver compares the
  entire physical ring, its indices, the running sum, returned
  status, input cursor, logical output and spare bytes after each
  call. The independent model uses Python's Adler as an oracle.
  A byte-at-a-time recurrence also checks the zero-room, error and
  packed-loop test cases.

  The [total roll function](../scripts/rattle/translator/audit/inflate_stream/Roll.rt)
  proves the resumed effect against the old ring and updates the ring
  and Adler with exactly the initialized writer prefix, once. That
  includes bytes already present on entry and any bytes produced
  before an error. The caller supplies a live, padded window, usable
  tables and valid starting registers. It owns the decision to extend
  the window. The theorem covers one such call inside a block. The
  outer flush policy, trailer validation and equivalence across a
  whole sequence of calls remain runtime comparisons.

  Both Rust binaries, raw Rattle and the strict guest matched twice
  on 4,416 sessions and 12,770 calls. They included 520 bad returns,
  3,957 full window replacements, 80 circular writes across the end
  and 4,252,144 bytes fed to Adler. GDB observed optimized updates of
  63, 5,535, 5,567 and 11,135 bytes on both guests. The checked
  assembly processed 1, 172, 173 and then 173 + 173 + 1 stripes.
  The strict guest digest was
  `8134a81a68d2d568823f07804ade82ab09c58fd00f853cd25c1855691cbb42ed`.
  All three upstream table tests passed twice. Seven targeted changes
  failed the individual roll proof, including a skipped checksum,
  double update, altered window indices and lost status. The full
  paired mutation suite remains to be rerun.

## Independent pieces, concatenated members and output policy

* `audit/miniz_strict.py`, `c175e0904f`. Both the selected miniz_oxide
  0.9.1 implementation and its tests pass strict checks in a private
  projection. This graph uses `block-boundary,default,with-alloc` and
  adler2 with `default,std`. In the unmodified translation two buffer
  operations require raw memory proofs. Two test-only error closures
  also infer the never type where Rattle needs Debug. A fixed-size owner
  checks each original boxed slice's length and exposes its array view
  on each borrow. The encoder still makes three zeroed heap allocations.
  The test closures still panic with the same text.
  The three-byte copy checks all indices before the first write. Its
  total contract proves the complete destination after three interleaved
  reads and writes, no writes for invalid indices, and the distance-one
  and distance-two overlap patterns.
  The two original match functions have their own contracts. For
  nonwrapping output, a valid earlier source, room through the last
  element and a length at most 258, `transfer` terminates without panic,
  preserves the prefix and suffix, and establishes
  `new[dst + j] == new[src + j]` for every copied byte. This includes
  overlap, four-byte steps, distance-one fills and short tails. The same
  result holds for `apply_match` on a positive in-range distance and
  match length 3–258, including the disjoint slice path. To attach the
  contracts the functions move to a sibling module with a constant for
  the original architecture predicate and the primitive minimum method
  in two expressions. The proofs do not assume a static dictionary.
  The contracted `deflate_piece` uses the actual extracted loop and the
  checked x86-64-v3 Adler implementation in place of the dispatch call.
  If it returns a checksum, that checksum describes the entire final
  destination. Empty input cannot produce a successful piece. The ordered
  collector uses a serial traversal of already partitioned slices. It
  invokes this loop for each output chunk and feeds its checksums through
  the actual combine and trailer decision. An accepted result has exactly
  the proposed length and the advertised Adler checksum. The proof is
  partial. It does not establish termination of the entire decoder, the
  correctness of the marker search, the DEFLATE format or Rayon. For
  those comparisons see the unmodified piece loop and pool client below.
  All ten negative checks failed at their intended obligations. Original
  Rust, projected Rust and the strict test harness each passed the same
  29 upstream tests twice. The data comparisons used original Cargo,
  staged Rust, projected Rust, the unproved automatic Rattle graph and
  the strict projected client, each repeated twice.
  The data groups covered 1,089 baseline cases, 4,076 progress traces
  and 139 collections. The 8,187 calls included 4,557 block boundaries,
  4,111 restarts, all bit offsets, 268 bad checksums and 833 final calls
  with input remaining. Compare both unrestarted and reconstructed
  decoders, output guards, progress, saved header, checksum and unused
  bits. The progress responses totaled 63,723,982 bytes, SHA-256
  `b72ae09d2d6adc4249f0f3615dd7c1fdc6a05ea14e974bf4d5696b7222f978ac`.
  Collections accepted 15 and rejected 124, including different
  permutations of distinct 256 KiB pieces. GDB saw 112 checksum calls,
  65 apply_match and 75 transfer calls for 112 exact-size pieces.
  At distance 32,768 and length three, with a following stored block,
  258 bytes of remaining output chose transfer and 259 chose apply_match.
  The debugger verifies the exact stripe group lengths from the actual
  pointer alignment and output size.

* `audit/zlib_split.py`, `d3007df6fe`. The checked traversal now
  starts at the complete zlib wrapper with the pool width and untrusted
  relative offsets. The size and ratio gates, 0x7801 prefix, last four
  bytes, count, cuts and final tail are taken from Bald. A separate
  check proves each proposed hit is the first in the bounded window.
  The total partition theorem states acceptance and rejection for the
  supplied evidence. There are exactly ceil(size / 262144) slices, all
  at most 512 KiB. Joining them recovers the payload, and all valid
  evidence gives the same layout. Missing or wrong positions decline.
  A final empty slice is allowed by this rule. Only a successful decode
  and checksum fold can accept the whole member. That theorem is partial
  and uses a serial traversal with the miniz and Adler proofs above.
  The strict client has no linked native dependency. The optimized
  search and scheduler are measured separately. Sixteen negative
  variants failed their designated proof obligations. The reproduced
  verdict and executable hash was
  `260781918383b94fcd25aac35b22a79b46164ad5884c5e65d377e2a6cb09eaf2`.
  The comparison included 7,437 proposed hits and 291 layouts or size
  gate probes, including the full 16,384-piece count at 4 GiB without
  allocating a 4 GiB output. A separate query retains the release
  memmem search and returns positions to the checked client after
  comparing all three pool programs with an independent search. The
  161 requests covered 43 direct decisions and searches, 47 LLD and
  28 BFD calls. Of the 43 decisions, 18 declined before decoding and
  25 had a layout with 417 slices. Ten passed the whole check. Padded
  valid DEFLATE members put a first or interior sync marker at each
  possible alignment across the 512 KiB search limit, varied the last
  raw tail and hit the exact 8× cutoff. GDB on both the original
  translated call and the observer saw 16 AVX2 searches on each of
  the good and bad trailer streams. The direct call then ran 17 jobs,
  17 optimized checksums and 17 combines. The checked executable
  consumed the exact lengths and final flags with 770 packed Adler
  groups per stream. Only the good trailer passed.

* `audit/zlib_members.py`, `9ebbb980b2`. The total BFD policy checks
  `size ≤ 1032 × compressed + 64` including saturation. It takes the
  native result only for at least 4,096 bytes and an exact fill.
  libdeflate exposes no input count. A short first member forces a
  restart from byte zero. Each iteration rechecks the 4,096 threshold
  against remaining space. A nonzero zlib-rs StreamEnd input count or
  a nonzero miniz Done input count is required, even for empty output.
  The proof tracks the exact input suffix and both cursors through the
  first complete fill, exhaustion, failure or missing observation.
  The input length decreases on every continued trip. A failed call
  contributes neither count to the next iteration. Missing calls
  and impossible successful counts have an explicit audit-only status.
  No release decision uses this status.

  In the strict program the native and zlib-rs results and their
  destination writes are observations. The checked miniz projection
  executes the actual non-wrapping, zlib-header fallback. Its expected
  status, consumed and produced counts and entire destination are
  withheld from its input. The checked and raw runs matched twice
  on 266 BFD requests with 2,503 member attempts. For each request,
  a second query recorded each decoder's inputs and full destination
  in Cargo, focused Rust and the unproved translated pool. There were
  49 accepted sections, 12 size guard failures, 197 invalid or truncated
  streams and eight size mismatches. The audit separately exercises
  372 size and native gate probes and 9,206 synthetic policies.

  Of 166 successful native calls, five filled the section and 161
  restarted. Of 186 zlib-rs failures retried by miniz, 138 left
  nonzero data. In particular the dictionary case consumed six bytes
  in zlib-rs and two on the miniz retry. For a bad 4,096-byte trailer
  case both decoders produced all 4,096 bytes before rejecting. The
  member cursor remained after the preceding one-byte and empty members.
  GDB confirmed the exact call counts in six cases. When the first byte
  leaves 4,095 bytes of space, the empty and final members use miniz.
  Leaving 4,096 instead gives three zlib-rs calls. One-bit singleton
  tables worked and the selected miniz 0.9.1 and zlib-rs rejected
  incomplete multibit singletons. These are behavioral comparisons.

* `audit/zlib_lld.py`, `ab4ab66fee`. The single-member check uses the
  public ceiling of 4 GiB. The checked, total dispatch tries fixed
  output for sizes from 4,096 through eight times compressed length,
  with saturating arithmetic. Native success must fill the buffer.
  zlib-rs also needs a StreamEnd with positive input count. In the
  strict executable these two external results are observations.
  Only a selected success can bring in a snapshot of the output.
  A wrong-size snapshot has an explicit audit-only failure.

  The bounded decoder starts over at the original input. It executes
  the actual miniz function and its vector-growth loop in the strict
  projection, keeping the zlib header and non-wrapping flags. The
  partial contracts bound successful output and require a non-Done
  status on errors. At every retry the input is a suffix of the
  original and the buffer length has the form
  `min(compressed × 2^(k+1), limit)`. This also holds for the *entire*
  returned error buffer, which can include an unwritten tail. This
  length differs from both the number of decoded bytes and allocator
  capacity. The outer partial function is unconfined to call the Rust
  dialect library. It proves that Done is the declared length, Short
  is strictly smaller and Bad carries the bounded error. These partial
  contracts make no termination claim on the inner decoder.
  The test suite rejects 17 mutations including doubling changed to
  tripling, using a prefix in place of a suffix and returning a Done
  error. All 29 miniz upstream tests passed twice in the restored build.

  Dispatch agreed twice on 24,192 proposals, including 270 synthetic
  zlib-rs successes. Of 443 actual requests, seven exceeded the size
  limit and 37 used libdeflate. In 173, both fixed attempts fell
  through, including 123 zlib-rs StreamEnd results with the wrong size.
  None selected a fixed zlib-rs success after libdeflate in this set.
  Of 399 miniz calls, 16 filled the request and 186 were short.
  The other 197 split into 61 truncations, 91 Adler mismatches,
  14 invalid streams and 31 limit errors. All 20,133,461 error bytes,
  as well as lengths and diagnostics, agreed twice across Rust,
  translated and checked runs. The checked decoder received neither
  the expected miniz status nor its output.

  GDB checked ten original translated and checked paths, including
  suffix addresses, lengths, output cursors and flags. A 277-byte
  member used ten calls to grow from 554 to 262,144 bytes. A limit of
  262,143 gave a limit error. Cutting the wire to 138 bytes gave a
  truncation with a 141,312-byte error vector. On empty input the
  4 GiB limit made one zero-length call and one byte over made none.

## The separate compressed section validator

* `audit/dwarf_strict.py`, `b4450b99a7`. Both validator codecs run
  together in two strict executables. The first uses the entire original
  `bald-validate-compression/src/codec.rs`, including the shrink decision
  and ELF expansion. The second factors the window guard out at its
  original site. It has a total proof of the exact preallocation
  decision. There must be a descriptor. A non-single segment needs a
  window byte no greater than 104. For a single segment, the variable
  dictionary field is skipped and all the advertised size bytes are
  required. The proof covers the two-byte bias, zero extension, little
  endian conversion, absence of overflow and comparison with remaining
  output. It includes rejection. Six field and comparison mutations
  failed exactly the expected obligations. Direct Rust and Rattle agreed
  on 36,869 cases from zero up to the maximum 64-bit limit. 15,616 passed.
  Neither guest has a native dependency. The validator has a different
  miniz feature set. All 29 tests passed again twice with this selection.
  The full `prepare` path with `memchr` is still a runtime comparison.
  In five builds, 6,375 codec requests matched twice, including all
  263,648,536 bytes of the responses. Of those, 1,608 were zlib match
  and trailer cases. The two strict executable SHA-256 digests were
  `05e39c541f47685f22b1101dc22c4f11b32dcc3917ac345922b1e9b65c0a732c`
  and `03d110f8ac9e8e7f8a57474d4aca10bf29a8b65c44567ba91c79fdb0040756ad`.
  The conclusions on accepted streams are runtime observations. The
  guard treats the magic, dictionary availability, compressed blocks
  and checksum as separate decoder concerns.

  The same 1,604 ELF sections went through both Rust controls and the
  unproved translated pool. Of 1,344 single segments, system libzstd
  accepted 272 matching size and dictionary cases. The validator also
  accepted 256 underclaims. The input reader additionally accepted 240
  overclaims. All three rejected the 576 unknown dictionary cases.
  The reader's exact error string is part of the comparison. In 240
  pairs, a first overclaim that fits the remaining combined output can
  pass the validator. It rejected 208 pairs, while the reader accepted
  all 240, including changed checksums. Twenty more cases bracketed
  4,096 and 131,072 bytes and the native ratio gate. GDB checked 26
  choices between native bulk, native streaming and ruzstd fallback.
  For a raw 65,792-byte frame with a size mismatch, there was one native
  attempt followed by one ruzstd header read and nine XXH64 updates. An
  unavailable dictionary stopped before any updates.
