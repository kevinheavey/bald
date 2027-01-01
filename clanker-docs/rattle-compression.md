# Rust-to-Rattle compression handoff

## Scope and evidence

The work is on `research/rattle-compression`. It started at the fetched
`research/rattle-feasibility` commit `43592c18da08f222e746a2c08c2c17d535e686d3`
and merged feasibility through `8f72101d0c729c7f8631c2a1652b6c45f8a91da5`
in `403a12ee56`. A second merge, `52ed9ea7b7`, brings in
`2e9bad6351e8a28b727d994baa094fd3e736d933`. Only the compression
branch received commits. Paths below
are relative to [the translator](../scripts/rattle/translator/). Changes live
there and in this handoff. Production Bald sources, Cargo feature choices,
registry sources and the stock compiler are untouched.

The recorded survey's 908 packages describe exposure to the zlib-rs blocker.
They do not count newly translated packages. A fresh
`./run reach bald zlib_rs --release` after the merge returned success.
The selected 0.6.9 unit passed MIR with `rust-allocator,std`. Its generated
package digest was
`3540ddff1ceaf157d2371bb94d0b2cb90500ca9855397043185c05d2198595c8`.
The complete Cargo comparison had 1,556 units, 583,712 monomorphization
records, 141,922 retained bodies, 603,826 references, 12 removed records
from six unused Debug derives and three renumbered bodies. The standalone
release probe passed too. Its package digest was
`1b859ae85173aba930920bbb6c63430671f1d24fb497eb3ead8471782bfb1f0f`.
The standard warning remains for 26 retained
references to panic handling in Rust units built for unwinding. Rattle
aborts on panic.

Read the results at three levels.

* **MIR** means automatic translation of Cargo's selected units, including
  Rust-side checks on the reachability reduction. The generated release
  library still imports native functions.
* **Runtime** means repeatable comparisons of bytes, lengths, status,
  messages and state against original Rust. The clients explicitly request
  unproved executables where needed. They require the expected proof
  diagnostics before treating a failure as a known gap.
* **Strict** means an ordinary stock Rattle verdict on a named isolated
  executable or library. The executable checks require the verdict digest
  to equal the executable digest, reject a runtime-only marker and check
  that restoring the source after negative tests restores the executable.
  The proof claims below apply to the indicated contracts. Instrumentation,
  private projections, the environment and their equivalence to the original
  release binary are outside those theorems.

## Current reach and what still blocks it

The automatic release translation covers the actual zlib-rs dependency,
including the optimized Adler checksum, combination and Inflate.
The strict checks use smaller clients and explicit contracts. See the
[DEFLATE and checksum checks](rattle-compression-checks.md) and
[Zstd and ruzstd checks](rattle-compression-zstd.md) for exact coverage.
Measurements and the workspace results are separate below. Counts are
per experiment. Some clients replay the same inputs across multiple
implementations and across revisions.

The three-root Bald release reach selected 217 libraries. **142 passed
MIR**, including zlib-rs, miniz_oxide, libdeflater, ruzstd, zstd-safe
and the selected sys crates. There were 107 workspace passes and 35
external passes, 60 from unchanged sources and 82 from automatic
rewrites. No manual package was required. There was one partial binding,
four direct failures and 70 packages blocked by dependencies. The fresh
run after the second merge gave the same coverage and selected codec
labels as the preceding run.

| Direct blocker | First diagnostic | Consequence |
| --- | --- | --- |
| fearless_simd | Target feature on generated AVX2 `assume_supported` | Blocks bald-arena-core, bald-input-storage, bald-input-decompress and bald-input-elf32 |
| bstr | Exposed slice owner in `bstr.rs` at line 1175 | Blocks part of the debug compression closure |
| bald-parallel-write | `_mm_prefetch` | Blocks part of the debug compression closure |
| bald-output-digest | AES target feature on `digest_chunk_aes` | Blocks part of the debug compression closure |

These are findings on the feasibility base listed above plus the
compression commits. Rerun the reach when the other sessions integrate.
The focused downstream clients keep the real codec, policy and worker
bodies. They cannot establish that the entire input owner, allocator or
application translates. The separate validator probe passed six of 47
libraries. Its full root remains blocked by object, lazy_static,
cpufeatures, const_oid, typenum and iced_x86.

### Where to resume

The last checked DEFLATE boundary joins payload dispatch, indexed
history and the optimized Adler update for one call. See
[the live-window results](rattle-compression-checks.md) and
[the block-transfer results](rattle-compression-zstd.md). The release
client tests complete streams. A proof connecting dynamic header
suspension, the table builder, repeated payload calls and the final
trailer is still open. For ruzstd, the next step is to join the checked
frame and block readers to the frame decoder's input gate. Check short
headers, partial final checksums, and the bytes charged on block errors
separately from the count of completed blocks.

The final pass stopped the long reruns of deliberate faults in the
table, restart, native Zstd and ruzstd clients. Earlier results below
refer to their named builds. For current combined coverage, run the
clients one at a time with the commands below. Start with
`inflate_stream.py`, `ruzstd_block.py` and `ruzstd_frames.py`. Keep the
compiler verdicts and Rust comparisons separate when reporting them.

### Requirements for the SIMD session

Preserve runtime selection including the relaxed cache and the
independent AVX2, BMI1 and BMI2 guards. The release guest needs the
original short Adler path and the packed path, including unsigned-byte
by signed-byte pair sums with signed saturation, word pair sums, sums
of byte differences, lane-local shifts and reductions. Check the
256-bit byte mask used for matching, the count of trailing zero bits,
and BMI2 variable shifts in the Inflate bit reader on the actual
x86-64-v3 code path. Match the original feature answers even where
the compile target already enables a feature. CRC still needs the
SSE4.1 and PCLMULQDQ guard, register and lane ordering and carry-less
multiplication with selector immediates 0, 1 and 0x10. Check copy, fold
and finish independently including their short-input panics. The
compression branch has no edits to the shared vector, CPU or foreign
interface generators. The private proof clients for packed Adler
document the exact arithmetic separately.

### Reproduce the comparisons

Run from `scripts/rattle/translator`. Follow the [setup](../scripts/rattle/translator/README.md)
and [upstream fixture preparation](../scripts/rattle/translator/README.md#reproducing-the-zstd-checks)
first. Use a separate Cargo home for the hash-checked upstream ruzstd test
data missing from the crate archive. The three-root reach needs the
same locked dependencies and compile target as the release probes.
The Rattle checkout here was `3237c1496bb7566637d2bacf51c67d8c984d4e56`.
The community rattleup archive had SHA-256
`71fce15c5c67b74e81a5236d9e5d1a3018adb6ad7244cd82bafa6cd810b3d78f`.
The stock compiler executable had SHA-256
`f33002fbf311d44a0c1d4df229dbcbed5bdb06e401a992fb12f615fdc35747e0`.
Prechecked standard-library artifacts were used with
`--define checked=take`. The client proofs and generated libraries
were built locally. The debugger checks used GDB 16.

```sh
./run reach bald zlib_rs --release
codec=$(readlink -f target/reach/bald)
./run probe zlib-rs@0.6.9 --release
./run probe miniz_oxide --release
miniz=$(readlink -f target/selection)
python3 -B audit/compression.py "$miniz" "$codec"
python3 -B audit/zlib_stream.py "$codec"
python3 -B audit/zlib_roundtrip.py "$codec" --gdb gdb
python3 -B audit/zlib_tests.py "$codec"
python3 -B audit/adler_assembly.py "$codec" --gdb gdb --bench
python3 -B audit/inflate_continue.py "$codec" --gdb gdb
python3 -B audit/inflate_resume.py "$codec" --gdb gdb
python3 -B audit/inflate_stream.py "$codec" --gdb gdb
python3 -B audit/inflate_rates.py "$codec" --gdb gdb
./run probe ruzstd@0.8.3 --release
ruz=$(readlink -f target/selection)
python3 -B audit/zstd_translation.py "$ruz" --gdb gdb
python3 -B audit/ruzstd_sequences.py "$ruz" --gdb gdb
```

The next two commands have incomplete results on this branch. Use the
absolute `Reports` path printed for each run. The success symlinks can
still point at an older run. Check `coverage.json` against the numbers
above before running the consumers. The clients check the selected
versions, feature sets, source and actual build arguments.

```sh
./run reach bald bald-input-decompress bald-input-elf32 bald-debug-compress --release
./run probe bald-validate-compression --release
```

Set `pool` to the three-root report and `validator` to the validator
probe. Use the [additional inputs](../scripts/rattle/translator/README.md#parallel-compression-decompression-and-compressed-sections)
for the callback comparison and [ELF32 widening](../scripts/rattle/translator/README.md#widening-compressed-elf32-input).

```sh
python3 -B audit/shard_pool.py "$pool" --be64 --validator "$validator" --gdb gdb --bench
python3 -B audit/zlib_split.py "$miniz" "$codec" "$pool" --gdb gdb
python3 -B audit/zstd_native.py "$pool" --gdb gdb
python3 -B audit/zstd_fallback.py "$validator" "$pool" --gdb gdb
python3 -B audit/ruzstd_execution.py "$validator" --gdb gdb
python3 -B audit/ruzstd_frame_header.py "$validator" --gdb gdb
python3 -B audit/ruzstd_block.py "$validator" --gdb gdb
python3 -B audit/ruzstd_frames.py "$validator" --upstream --gdb gdb --bench
python3 -B audit/dwarf_strict.py "$validator" --pool "$pool" --gdb gdb
```

Use a quiet machine for timing. The proof clients also rebuild deliberate
faults in disposable copies. Parallel Bazel commands on the same workspace
queue behind each other. Repeated runs with fresh target names retain
large local caches. Keep generated files, local fixtures and logs outside
Git.

### Repository checks

Run `python3 -B -m unittest discover -s audit` here and
`scripts/check-before-commit.sh` at the repository root. The 476 audit
tests including the live-window client and the repository checks
including Clippy passed. The larger translator command
`cargo test --locked -- --test-threads=1` had 646 passes, one failure
and 183 ignored in its main test binary. The failure in
`slice_index::tests::generic_accessors_must_not_move_observed_locations`
also reproduced on clean feasibility snapshots `8f72101d0c` and
`2e9bad6351`. The shared slice pass is outside this branch.

## How the release translation works

* `79aeb1163a` adds [the compiler query](../scripts/rattle/translator/compiler/compression.rs)
  and [codec-specific emission](../scripts/rattle/translator/src/compression.rs).
  It requires the resolved packed arithmetic and carryless multiply families,
  checks both library and test configuration and keeps a Rust control tree.
  The checks cover 49 tracked references. The emitter uses the compiler's
  closed, relocation-free bytes and validates the results for the three
  `TreeDesc::EMPTY` widths 39, 61 and 573 and the 4/5/6 CRC braid tables of
  8 × 256 words. It checks lifted allocation declarations, typed equal-width
  reborrows and function-address equality. The application pass can omit
  the private unused generic Debug derive on `Align16<T>`.
* The generated guest keeps the feature cache, guards, packed Adler loop,
  hash sliding, match comparison, Inflate and Deflate. The private packed
  lowering uses stock SIMD operations. No change is needed in the common
  CPU, vector or native interface generators. Some wide comparisons still
  become two 128-bit operations. The scoped translated machine-code checks
  look for packed operations in the guest, separately from any host code.
* The native part is explicit. Eight Rust feature queries cover SSE,
  SSE4.1/4.2, PCLMULQDQ, AVX2, BMI1, BMI2 and AVX512F. The three CRC
  operations copy, fold and finish use the original Rust PCLMUL leaf and
  a four-register bridge. The original leaf is checked byte for byte.
  The three allocator declarations are calloc, free and posix_memalign.
  These 14 foreign calls block the full library proof. The ordinary test
  target also lacks three QuickCheck invocations and five offset checks.
  The private replay resolves the macros and encounters the same 14 imports.
* `47ce037081` keeps the checked input-length traps in the guest before
  crossing into the foreign CRC functions. Panics during an extern call
  can otherwise abort without the intended diagnostic. The audit checks
  all three messages and process termination. The device-specific selection
  remains guarded. x86-64-v3 by itself does not guarantee PCLMULQDQ.

* `d9c339132a` handles a different refusal in zstd-safe 8.0.0. A generic
  output type could not be instantiated by a slice, even with `?Sized`.
  [The compiler query](../scripts/rattle/translator/compiler/slice_calls.rs)
  and [byte sink rule](../scripts/rattle/translator/src/slice_calls/sinks.rs)
  check direct calls and generate matching public entry points in the
  provider for the concrete `[u8]` destination. The rule requires an
  unsafe buffer trait and the expected result, source and closure
  types. A qualified trait call keeps the same method resolution. The
  caller must still refer to that provider. Rustc compares the MIR
  after restoring the callee and substitution, including closure bodies
  and arguments. Sized destinations remain generic. The separate
  `byte_sinks.json` manifest binds definitions, source positions,
  generated names and body hashes. The external Rattle tests include a
  direct client and a worker closure. A caller-side rule is required
  because changes to a provider cannot retarget calls by themselves.
  Both selected packages passed MIR in the standalone probe. The new
  zstd-safe digest is
  `4ac4f24be029ada85a7d46b1d119a805d381d31f13c9b1bb8e2506afb73dc924`.
  The 57 library failures include unsafe native calls. The 12 test
  failures include unavailable `train_from_buffer` and eleven unsized
  uses. All 16 slice-call tests passed including the ignored compiler
  and stock Rattle checks.

### A real reader discrepancy and its automatic repair

Commit `06380553a8` adds a typed rule in
[`reader.rs`](../scripts/rattle/translator/src/compression/reader.rs).
A fixed-size Rattle `read_to_end` loop can commit more bytes than Rust
before a late decode error. ruzstd decodes ahead until it can collect
the number of bytes requested or encounters an error. A different
request size can change the bytes returned on earlier successful calls.
The final diagnostic alone did not expose this difference.

The translator requires the actual standard `Read::take` followed by
`Read::read_to_end`, a concrete `StreamingDecoder<&mut &[u8], FrameDecoder>`,
the standard vector destination, result and error types, a digest-checked
registry provider and the pinned Rust 1.100 toolchain. It selects
unexpanded calls in root functions in both configurations. It changes
only the eleven-byte method name, appends a local extension and rechecks
resolution and observed source positions. The extension keeps the
original receiver, argument evaluation, result and error handling.
The 32-byte probe, spare capacity handling, 8 KiB starting maximum,
doubling rule, initialized tail, limit and interruption behavior match
Rust's default reader in this case. An unwind guard restores the old
prefix on failure. Rust unit tests exercise 1,584 combinations, including
short reads, retries, error and unwind. Allocation failure is untested.
The guest aborts on panic.

`audit/zstd_translation.py` builds an ordinary release probe around the
actual Bald read expression and three same-spelling negative controls.
All three packages passed MIR. The isolated library selected the same
ruzstd and twox-hash labels as the app-feature probe. The unmodified
stock control retained 393,216 bytes where Rust retained 262,144 at
four cuts. For a larger unfinished frame those counts were 1,966,080
and 1,048,576, respectively. The generated version, staged Rust and original Rust agreed
twice on 1,008 successes, nine errors, 29,567,616 retained bytes,
capacities, native error strings and remaining input. GDB checked read
sizes through 1,048,576 bytes. Replaying all 789 public cases after
moving to the shared template preserved both response digests. The raw
generated library still has the CPU, hash and ring buffer obligations.
This rule alone cannot unblock the arena dependency.

## Runtime checks

The following counts refer to input cases, before repeats. The translator
README lists the exact tools and local cache setup. The scripts regenerate
test data and keep large outputs outside Git.

| Client | Coverage and observed result |
| --- | --- |
| `audit/zlib_stream.py` | 1,845 records. Includes 888 checksums with splits across all 32 alignments. Of the stream results, 280 StreamEnd, 169 BufError, 507 DataError, 69 Ok, one NeedDict. Raw, gzip and zlib, interrupted calls, canaries, Bald's real `fast_zlib_member`, messages, both cursors. |
| `audit/compression.py` | `dd8ca37b44` restores the complete `deflate_piece` comparison including its actual optimized Adler result. 1,089 fixtures with 523 failures. A successful result with a missing or length-only checksum fails the test. |
| `audit/zlib_roundtrip.py` | `1eee655fb6` covers 296 sessions with two uses each, all strategies and levels, raw/zlib/gzip, windows 9–15, memory levels 1/8/9, flush and level changes, 48 dictionary challenges and wrong-then-correct retries. Independent Python decompression of the encoded streams, GDB hits in the real optimized routines and native folding leaf. |
| `audit/zlib_tests.py` | Original and generated Rust each ran the 86 upstream tests twice. Stock Rattle's test harness ran the same names and four additional tests twice. The private capture and replay checked 100 configurations, 900 random calls, 642 exact crc32fast queries and 896 fold/copy cases across all 16 alignments. Rattle replays the genuine property inputs. |
| `audit/shards.py` and `audit/shard_pool.py` | 1,078 focused cases including 77 parallel decodes, 169 streams, 208 ELF cases, 54 window cases, 166 encodes, 94 section groups and 310 widening cases. Cargo, a focused Rust control and the Rattle translation agree. Both worker arrangements were exercised. |
| `audit/zstd_sinks.py` | 798 direct slice calls. Original and staged Rust and unproved Rattle matched twice on all 24,155,083 response bytes, including guards and the entire destination on error. Includes 302 bad checksums, 256 cuts, concatenated and skippable frames and levels −5, 0, 3 and 9. 684 rejections, with codes −22 (362), −70 (94) and −72 (228). The common native archive was `6997ac41667caa615eab7e920c8e228c672ee64f3a4d19adcafd9ed1acd6b8d6`. Independent library version 1.5.7. |
| `audit/zstd_tests.py` and `audit/bald_compression.py` | Reproduced E0425 in the selected test configuration. Both Rust trees passed seven tests twice under the separate upstream `std,zdict_builder` test configuration. The focused Bald compression run covered 54 cases and 162 independent decodes. |
| `audit/dwarf.py` | 1,561 independent validator fixtures and eight paired section/validator cases. 701 streams, 505 variants of upstream frames, 212 expansions, 68 shrinks and 75 DWARF cases. These use the separate validator's codec, prepare and pending-resolution paths. |
| `audit/content_sum.py` | 5,472 XXH64 records including prefix states, debug output, 101 low-32-bit Zstd trailers and independent libxxhash results. A further 987 validator cases include flipping all 64 bits across two trailers and eight truncations. GDB counted two writes on good frames, one on a first-frame failure, two on a second-frame failure and zero for the truncated case. |

### Behaviors worth preserving

* In 0.6.9 an InflateFlush::Trees return in the stored-block branch can
  leave the decoder in Mode::Stored. In 12 valid sync/full-flush examples
  resuming it reported DataError with `invalid stored block lengths`
  after producing a prefix. Python still decodes the encodings. Keep the
  original transition. Bald uses Finish here.
* Corrupt zlib Adler trailers are rejected. A corrupted Zstd checksum can
  instead pass through the input reader's existing ruzstd fallback. In
  this configuration `decode_all` reports a checksum without checking it.
  The independent validator rejects the same corruption. Native rejection
  of a 9 MiB window can likewise be followed by a successful ruzstd decode.
* The ELF32 widening path uses single-stream inflate for an implicit
  addend. Its existing `unwrap_or_default` can supply zero on failure
  even if the BFD-compatible member loop later accepts a concatenation.
  Keep the distinct BFD and LLD results, diagnostic ordering, overwritten
  prefixes and byte counts on all failures.

## Parallel jobs, ELF and native boundaries

The original Rust reference uses the selected Cargo graph and real
storage owner. The client checks the corresponding compiler arguments,
extra feature unions and source fragments before using any private edits.
The first arrangement (`4aaa95b4ee`) uses Rust's actual Bald/Rayon pool
with callbacks to Rattle. It records nonempty work, concurrency and
cancellation. The stronger arrangement (`e201ce915b`) uses the translated
pool and has no Rust scheduling callback host. It uses 36 generated
dependencies, including Rayon and Crossbeam, original anyhow error chains,
bald-binary-read, bald-elf-abi, bald-reloc-wire and byteorder. The existing
two-word volatile bridge remains native. Its archive digest in the
measurement was `48f9003ba7a5818adb6acfe22c5756fd1641df785f27603803f769928366eb23`.

* The decoder clients include the real `Stream`, `sharded_zlib`,
  `deflate_piece`, `sharded_zstd`, `compressed_stream`, `inflate_in`,
  `inflate`, member loops and section reads. GDB distinguished 17
  independent pieces, 17 optimized Adler calls and 17 combines from the
  serial path. The BFD example used one libdeflate attempt then two
  fast_zlib_member / Inflate calls. Zstd had 17 native calls and no
  fallback for good shards and one ruzstd fallback with the final
  checksum flipped. zstd-sys and libdeflate-sys still provide the linked
  native codecs. Both focused worker clients now bind the generated
  byte-slice entry point from `byte_sinks.json` for the sharded call.
  The old sized writer adapter is gone. This binding on extracted source
  is separate from the compiler's call-resolution test. The blocked
  full input package has yet to run the automatic caller pass.
* `37e65bfae4` includes the actual debug-compression partition,
  stored-block, miniz and frame encoding functions. One- and four-worker
  Rust outputs were byte identical. GDB saw 17 Adler computations and
  miniz operations, and 16 native frame compressions plus one ruzstd
  tail. The tests include 31 KiB stored-block boundaries, 128 KiB
  Zstd tails, the 4 MiB gate, independent 256 KiB shards, incomplete
  final pieces, misleading sync markers and cross-shard history.
* `c608a5efdf` exercises the whole sections parser including parse_for_link,
  deferred lookup, `bald_par::Once`, overlapping layouts, a sparse 128 MiB
  threshold and cuts around 2 MiB plus one piece. A private ready-state
  storage facade supplies borrowed views or Arc-owned bytes. The focused
  translated pool returns an owned Vec at the untranslatable storage
  boundary. Linux mapping, allocator lifetime and splice behavior need
  whole-application tests.
* `ed826cfffa` includes widening, field swapping, summary selection,
  alias detection, symbols, implicit addends and compressed inputs.
  17 compiler-generated objects and ARM, SH4 and i386 field cases cover
  modern and GNU legacy sections. GDB saw two libdeflate operations for
  a big-endian ARM implicit field versus none in summary mode. A PPC
  explicit-addend case needed one. The native full non-summary ET_REL
  splice for files of at least 256 KiB is outside the focused widening
  client. `e929b80ad6` checks the independent concrete reader theorem
  with the sealed integer conversions.
* `284f34a480` adds `--be64` to the translated pool client. 277 extra
  cases include s390x, SPARC V9 and AArch64 BE compiler objects, table
  kind precedence over SHF_COMPRESSED, legacy names, each short length
  of a compression header and large aliases. Compare complete copied,
  summary, library and in-place images against both Cargo and an
  independent byte model. Exercise the real partial allocation retry
  and the irreducible amplification error. For valid relocatable inputs
  requiring full copies, a small size or a program header excludes
  splicing. Cargo uses the public APIs. The projected image lives in
  an owned vector. Only the slice implementation of `Image::prefix`
  is in scope, with PPC64 relocatable growth excluded. GDB observed
  20 byte-order jobs with a peak of four workers for 16,385 section
  records, plus a single alias conversion on both paths. Each of the
  zlib and Zstd sections reached 17 jobs with four active workers, zero
  jobs on one worker, and the expected Zstd checksum fallback.
* `audit/shard_activity.py` checks translated worker entries and balanced
  job returns in the debugger. All 17 jobs ran on genuine workloads, with
  peak overlap 4/4 on the encoders and decoders. The serial controls did
  not enter the parallel decoder. Timings below exclude debugger overhead.

### Upstream tests and an allocation difference

`audit/bald_codec_tests.py` in `3ae9297d96` builds the original test
roots with the selected release libraries. The focused Rust and Rattle
harnesses run the same test names on the same Par pool, including
the paired projected decompressor under ELF32. The ten input tests,
four ELF32 tests and nine direct encoder tests passed twice. Six
additional tests of the persistent cache passed in the original Rust
harness. The two section tests retain the requested policy and the
repeated borrow check compares both slice pointer and length. The
BE64 helper excludes the PPC64 rewriting step. No storage service or
arena is supplied by the Rattle projection.

The level-zero stored-block test revealed a separate difference in
`b"prefix\0".to_vec()`. Rust allocates seven bytes. Stock Rattle grows
an empty vector and obtains eight. The test's clone starts with seven.
On the empty, non-final input the compared capacities are 16 and 14
in stock Rattle. The encoded bytes match. The harness deliberately
checks that the unchanged setup still trips the original assertion,
then gives the fixture Rust's exact seven-byte starting allocation
using `Vec::with_capacity` and `extend_from_slice`. All assertions
remain unchanged. The general vector implementation belongs with
the storage work.

### Cache input references

`audit/codec_cache.py` in `8d8fd1d1cf` runs the actual `store::word`
and `store::unpack` from bald-debug-compress in a strict executable
next to a total reconstruction. Its separate list specification
covers the entire input. Return values distinguish an invalid header,
a malformed record, a short result and a complete result. It proves
bounds, progress even for zero-length records, termination and exact
contents of the complete destination on success or the reconstructed
prefix on rejection. The original API returns no partial output on
rejection. Equivalence of that API to the total projection is tested.

The original Rust and checked binary matched twice on 2,522 records
(982 valid, 340 rejected headers, 146 short and 1,054 malformed).
948 failures followed nonempty prefixes. 12,600 more queries exercised
input sizes, offsets, u32 fields, destination room and length arithmetic
through usize::MAX without large allocations. GDB recorded 49 original
calls and 42 reconstructions. Seven bad headers stopped before allocation.
All 24 targeted changes failed their intended proof obligations.

### Parallel encoder reuse across builds

`audit/codec_reuse.py` in `4ee76662ad` compares three release binaries.
The original Rust opens a new authenticated Bald session on disk for
each build, then opens the saved cache to check the exact contents.
Projected Rust and unproved Rattle take the authenticated previous
records as input and return the newly published records. This models
the session boundary with a previous map and a lock. Persistence,
authentication, admission budgets and pruning are outside the proof.
The projections retain the actual reuse keys, record methods, packer,
piece selection, cached zlib and Zstd methods, Rayon and native Zstd.
A separate strict executable checks record reconstruction.

All three matched twice on 305 streams across the ten zlib levels and
Zstd. There were 96 cold, 140 warm, 31 edit then shrink pairs and
seven trust probes. These cover direct and reference hits, duplicate
pieces, invalid records, rebuilds and checksums around 256 KiB cuts.
GDB traced 122 runs and saw four encoder workers for each cold
17-piece level 0, 1 and Zstd job. The warm runs published the same
streams without encoder calls. The Zstd cold run used 16 native calls
and one short frame. Strict replay saw 933 successful reconstructions,
5,997 literal and 5,246 reference records, 24 header and 24 malformed
failures, 16 after a prefix. The response digest was
`65dc444e2415948a3e8382f7bd83eeefb1f51ec9ba8aa10da686eac6f8caef7b`.

The seven probes supplied structurally valid stale checksums under the
right authenticated key. Original and projected encoders trusted and
republished them, including direct hits taking priority over references.
Independent decoders rejected the resulting streams. This distinguishes
Bald's authenticated cache contract from decoder checksum validation.

## Timings

One quiet run with the big-endian client on a Xeon Platinum 8573C.
The environment had a four CPU quota. Timed processes were pinned to one,
two or four available logical CPUs. MiB/s uses original byte counts.
Each cell reports median throughput and maximum peak RSS in KiB.
The 16 MiB + 9,389 byte input was decoded eight times or encoded four
times per process. The driver did untimed warmups and six interleaved
measurements with `wait4`. These are focused, unproved translated pool
executables. Both columns include the corresponding native codec costs.

| Work | Cargo MiB/s / KiB | Rattle MiB/s / KiB |
| --- | ---: | ---: |
| BFD members, 1 CPU | 155.03 / 30,160 | 143.69 / 32,036 |
| zlib decode, 1 CPU | 605.95 / 29,912 | 618.84 / 31,420 |
| zlib decode, 2 CPUs | 602.33 / 29,900 | 529.57 / 31,356 |
| zlib decode, 4 CPUs | 754.95 / 29,908 | 725.18 / 31,580 |
| zlib encode, 1 CPU | 153.79 / 41,936 | 151.19 / 43,688 |
| zlib encode, 2 CPUs | 288.82 / 42,272 | 255.08 / 44,112 |
| zlib encode, 4 CPUs | 377.66 / 45,960 | 365.31 / 45,352 |
| Zstd decode, 1 CPU | 1084.14 / 30,008 | 1104.07 / 31,676 |
| Zstd decode, 2 CPUs | 1605.44 / 30,260 | 1665.74 / 31,768 |
| Zstd decode, 4 CPUs | 2196.25 / 30,212 | 2192.61 / 31,884 |
| Zstd encode, 1 CPU | 654.66 / 46,904 | 646.28 / 43,972 |
| Zstd encode, 2 CPUs | 985.49 / 50,644 | 986.80 / 44,124 |
| Zstd encode, 4 CPUs | 984.79 / 49,924 | 1098.26 / 45,240 |

Four-CPU zlib decode used 3.26 and 3.30 CPU seconds per wall second
respectively. The two-CPU zlib result is a warning against assuming linear
scaling. A one-CPU label also does not imply the same algorithm runs with
four workers. The parallel gates use worker count and size.

### Adler throughput

`audit/adler_assembly.py --gdb gdb --bench` checks the original release,
the split Rust control and three stock Rattle executables. Figures are
median MiB/s and maximum measured KiB RSS in ten trials per executable
after warm-up on CPU 0, rotating and reversing the execution order.
The measurements include process and input costs. GDB ran separately.
A concurrent compiler was restricted to CPUs 2-4. The small input is
repeated from cache, so this is a hot-loop measurement.

| Implementation | 256 KiB × 2,048 | (16 MiB + 9,389 bytes) × 32 |
| --- | ---: | ---: |
| Original Cargo | 31,552.07 / 1,580 | 12,425.52 / 33,836 |
| Rust split | 34,654.99 / 1,576 | 12,417.34 / 33,688 |
| Automatic Rattle, unproved | 5,815.45 / 1,576 | 4,899.11 / 33,824 |
| Checked SIMD projection | 5,974.42 / 660 | 5,091.63 / 32,916 |
| Checked assembly projection | 33,812.21 / 688 | 11,120.40 / 32,944 |

The checked assembly is about 5.8 times as fast as automatic translation
on this 256 KiB workload. For the large input it reaches about 90% of
the original throughput. These isolated numbers do not predict a linker
speedup.

### ruzstd throughput

`audit/ruzstd_frames.py --bench` uses DWARF bytes from an actual release
object. The first three rows use the shard walker serially and decode
directly to the final destination. The last row uses a single frame and
a growing output vector with a bounded read. This tests the Rust decoder
without the native Zstd shortcut. The same five binaries that passed the
differential comparison ran ten interleaved trials on CPU 0. Each entry
gives the median MiB/s and maximum measured peak RSS in KiB.

| Bytes × rounds | Cargo | Rust intermediate | Projected Rust | Rattle unproved | Rattle checked |
| --- | ---: | ---: | ---: | ---: | ---: |
| 16,384 × 1,024 | 242.70 / 1,536 | 243.61 / 1,540 | 231.49 / 1,544 | 253.79 / 1,200 | 227.05 / 736 |
| 262,144 × 64 | 195.35 / 2,744 | 197.59 / 2,744 | 185.71 / 2,764 | 195.93 / 2,484 | 184.45 / 1,888 |
| 1,122,077 × 16 | 190.20 / 4,856 | 187.37 / 4,856 | 177.00 / 4,836 | 189.41 / 4,784 | 178.23 / 4,192 |
| 1,122,077 × 16 stream | 183.04 / 11,100 | 183.27 / 11,112 | 170.95 / 11,540 | 185.23 / 7,080 | 176.29 / 6,496 |

### Isolating the zlib-rs fast member

`2c5d483e00` adds [a separate measurement](../scripts/rattle/translator/audit/inflate_rates.py)
that forces the real `fast_zlib_member` function and the selected stable
Inflate API without the libdeflate shortcut. The 1,122,077 bytes of
`.debug_info` come from a release object. The Bald member and stored
variants were produced by the original encoder. All clients check
the returned lengths and error cases. A one-iteration GDB trace of the
ordinary suffix case saw one Inflate, 19 AVX2 fast-loop entries and
two packed Adler entries. The resumed case had two, 20 and four.
The failed checksum and failed fast-member cases each still visited the
packed code twice. Stored data used the checksum and skipped the match
loop. The long-match case visited the fast loop.

Here are the six-trial CPU 0 results before the packed dot specialization,
in MiB/s and maximum KiB RSS. The Cargo and intermediate columns use
the original Rust codec. At this point the automatic Rattle client
still emitted separate signed lane operations for the Adler products.

| Input | Cargo | Rust intermediate | Rattle unproved |
| --- | ---: | ---: | ---: |
| DWARF 16 KiB | 460.80 / 1,096 | 464.08 / 1,116 | 418.40 / 1,228 |
| DWARF 256 KiB | 420.18 / 1,368 | 438.59 / 1,372 | 391.28 / 1,480 |
| DWARF plus member | 414.50 / 2,632 | 427.24 / 2,652 | 370.64 / 2,636 |
| Resumed | 397.06 / 2,632 | 427.31 / 2,652 | 390.59 / 2,632 |
| Bad Adler | 421.12 / 2,632 | 419.80 / 2,652 | 375.82 / 2,704 |
| Failed fast member | 413.92 / 2,632 | 382.86 / 2,684 | 378.86 / 2,636 |
| Bald sync flush | 358.28 / 2,632 | 361.91 / 2,652 | 329.22 / 2,824 |
| Bald stored | 10,657.45 / 3,272 | 11,032.28 / 3,292 | 4,380.02 / 3,336 |
| Long matches | 7,481.48 / 5,192 | 7,433.05 / 5,204 | 3,748.40 / 5,256 |

### Packed Adler on the automatic path

Commit `3371231a55` makes the two adjacent multiply-adds in the
release Adler loop visible to stock Rattle as a single dot product.
[The compiler query](../scripts/rattle/translator/compiler/compression.rs)
checks the byte representation of the constant registers, the actual
local bindings and all uses of the intermediate. [The emitter](../scripts/rattle/translator/src/compression/dots.rs)
requires the exact unsigned-byte weights 32 down to 1 and the vector of
unit halfword multipliers. An extra use (including a closure or test-only
use), different weights, another local or intervening code precludes
fusion. The zero-input byte sum gets a separate specialization. Other
operands retain the general operations. Both sites are recorded with byte
offsets and before and after digests. The release audit reconstructs the
edits against the original AVX2 file.

The optimized guest text must contain both `vpmaddubsw` and `vpmaddwd`
on YMM registers. The result still uses an explicit sequence of lane
operations for the sum of bytes. The separately checked assembly case
also uses `vpsadbw`. This change introduces no new native entry points.

The [pair proofs](../scripts/rattle/translator/audit/adler_vector/Pairs.antt.in)
bound the signed halfwords, justify the saturating operation on the
selected factors, and establish the adjacent word sums and byte order.
The projection checks 23 total functions and rejected 12 mutations. The
strict standalone binary and verdict had digest
`ddd2ecc495db9be00de7cfbe937b87dfecb1d6e838a4e97268fe7d720cd39624`.
All four clients agreed twice on 7,622 cases, input digest
`f14bbf84a298b7b58eb0bec4b52618915c88c3c34df45c69513511a004769032`.
The repeated comparisons of the upstream tests, zlib streams, round trips
and miniz compression also passed after this specialization.
