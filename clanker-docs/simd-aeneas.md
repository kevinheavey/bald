# Checking SIMD kernels and word scans with Aeneas

Run `scripts/check-simd-aeneas.sh /path/to/aeneas` on x86-64 Linux.
The script pins the Aeneas commit, checks its Charon revision and verifies
the fearless_simd and rustc-hash archives against Cargo.lock. It uses
Python 3.11 or newer, the Rust nightly from Charon and Lean 4.36. The build
commands for the fork are in `.github/workflows/simd-aeneas.yml`. For local archives,
set `FEARLESS_SIMD_ARCHIVE` and/or `RUSTC_HASH_ARCHIVE` to the crate files.

The workflow runs nightly on main and for pull requests touching the SIMD
crates, extracted helpers, dependency pins or proof inputs. Pushes to main
do not run it; dispatch it to check main sooner. Rust extraction,
generated Lean and compiled modules live in a temporary directory. The
check rejects unresolved externals, proof placeholders, Lean warnings and
unexpected proof axioms.

## What the theorems cover

* `Scan.scanners` proves that the SSE2 and AVX2 entry points succeed and
  return the first zero byte or the length. The only length assumption is
  Rust's size limit of isize::MAX bytes per slice. The loop invariant keeps
  the cursor at or before the first zero. This covers empty slices, multiple
  zeroes, vector boundaries, the optional 16-byte block and scalar tails.
* `WordScan.first` proves the AArch64 scan's word test for every
  little-endian 64-bit input. The mask is zero exactly when all eight
  bytes are nonzero. Otherwise the trailing zero count divided by eight
  locates the first zero byte. A borrow can mark later bytes, so this
  mask cannot count all zero bytes. This theorem covers the word test
  alone. The prefix, iteration and tail are checked in Rust.
* `Gdb.equivalent` proves equality of the AVX2 and scalar hashes for every
  byte slice. Each implementation returns the fold starting at zero and
  updating `r = 67 * r + ascii_lower(byte) - 113` modulo 2^32. This includes
  the 16-byte horizontal reduction, the scalar eight-byte loop, chunk
  splitting, iterator exhaustion and both tails.
* `MaskProofs.directives` identifies each COFF mask bit with membership in
  the set of seven special bytes. `MaskProofs.merge` gives the first NUL
  position in a 16-byte merge block, including the no-match sentinel.
  `MaskProofs.archive32` and `archive64` establish per-byte equality with
  the repeated little-endian representation of a decoded offset. The slice
  loads require a complete block.
* `Coff.plain` proves that `plain_len` returns the index of the first space,
  tab, CR, LF, NUL, backslash or double quote, or the slice length. The proof
  checks all 256 entries of the scalar lookup table and covers the SIMD loop
  and iterator fallback.
* `Archive.offsets` proves that `end` returns the exclusive end of the run
  of offsets equal to the starting entry. It requires a complete starting
  entry and a width of four or eight bytes. The proof includes decoding,
  repeated 16-byte skips, scalar comparisons and a partial trailing entry.
* `Wide.ends` proves that the 16-byte SSE2 mask for wide merge strings
  marks exactly the aligned starts of all-zero two- or four-byte units.
  The theorem covers all 64 mask bits. The Rust tests check fragment
  emission across blocks, scalar tails and incomplete units, including
  every zero-byte pattern in a middle block for both widths.
* `Merge.block` checks both little-endian words and the first NUL position.
  `Merge.scan` assumes the slice contains a NUL and proves the returned
  length includes the first NUL. For both settings of `H2`, the 32-byte
  loop, 16-byte loop and scalar tail agree with sequential 16-byte rounds
  before that NUL. The finalizers succeed on exactly the prefix through
  the NUL. A disabled second hash returns zero.
* `Merge.equivalent` proves that on a 64-bit target both scanner modes
  return the same length and primary hash. The primary hash equals
  `FxHasher::default()` followed by a single `write` of the prefix through
  the first NUL and `finish`. The enabled secondary hash equals a separate
  `merge_hash2` call on that prefix. The proof relates the scanner's rounds
  to each reference loop and checks the short inputs, the 16-byte boundary
  and overlapping final blocks. As in Rust, the secondary hash shares
  `hash2_block` and `hash2_finish` with the scanner.
* `Xxh.accumulation` and `Xxh.scrambling` prove the arithmetic on all eight
  XXH3 lanes for arbitrary inputs. Accumulation adds the adjacent data word
  and the product of the low and high halves of the keyed word. Scrambling
  applies the xor-shift, key and prime multiplier. Both results are modulo
  2^64. The product of two 32-bit halves fits even with overflow checks.
* `Xxh.copyCoverage` proves the mapping from hash stripes to complete copy
  lines. With a 64-byte suffix after the copied bytes, line `i` is selected
  exactly at stripe `ceil(start / 64) + i`, before the overlapping final
  stripe. An earlier stripe cannot wrap around to a valid index.
* `Rank.correct` proves both loops of `rank_and_renumber_inner`. Each table
  entry counts the set bits in earlier words, including the final total.
  Each global edge keeps its tag and gets the count of set bits strictly
  below its original symbol. Local edges and the slice length are unchanged.
  The table must have one more entry than the bitset has words, fewer than
  2^31 bits may be set, and each global symbol must address an existing
  word. These conditions ensure both checked slice lookups succeed. The
  proof does not establish that callers satisfy them.
* `Key.word` proves that for names of at most 8192 bytes, every complete
  eight-byte word selects an in-bounds NH key. The extracted read returns
  the little-endian word plus the matching key modulo 2^64. `Key.invalid`
  proves that an invalid word index fails at the input lookup before
  reaching the key array. Both lookups are now bounds checked.

The three caller proofs use the same Rust slice size limit as `Scan.scanners`.
They stop at the scanner interfaces. Higher-level parsing is outside the proofs.

## Trusted boundary

`scripts/extract-simd-aeneas.py` selects production code by source markers.
For the GDB hash it removes the target-feature macro wrapper. It evaluates
the hash tables and COFF lookup table with rustc before translation. The
proofs check the resulting values. The SSE2 callers receive a token as an
argument. The isolated archive mask receives a decoded offset, whereas
`Archive.offsets` starts from the input bytes.

For the 64-bit merge scanner the harness wraps the returned tuple in a
single-field struct and passes the const boolean as an ordinary parameter
so Aeneas can translate the loops and closure. It specializes
`Le::get_at::<u64>` to a checked eight-byte slice and little-endian decode.
The reference extraction selects the methods reached by the single-write
test from rustc-hash 2.1.3 and places the Hasher methods in an inherent
impl. It retains the original `hash_bytes` and `multiply_mix`. The fork
uses the target pointer width when translating the large `usize` multiplier.
Review these transformations when changing the Rust structure.

The XXH3 extraction takes the array type and the safe `accumulate`,
`scramble` and `copy_line` functions. The loop traversal, AVX-512
conversions, loads, streaming stores and full hash remain outside these
proofs. The GC extraction keeps the edge tag
and index operations, `DenseRanks`, both loops and their debug assertions.
It drops unrelated methods and bytemuck derives. The fork models
`count_ones` with Lean's bit-vector population count, mutable slice iteration
with `iter_mut`, and the rank and bitset reads with `Slice.index_usize`.

For the NH read the extractor keeps the length limit, chunking and
`keyed` closure from `name_key`. It passes an arbitrary word index
to this closure. Loop traversal, trailing bytes and the complete name
hash are outside this proof.

We trust the extractor, the Rust compiler, Charon, Aeneas, the standard
library models and the fork's lane semantics for fearless_simd 1.3.0.
Aeneas handles ASCII lowercasing, chunk selection and splitting, and
iterator position with a checked counter. It chooses native byte order
from the target in Charon’s output. The script checks Aeneas’s Lean output
directly, with no postprocessing. CPU feature detection must
supply a valid token. The proofs do not establish machine-code correctness,
runtime performance or support for other SIMD instruction families.

## Checking release code generation

The streaming copies, XXH3, GC rank loops, SHA-256 and build-ID digest
kernels have code generation checks in `.github/workflows/simd-codegen.yml`.
They run nightly on main and for pull requests, not on pushes to main.
On x86-64 Linux with the release LLVM SDK, run

```sh
cargo test --locked --release -p bald-input-copy-hash -p bald-gc-pre -p bald-output-digest \
  -p bald-sha256 -p bald-output-bytes -p bald-output-strtab -p bald-input-name
NPM_RELEASE_PACKAGES=bald cargo run --locked -p bald-npm-release -- build linux-x64-gnu
python3 scripts/check-simd-codegen.py target/npm-artifacts/linux-x64-gnu/bald/bin/bald
```

The checker uses GNU objdump and nm on the linked binary. It needs function
symbols and works without AVX-512 hardware. The npm release workflow checks
both GNU and musl binaries. Avoid global CPU feature flags when reproducing
the build. Runtime detection selects the specialized functions.

### Name scans and GDB hashing on x86-64

The bounded NUL scanner caches a typed function pointer in a lock-free
atomic cell. Both SSE2 and AVX2 implementations must compare packed bytes
and extract a mask in their loops. The GDB hash widens each 16-byte block
into two vectors of eight terms, multiplies by the weights and adds the
two results. CI checks the linked fearless_simd kernels for these operations.

### Streaming copies on x86-64

The string table uses SSE2 for aligned chunks and ordinary copies for
other destinations. The large output copy loads four AVX-512 lines
before the first store. The fused copy hashes a full 1 KiB block before
streaming its corresponding lines. Interleaving loads with stores can
stall when the two buffers have equal or nearby offsets within 4 KiB
pages. Include unaligned inputs and destinations a few bytes ahead of
the source within their pages when timing changes. The checker looks for
full-width loads, non-temporal stores and a subsequent SFENCE on all
three paths. Run the tests on AVX-512F hardware to exercise the two
specialized paths. The hash tests compare against the reference XXH3
and check both the output bytes and their neighbors.

With Rust 1.100.0 the XXH3 loop needs a 512-bit accumulator between stripes.
Keeping the accumulator as an array throughout the loop produced pairs of
256-bit operations even though the streaming stores still used 512 bits.
The check looks for packed arithmetic in the block loop and POPCNT in both
rank loops. Compiler changes can alter instruction selection or loop layout.
If a check fails, inspect the named function with
`objdump -dC -M intel --disassemble=FUNCTION BINARY` and benchmark before
accepting a new pattern.

### SHA-256 and build-ID digests on x86-64

The SHA-NI path decodes each 64-byte input as four groups of four
big-endian words. The compiler combines the byte swaps in each group
into one PSHUFB. Taking the last three words from the previous group and
the first from the current one produces a PALIGNR. Moving the upper pair
into the low lanes for SHA256RNDS2 produces a PSHUFD. The checker looks
for all 12 schedule windows and 16 pair moves of each message, along with
the byte swaps, packed additions and SHA rounds. One loop hashes the input and
the padding. Two messages of one length, such as the pages that a Mach-O
signature covers, are hashed together in one loop, and the checker looks at both
`sha256_shani::<1>` and `sha256_shani::<2>`.

The AES and VAES paths borrow complete 128-byte blocks and cast their
values with bytemuck. No alignment requirement is imposed on the source
bytes. The scalar code still handles the remainder. The checker looks
for full-width reads with eight AES lanes or four VAES pairs per block.
These kernels have scalar comparisons and assembly checks. They are outside
the Lean proofs above.

With Rust 1.100.0 the array permutations produced identical SHA-NI
assembly in a linked ThinLTO benchmark on an AMD EPYC 9V74. Keep
`_mm_add_epi32` for the additions. Earlier array additions cost about
7% on 4 KiB inputs. Forcing inlining reduced that cost, but combining
array additions with the new permutations lost the PALIGNR instructions
and introduced extra loads and shuffles.

To compare the data handling across revisions, run the benchmarks on a machine
with SHA-NI, AES-NI and VAES. The dispatch benchmark uses VAES for inputs
of at least 1024 bytes on a supported x86-64 CPU.

```sh
cargo bench --locked -p bald-sha256 --bench digest -- 4096 8192
cargo bench --locked -p bald-output-digest --bench aes_lanes -- aes 1048576 256
cargo bench --locked -p bald-output-digest --bench aes_lanes -- dispatch 1048576 256
```

### SHA-256 and build-ID digests on AArch64

The native Linux ARM64 job runs the scalar comparisons and inspects
the optimized benchmark executables. It checks that `u32::from_be_bytes`
produces REV32 in the loop over the blocks, for one message and for two
together, with packed additions, hardware rounds and message schedules. The
rounds are written out, and nothing in the loop may be stored in memory.
Rebuilding lanes after array addition cost about 20% on Neoverse N2. An earlier
version looped over the rounds and kept its schedule in memory; unrolling that
one cost 20% there too. llvm-mca gives the present loop 98 cycles for a block on
that CPU, about what the dependent rounds alone take, and 114 for a block of
each of two messages. On ARM it was timed on an Apple M4 only.

The AES loop must load eight lanes and apply AESE, AESMC and XOR to each.
A Rust `u128` XOR compiles to a vector EOR. When the input ends on a
128-byte boundary, the direct return lets the compiler store all eight
lanes without reloading them from the stack. CI checks for this path.
The same hardware rounds handle the remaining lanes, zero-padding just
the last partial lane. On little-endian AArch64,
dispatch still requires AES support and at least 128 input bytes.
These checks, like the x86 digest checks, are outside the Lean proofs.

To measure the dispatch cutover, a partial lane, a nearly full block
and a full digest chunk, run on a CPU with SHA2 and AES enabled.

```sh
cargo test --locked --release -p bald-sha256 -p bald-output-digest -p bald-input-name
cargo bench --locked -p bald-sha256 --bench digest -- 4096 8192
for bytes in 127 128 129 255 256 4096 1048576; do
  cargo bench --locked -p bald-output-digest --bench aes_lanes -- dispatch "$bytes" "$((268435456 / bytes))"
done
```
