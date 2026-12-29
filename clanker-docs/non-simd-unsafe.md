# Non-SIMD unsafe Rust inventory

[The inventory](non-simd-unsafe.csv) lists 1,114 explicit `unsafe { ... }`
blocks across 247 crates and 318 files at
[`449238015f`](https://github.com/kevinheavey/bald/tree/449238015fd70ffd94550e9df223d85f0c155447).
The review looked for safe replacements that preserve performance.

## Dividing the review

Assign agents disjoint crates or paths to avoid overlapping edits. Use
`reason` to find related work and cite row IDs when reporting findings.
For example, IDs 720–746 cover two relocation write helpers and 25 callers.
Review those together. IDs 749, 752 and 753 have additional local guards.

From the repository root, list the 22 initial candidates with their locations
and suggested changes using Python's CSV reader.

```sh
python3 - <<'PY'
import csv
with open("clanker-docs/non-simd-unsafe.csv", newline="") as inventory:
    for row in csv.DictReader(inventory):
        if row["assessment"] in {"existing-safe-api", "isolated-codegen"}:
            print(row["id"], f'{row["path"]}:{row["line"]}', row["finding"])
PY
```

IDs refer to this snapshot. Lines and byte columns start at one. Several
blocks can share a line. Use the function and path to relocate a block on
a newer revision, or run `git show ccc1667ccd:<path>` to see the original.
The function field is empty when no enclosing function was identified.

## Reading the assessments

| Assessment | Blocks | Evidence or next step |
|---|---:|---|
| `existing-safe-api` | 7 | Owned values fit an existing safe wrapper that delegates to the same implementation. |
| `isolated-codegen` | 15 | Optimized examples showed no extra work. Verify in the real caller. |
| `partial-only` | 1 | One operation can move outside a block that still needs unsafe code. |
| `correctness-review` | 1 | Check the release-mode nonzero invariant in the public safe constructor at ID 433. |
| `inspect-next` | 7 | Specific idea with no performance check yet. |
| `shared-helper-review` | 33 | Review the helper contract with its callers. |
| `measured-tradeoff` | 3 | A trial rewrite added checks or slowed the bulk hash loop. |
| `boundary` | 586 | Foreign interface or mapping with no specific change proposed. Safe wrappers may exist. |
| `unassessed` | 461 | Classified by purpose only. |

Compiler comparisons used Rust 1.100.0 on x86-64 Linux with optimization,
including reduced examples and representative layouts. No end-to-end link
benchmark or cross-target comparison was run for this inventory.

## Primary reason

Each block has one manually assigned reason, even when it does several
things. Direct calls to OS mapping functions count under `ffi`. Mapping
wrappers and views count under `mapping`.

| Reason | Blocks | Purpose |
|---|---:|---|
| `ffi` | 376 | Direct foreign calls, including calls through function pointers |
| `abi` | 135 | Handles, callbacks, foreign data and symbol conversions |
| `lifetime` | 93 | Retained borrows, recovered references and lifetime conversions |
| `parallel` | 88 | Shared buffers, output ranges and scatter operations |
| `init` | 81 | Uninitialized storage and exposing initialized values |
| `mapping` | 79 | Creating, resizing or viewing memory mappings |
| `allocator` | 74 | Allocation, alignment, arena internals and teardown |
| `bytes` | 52 | Scalar loads, stores and copies |
| `lookup` | 34 | Unchecked indexing, unwraps and prepared lookups |
| `hardware` | 23 | Prefetch, page preparation, memory advice and scalar CPU features |
| `process` | 22 | Synchronization, shared state and process lifetime |
| `text` | 18 | UTF-8 and native path encodings |
| `lengths` | 16 | Arena allocations with previously validated lengths |
| `layout` | 13 | Representation changes and atomic views |
| `invariant` | 10 | Nonzero IDs and validated ranges |

The source scan covered production Rust under `crates/` across platforms.
It counted macro bodies as written, before expansion. It excluded tests,
proofs, benchmarks, build tooling, SIMD implementations and their dispatch.
It also excluded declarations such as `unsafe fn`, `unsafe impl` and
function pointer types. Counts measure source sites, with no weighting for
frequency, risk or number of operations within a block.

## Changes since the snapshot

The CSV still describes the snapshot, and is well out of date: a recount in
December 2026 found about 610 production blocks where it lists 1,144. All 33
`shared-helper-review` blocks and nearly all with a suggested change are gone.
Read the current code before planning from a row. A later pass removed ten more blocks:

- **Relaxed atomics for scattered `u32`s** (IDs 251, 253, 468, 490, 930, 931
  and 934). Allocate `zeroed_vec::<AtomicU32>`, store with `Relaxed`, then
  collect `into_inner`. The store is a plain `mov` plus a bounds check, and
  on x86-64 the collect only moves the vector header. ICF partitioning, GNU
  hash ordering and PDB deduplication matched the old code within the noise
  of an old-against-old control (four threads, up to a million items). The
  veneer planner's routes use the same pattern and were not timed. This
  needs a vector allocated for the scatter: `Atomic*::from_mut_slice`, which
  would cover borrowed `&mut [u32]`, is unstable in Rust 1.100.
- **Safe splitting.** Per-file cursor rows use `chunks_mut`, and the ascending
  ranges a reused output clears use `split_at_mut`. Neither was timed.
- **`GcFileEdges::built`** (ID 229) is safe to call. Its readers all index
  with bounds checks, so its conditions concern correctness, not memory.

Tried and rejected: splitting the PDB global record stream into contiguous
parts (IDs 932 and 933). With 400,000 publics and four threads, writing the
records took about 7% longer with 4,096-record parts and 4% with 512.
A second try with 1,024-record parts took about 46% longer with two threads
(four-thread runs were too noisy to rank). Also rejected: one checked
`occupant` accessor for the long-fragment merge table, which made growing the
table 8-9% slower.
`MaybeUninit::write_filled` would replace a few fill-then-assume blocks once
it is stable.

**Fixed: overlapping `&mut` to the output image.** The concurrent writers in
`bald-output`, Mach-O relocation and Mach-O optimization hints used to give
each worker `&mut [u8]` over the whole image. Their writes were disjoint, but
the references overlapped, which is undefined behavior. Workers now hold a
`bald_parallel_write::image::ImageMut`, which is indexed by file offset and
borrows only the range each access names. `SharedMut::as_mut_slice` is gone;
do not bring it back. `ImageMut` has no open-ended indexing, because
`image[at..]` would borrow bytes that belong to other workers.

The type does not check that workers stay apart, so that remains the caller's
claim in each `SAFETY` comment. To test it, record every range taken through
`ImageMut` and `SharedMut` per worker, then look for overlaps where either
side writes. Doing that over 50 of the end-to-end test targets checked about
19,500 parallel write passes (ELF, Mach-O relocation and Mach-O hints) and
found no overlap. A scripted `.got` that also holds `.got.plt` is the closest
case: the GOT writer borrows its whole section, which ends where the PLT
slots begin.

**Shared stable scatter.** `bald_bucket_sort::distribute_stable` is a safe,
parallel counting scatter that remembers each item's bucket, so a callback
that changes its answer cannot misplace a write. PDB global records use it in
place of their own copy. Against that copy, with 2 and 4 threads, one million
records took 30-40% less time and 100,000 took 18% less to 4% more; the whole
hash stream took 3-12% less. Do not
move these two over without a new idea, as both reuse a buffer or a compact
category table:

- `bald-pe-section-order`'s radix pass: 57-74% slower at a million
  contributions, and 14-25% slower when written as safe split slices. That
  pass is gone since 2026-12-29: `bald_bucket_sort::few::sort_by_few` sorts by
  the few keys there are, with the placing loop of this crate.
- `bald-output-reloc-order`'s partition: 19-123% slower at a million records.

Mach-O section copies now split the image by output section, and ARM thunk
naming decodes each winner's rank instead of scattering names. Both are safe
code with the same parallel units. `bald_layout_placement::apply_folds` stays
unsafe: splitting by file would run one large LTO object's folds serially.

**Filling a reserved tail in parallel.** `bald_fill_regions::append` and
`append_pair` replace the repeated "reserve, split the spare capacity, fill,
`set_len`" sequence. A callback must return its region filled, and only
`Region::finish` makes that value, after checking the count. DSO key lists,
dynamic symbol names, Mach-O link-edit data and string tables, large PDB
streams, large type streams and extraction rows use it. Dynamic symbol names,
Mach-O string tables, PDB streams and a model of the extraction rows measured
level; the other three were not timed. Two places keep their own copy because the helper made them slower:

- `bald-eh-frame`'s fragment list: 3-7% slower.
- `bald-symbol-insertion`'s keys and entries: 10-20% slower when the parts
  hold about 20 symbols, level at 200.

**Fixed: a lazy relocation table could outlive its rows.**
`LazyRelocations::decoded` took the storage as an argument and kept the rows'
address without a lifetime. The type is covariant, so safe code could view a
table at a shorter lifetime, decode it into a storage that then died, and read
the dead rows through the original. The one production caller always passed the
object's own storage. The table now holds its storage. A raw address kept
behind an erased lifetime must come from something the same value borrows.

**Packed slices, resolver slots and callbacks.** Three changes confine unsafe
code to one place each:

- `bald_global_name::ShortBytes` keeps a pointer and its 32-bit length in one
  packed 12-byte value, so reading it back is safe. It replaces `NamePtr`,
  whose callers passed the length to an unsafe getter. `Global`, `MergeWrite`
  and `DedupEntry` keep their sizes.
- `bald_parallel_write::atomic_u32s` views a borrowed `&mut [u32]` as relaxed
  atomics. Symbol resolution uses it for each file's global slots.
- `bald-lto`'s callback context holds ordinary `&mut` references. Only
  `with_active_context` dereferences a raw pointer. Its closures must not call
  back into the plugin, because a nested callback would borrow the same state.

Linking 300 and 1,609 Rust libraries took the same time as before within the
noise of the runs (about 2.5% for the smaller link), with identical output.
CREL decoding, where one `assume_init_ref` now serves both record forms, also
measured level.

**Not done: a safe wrapper for read-only file mappings.** About 55 sites map a
file with `Mmap::map`. A safe function would hide the condition, not meet it:
another process can still change or truncate the file, and each site's `SAFETY`
comment gives its own reason why that does not happen.

**Standard types in place of raw calls.** Windows code uses `OwnedHandle`,
`std::io::pipe`, `File` and the standard streams' `as_raw_handle` where it
called `CreatePipe`, `ReadFile`, `WriteFile`, `CreateFileW`, `GetStdHandle`
and `CloseHandle`. The early-exit handoff was compared with the old code under
Wine: same output and exit codes, and the first process still returns while its
worker lives. `OutputRange` has only a checked constructor, serial and parallel
arena prefaulting keeps its store with `black_box`, and the CTF and
STABS edits retain their section overrides through one function.
`UninitVec::prefault` had no callers and is gone. ELF links of 60, 300 and
1,610 Rust libraries showed no difference from the old code, with identical
output; the largest was noisy (medians within 0.2% over 94 rounds).

**One reader per LLVM export.** `bald_dynamic_library::exports` holds the
signatures several crates used to repeat. `RuntimeString` reads the version
and identity strings, `RuntimeSymbols` reads libLTO's runtime-symbol list
(LLVM 19's is unusable), and `callback_parts` decodes a helper callback's
state and bytes. `optional_symbol!` is the one cast from a looked-up address,
and `symbol!` uses it. The gold plugin's version query borrows a
`DynamicLibrary`, not a raw handle. The C API code generator reads modules
through `bald_llvm_lto_core::Module`. It already holds the LLVM turn, which is
not re-entrant, so it calls `parse_metadata_within`; `parse_metadata` there
would wait for ever. Each runs a few times per link or once per module.
LLVMgold links of 40 generated C modules, with the relink cache off, took the
same time as before (full LTO 0.98 s, ThinLTO 0.34 s) with identical output.
The C API route was not timed.

**Smaller removals.** Resolution finds the archive-name table through
`bald_input_policy::Published`, a chain of set-once slots, where it used to
turn a saved address back into a reference. The rows beside it still use
addresses. `CacheHeader::decode_prefix` lets the output seal read the cache's
header, not map the whole file. Windows output and map names split as UTF-16
units, so they keep unpaired surrogates without unchecked `OsStr`
conversions. Duplicate blocks now share one function for section
overrides (`Overrides::retain`), AArch64 erratum images, PE archive maps and
Windows `0` settings. None runs more than once per link or per edited object,
and links were not timed.

Tried and rejected: reading files that are now mapped. Comparing a replayed
artifact through a 64 KiB buffer was quicker than a mapping up to 64 KiB, but
took 12-31% longer at 1 MB and 45-60% longer (about 5 ms) at 64 MB, the size
kept for replay. `bald-elf-equiv` opens images near 1 GB, mostly debug data, so
it keeps its mapping too. The version script's shared classifications keep
their anonymous mapping: `zeroed_vec` would have Bald's allocator clear up to
32 MB on one thread on Linux, 2 ms for Chrome.

Tried and rejected: zeroed slots in the long-fragment merge table, which make
its two `assume_init_ref` calls safe. Filling 32 tables with Bald's allocator
took 14-127% longer up to 1,024 entries of capacity, 23% at 4,096 and 3-8% at
16,384. It was level only at 100,000.

**Read block by block.** A pass over the 515 blocks left at `162398c65a`
removed 31, leaving 484:

- `AlignArena` builds every block through `ArenaBlock::mapped` or
  `ArenaBlock::heap`. `Mapping::anonymous` exists on Windows too, stocked
  blocks keep their owning `Reservation`, and `DropHead::drain` is safe
  because it takes `&mut self`: `link_drop` already requires what it needs.
- `bald-lto` keeps claimed modules as slices or `Arc`s, where it used to save
  bare pointers beside lengths. The section policy returns the module it
  rebuilt and no longer keeps it itself.
- `bald_llvm_lto_core::Owned` creates and releases every libLTO generator and
  the modules of the shared context. `Module` now also releases the LLVM turn
  last; it used to dispose a private context just after releasing it.
- libm loads through `DynamicLibrary::system`. `script_parent` and
  `sysroot_rest` return `Cow`, owned only on Windows.
- `SharedMut::copy_from_nonoverlapping` had no callers.
- Four of the 31 are only merges or shared calls: three for the Windows jobserver's
  two handles, one for the Wasm metadata readers.

These run once per arena block, script, module or link. Linking 60, 300 and
1,200 Rust libraries gave identical output and level times. The smallest link
first looked 6% slower; over six fresh copies of each binary the gap was 0-1%,
with copies of one binary up to 7% apart, and it runs 1.2% fewer instructions
on one thread. LTO links were tested, not timed.

Read and kept in that pass: `bald-output-renamed`'s rollback record, which a
signal handler reads and `bald_par::Mutex` would touch thread-locals there;
`SeededOnce`, whose union keeps `FragMap` at 64 bytes; `Definitions::cell`,
whose map must stay covariant; and `clonefile` on macOS, where the safe
`fclonefileat` needs the source opened first. Prefetching becomes safe when
`core::hint::prefetch_read` is stable.

**Header readers.** Six mappings only served a few tables of a file, and now
read those ranges through `bald-file-ranges`, whose `Ranges` trait also covers
bytes in memory: GCC's LTRANS partition headers, the configured plugin's
`DT_NEEDED`, the output's CTF check, the renamed-input checks (two) and the
PDB identity check. That leaves 478 blocks. The crate forbids unsafe code.

Medians, mapping against reading: checking a 1 GB executable for CTF 47 and
10 us, for a FILE symbol 13 and 3 us, and a 16 MB PDB's GUID 14 and 10 us. At
20,000 functions in sections of their own the two ELF checks were 565 against
650 us and 505 against 550 us, a 1 GB PDB took 1.0 against 1.1 ms, and the CTF
check of a 39 KB object took 7 against 16 us. Reading one section header table
in a single buffer, or each section's first bytes alone, was 2 and 11 times
slower than mapping at 20,000 functions, so both are read in pieces.

Tried and rejected with them: reading the CTF source list whole, 45% slower
at 1 MB and 8-10 times slower (35 ms) at 64 MB, and for the same reason the
output's own CTF section; and, again, comparing a replayed artifact in
pieces, still slower at 64 MB.

**Looked at and left.** Most remaining raw `libc` calls have no safe wrapper
in `nix` or `rustix` that keeps their behavior; read the comment beside each
first. Veneer binning could use `distribute_stable` only by first copying
every call into one flat list. Filling resolver shards with placeholder
globals would remove three blocks but write each 48-byte global twice.
Neither was timed.

**Miri.** Running crates' tests under Miri with tree borrows found two places
that read a pointer back from an integer, losing its provenance:
`bald-dso-definitions` kept record addresses as `usize`, and `bald-input-name`
kept a function pointer in crossbeam's `AtomicCell`. Both now use `AtomicPtr`;
the NUL scanners compile to the same instructions as before. A CPU level in an
`AtomicU8` with direct calls would save a block there, but was up to 11% slower
on short names in a noisy run, so it was not kept.

Of 287 tests in 35 crates, 241 passed: 208 as they are and 33 in a scratch
copy with smaller inputs or stubbed system calls. 29 were still running after
five minutes, and 15 need something Miri lacks, mostly starting processes. The
other two, in `bald-memory-advice`, unmap the ends of a mapping. Linux allows
that, but Miri models a mapping as one allocation. `bald-parallel-write`'s 20
tests also pass. `bald-alloc-pages` and `bald-output-early-map` have no tests
to run on Linux, and the report in `bald-thread-reservoir`'s tests is about
`nix`'s `prctl` getter.

For `bald-bumpalloc` the scratch copy used a 256 MiB region instead of
`getrlimit`, no `MAP_NORESERVE`, no `madvise`, and tests that check every
4,099th byte. Run each test in its own process with a time limit, or one slow
test hides the rest:

```sh
MIRIFLAGS="-Zmiri-tree-borrows -Zmiri-ignore-leaks -Zmiri-disable-isolation" \
  cargo +nightly miri test -p <crate> --tests -- --exact <test>
```

## Sanitizer and Miri audit, December 2026

**Fixed.** Each has a regression test, or an existing test that fails under Miri
without the fix.

- Dynamic-table writers (byte order, relocation sort, APS2) took whole output
  sections, although an input section named `.rela.dyn` or `.dynsym` follows the
  linker's table there and is copied by another thread. s390x links came out
  with that input's bytes swapped. They stop at `linker_contents` now.
- The GOT writer borrowed all of `.got` beside the thread that clears the lazy
  TLSDESC slot. No wrong output is known.
- ICF's mapped target table and the version-script memo stored atomics through
  `MmapMut::as_ptr`, which comes from a `&[u8]`. Use `MmapRaw` for a mapping that
  is written while shared.
- A second full-LTO link in one process called libLTO's freed code generator:
  the shared `LTOContext` keeps its diagnostic handler. Each generator now has
  its own context.
- LLVM reads the symbol table its own producer wrote without checking it.
  `bald-llvm-irsymtab-check` must run before LLVM opens a bitcode input.
- After the parent has returned, a build may rewrite an input in place (rustc,
  llvm-mc and cp do) while the child still has it mapped. The SIGBUS now ends the
  child quietly. Before the parent returns, a rewrite that shortens the file ends
  the link with an error that names it: see "a safe wrapper for read-only file
  mappings" above.
- A plugin's fatal message ended the process with `exit`, which destroyed LLVM's
  globals under its other backend threads: about one failing ThinLTO link in
  eight lost its plugin host to a crash. `abandon` runs no exit handlers.
- `abandon` took the staged directories out of their lock before removing them,
  so a second failing thread could end the process first and leave them behind.
  Both it and the plugin's `fatal` now hold their lock until the process ends.
- An output that is also a mapped input was truncated before it was read where
  the file could be neither leased nor renamed (another user's writable file, or
  a bind mount): the link succeeded with that input's data gone.
  `bald_output_rename::is_mapped_input` refuses it.

**Covered by the second run.** Unsafe code, atomics, mappings and FFI changed
between 816f7b38c0 and 4cd1383618 were read. The end-to-end suites ran under both
sanitizers at 83097f7791, with all of `incremental_pe`. Cold and incremental links
of generated and Rust inputs, in every format and with 2 to 16 threads, ran under
both at 83097f7791 and 86f4b50b80, as did the unit tests of 26 crates that write,
map or share memory at the latter. The fuzz corpora were replayed under ASan. Miri
ran the crates with unsafe code at 68a0a5fede, with smaller inputs where they had
timed out. The last two entries under "Fixed" are what this found; there were no
other memory errors or data races in Bald.

**Not covered.**

- Code for macOS and Windows hosts was only read.
- LLVM is not instrumented, so races inside it, or between it and Bald, can be
  missed.
- Miri ran no test to the end in the crates whose tests all need calls it lacks
  (`bald-output-early-map`, `bald-output-lease`, `bald-output-unmap`,
  `bald-pe-image-buf`, `bald-input-splice`, `bald-relink-store` and others), and
  timed out on some single-threaded tests with large inputs (version scripts, Wasm
  snapshots, SHA-256, the PDB global symbol index).
- Changes after 86f4b50b80 were read but not run.

**How to repeat it.** Three things hide bugs or break the runtime, so change them
in a scratch worktree, never here:

- `bald`'s global allocator: use `std::alloc::System`.
- `mold-mimalloc-sys`'s `override` feature: remove it from every `Cargo.toml`. It
  replaces `malloc`, and ASan crashes at startup.
- `bald-arena-core`: neighbours in an arena are all addressable. Pad
  `rounded_valid_arena_size` and poison the padding with
  `__asan_poison_memory_region`; unpoison a mapping before it is unmapped.

Build with `-Zsanitizer=address` or `thread`, `-Zbuild-std` and `--target`. Cargo
gives build scripts the same C flags as the target, so instrument C through a
compiler wrapper that looks at `OUT_DIR`. Set `log_path`: the forked child's
stderr is `/dev/null` once the parent has returned. The end-to-end tests run
unchanged with the sanitized binary in place of `target/<profile>/bald` (build it
with `test-hooks`, from the same commit: some tests decode Bald's caches with their
own copy of the code). ThreadSanitizer reports races wholly inside `libLLVM.so`,
which is not instrumented: `ManagedStatic` and the remove-on-signal list
synchronize with atomics it cannot see.

To swap the binary, list the tests once (`cargo nextest list --message-format
json --list-type binaries-only`, and `cargo metadata`), then hard-link the
sanitized one over `ci-test/bald` and run nextest with `--binaries-metadata` and
`--cargo-metadata`: Cargo does not run, so nothing puts the plain one back. Give
the tests 10 minutes, and `incremental_pe` 50 under ThreadSanitizer. Use
`detect_leaks=0:handle_segv=0:handle_sigbus=0` for ASan, and
`history_size=4:handle_sigbus=0:report_thread_leaks=0` for ThreadSanitizer.

First see each sanitizer report a deliberate bug. ThreadSanitizer finds a race
only when the threads overlap, and then not every time: a bare race was reported
in 23 of 36 runs. Repeat links at several thread counts.

These reports and failures are not Bald's:

- `crossbeam-deque` races on its job slots: a thief reads one before it knows that
  it may, and drops what it read (see `Buffer::read`). Suppress
  `race:crossbeam_deque::deque`; a report makes the link exit with 66.
- "Signal handler spoils errno" in `on_interrupt`: the signal it raised again ends
  the process when the handler returns.
- Tests that cap the address space, count `madvise` calls or preload a `sigaction`
  fail. Tests that run as another user fail unless that user can write to
  `log_path` and read the suppressions file.
- Tests of impossible allocations need `allocator_may_return_null=1`.
- Miri does not fill in `statx`'s spare words, and rejects unmapping part of a
  mapping. It also has no shared file mappings, leases, `posix_spawn` or
  `sfence`, so the crates that write outputs are left to the sanitizers.
