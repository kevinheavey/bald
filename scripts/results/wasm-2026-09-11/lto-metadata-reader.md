# Wasm LTO metadata reader (2026-09-12)

Changes: `cd20d49e` preserves the pinned LLVM revision when building from a
tarball; `92bda70e` adds a small adapter to LLVM's existing IR symbol-table reader.
Baseline Rust executable: `3094dea5`. This follows the
[incremental extraction change](lto-extraction-state.md).

## Outcome

Six samples per metric, three warmups, two RSS samples. CPUs 24–25, two
linker/worker threads, warm inputs, fresh outputs, no ThinLTO object cache.
Counters, elapsed time and RSS are separate runs, with alternating arm order.
Final measurements ran after builds and correctness tests finished. These are
bounded descriptive screens, not a formal ranking or acceptance gate.

| Captured C++ workload | Previous Bald | New package | SDK LLVM 22 LLD |
|---|---:|---:|---:|
| Full LTO | 1347.18 ms | 1239.11 ms | 1257.70 ms |
| ThinLTO | 1014.25 ms | 897.83 ms | 900.36 ms |

Whole-link time falls **8.02% / 11.48%**; user instructions fall **14.55% /
11.00%**. All counter samples report 100% running coverage. Output hashes match
between old and new Bald, and each arm retains the earlier head-to-head output
hash. All three arms pass Emscripten post-link and execute `answer=42`.

The input phase falls from 97.65 → 17.64 ms (full), and 98.08 → 18.09 ms (thin)
in phase preflights. The remaining majority is LLVM optimization/code generation.
The new medians are 1.48% / 0.28% below SDK LLD, but ranges overlap: full Bald
1231.18–1251.46 ms versus LLD 1251.08–1266.43 ms; thin Bald 888.66–900.35 ms
versus LLD 893.97–921.08 ms. The previous clear LTO deficit is substantially
closed on these workloads; this is **not** a decisive universal speed lead.

Follow-up: the [wider performance audit](comprehensive-lto.md) exposes a ThinLTO
loss at four/eight threads and with defaults. It also adds an A/A control for the
native shared-output warning below and records two unshipped experiments.

Peak RSS medians (two samples only) are full 125,146 → 124,890 KiB and thin
106,784 → 107,252 KiB. Do not interpret those small differences as a memory win.

## Why it is faster

The legacy C API constructs LLVM module/target state just to enumerate symbols.
The adapter uses LLVM's existing bitcode-container and IR symbol-table APIs,
which the resolution worker also relies on. Rust still owns selection, stored
names and resolution. There is no new bitcode decoder, thread pool, subprocess,
persistent metadata cache, or Python runtime dependency in linking.

The 16 KiB Linux adapter shares the package's existing LLVM runtime. It emits
only Wasm's definition/visibility fields through a versioned C callback; no LLVM
object handles cross the boundary. LLVM version and manifest paths are checked.
Missing tables, mismatched producer identities and module-count mismatches route
to the legacy reader. Older manifests, static SDKs and prebuilt-worker packages
also retain that reader. Declared-but-broken adapters fail before output writes.

The source tarball has no `.git`, so the previous LLVM build omitted its revision
from its internal producer name. Preserving the known source revision prevents
LLVM from upgrading otherwise matching compiler-produced symbol tables. A
three-sample environment-override diagnostic isolated that identity cost before
the actual rebuild; the shipped solution does not set that override.

## Controls and limitations

- 34 Rust unit tests pass, including direct metadata-field comparisons with the
  legacy reader on LLVM 18 and 22, wasm32/64, full/thin, weak/common/hidden symbols,
  local aliases, forced producer mismatch, truncation and subsequent valid reads.
  The differential test is wired into Linux package CI. Strict clippy passes.
- The final shared package passes 60 seeded runtime checks and 24 duplicate
  controls across native/full/thin, wasm32/64 and partial-link interoperability.
  The routed prototype also passed a larger 120/48 run. Earlier Node 20 stress
  execution failed on the reference linker's memory64 module because that
  harness does not supply its experimental flag; Node 24 passes.
- Relocation, both entry points, manifest failures, output preservation and
  legacy-manifest fallback pass. The isolated filesystem test passes 52 links
  without a host LLVM installation. Native macOS/MSVC execution was not tested.
- Retirement controls confirm two LTO rounds and identical outputs. Full/cold
  ThinLTO medians are 589.59 → 587.98 ms and 196.36 → 194.08 ms (three samples).
  Warm ThinLTO is 35.21 → 32.89 ms, 189,756,086 → 165,665,169 instructions and
  34,292 → 31,984 KiB (five samples). Cache hashes and mtimes remain unchanged.
- Twelve native controls retain identical bytes and instruction changes within
  about ±0.021%. One shared-output wall-time control remains inconclusive:
  39.33 → 40.36 ms initially; an eight-sample follow-up is 39.76 → 40.30 ms with
  overlapping ranges and +0.0008% instructions. This is a follow-up item, not a
  proven native regression or a claim that every native timing is unchanged.

Exploratory artifacts are retained separately in the bundle. The initial
`lto::InputFile` adapter/build variant regressed warm retirement; the final direct
table reader and shared-runtime build remove that regression. That fixture uses
the **matching** compiler revision: an early suggestion that its regression was
caused by older bitcode was incorrect. Producer-mismatch routing is tested
separately. Build-tree `llvm-config` silently chose static archives because the
compatibility symlink is installed only during LLVM installation. The final
package uses installed `llvm-config`, shares LLVM, and the packager now omits
the adapter for static SDKs. Static prototype timings are not the final result.

## Reproduction and ready-to-use package

[Raw results and replay scripts](lto-metadata-reader-records.tar.gz) include the
final three-arm comparison, backend/input/binary hashes, phase traces, retirement
and native controls, package manifest, isolation and resolution reports. The
scratch replay imports the earlier [head-to-head](linker-head-to-head.md) helpers.
Captured SDK inputs and their hashes remain the same as that comparison.

The validated package is copied, without replacing an existing installation, to
`target/dist/bald-wasm-metadata-20260912`. Use its `bin/bald-wasm` or `bin/bald
--wasm`, or select its `lib/bald/wasm-lto` directory with `--lto-backend` on the new
Rust binary. Replacing only the Rust executable while retaining an old backend
will not enable the fast reader.

Build normally with `cargo build --locked --release -p bald -p bald-wasm`, SDK
builder recipe 4, and `package-wasm-toolchain.py` using the **installed** matching
`llvm-config`. On this machine the corrected development SDK is
`/tmp/bald-wasm-lto-producer.fLQCYw/sdk`; the original backend remains untouched.
