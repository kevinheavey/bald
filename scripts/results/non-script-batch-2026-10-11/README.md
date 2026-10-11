# Larger non-script bug-fix batch

This batch fixes three production correctness defects, a scaling defect, and
two defects in the verification tools. Linker-script support changes from other
agents were merged unchanged.

* Mach-O dead stripping lost a keep annotation when it appeared on a losing
  weak definition. The selected weak definition is now rooted, and partial
  output merges `N_NO_DEAD_STRIP`. Strong overrides retain their own policy,
  matching LLVM. Pinned strong/local definitions keep their direct-root path.
* Wasm dynamic export collection used the visibility of every input copy,
  allowing a public losing weak definition to expose a hidden winner. It now
  uses the selected definition and reuses that resolution for root collection.
* Wasm partial output ORed hidden visibility from losing definitions and
  declarations into the winner. It now preserves the winner's visibility while
  continuing to merge explicit-export and retention flags.
* Wasm partial output searched all symbols for each named export, making large
  export lists quadratic. Lists larger than eight exports now index the first
  symbol for each function once. Small lists keep their allocation-free scan.
* The PE test harness mistook a failed `wine --version` process for an available
  runner. It now requires a successful probe. Wine is blocked by the host's
  sandbox; PE runtime execution was unavailable.
* The PE differential comparator treated optional disassembler symbol-name
  annotations as semantic differences. It now removes those annotations before
  inserting address-based identities, and rejects failed disassembly. Changing
  an entry function's return value from 42 to 43 still produces a mismatch.

Source commits are `988d12e4` (Mach-O retention), `666845f4` (Wasm visibility and
export indexing), `117896e5` (verification tools), and `97886ed2` (resolution
reuse). Merge `d46d013c` includes upstream main `08f4f8e6`, including the
linker-script agent's metadata fixes and an ARM hashing adjustment.

The merged fix reports 226 passing integration tests: 82 Mach-O, 90 Wasm, and
54 PE. Wasm tests execute their output in Node. Native-only Mach-O tests return
early without a macOS SDK; PE execution is skipped because Wine is unusable.
Clippy passes for all six affected crates, all targets, with warnings denied.
Formatting, crate size (613 first-party crates), wildcard-import and whitespace
guards pass. The production correctness regressions fail on the old release.

Wasm visibility tests cover function and data definitions, public/hidden weak
copies, strong overrides, hidden declarations, both input orders, direct links,
one/two Bald partial stages, and LLVM/Bald producer/consumer combinations.
LLVM 18 writes malformed metadata in a second partial stage that
its own final linker rejects, so its producer checks stop after one stage.
LLVM 18 also drops export-name aliases in its own partial output; named-export
checks instead use Bald's partial output and both final consumers. The export
index is checked at 8/9/4,096 entries and with multiple aliases for one function,
including a weak first alias overridden by a strong definition.

Mach-O retention checks run on arm64 and x86_64, with/without annotations,
weak/strong winners, both input orders, and one/two partial stages. Direct LLVM
controls corroborate the model. LLVM does not implement Mach-O `-r`.

Two ELF audit waves are clean. The initial wave at the previously saved release
covers 3,719 ICF cases, 4,485 retained-relocation cases with 91,603 records, and
526 partial-link cases with 3,156 executable images. The fresh wave on the
merged candidate covers 1,890 ICF cases, 2,242 retained-relocation cases with
45,914 records, and 268 partial-link cases with 1,608 executable images.
These combine independent models, reference linkers and execution. No ELF bug
was confirmed outside the excluded scope. The corrected PE comparator agrees
with LLVM on all 500 random cases and eight semantic cases; these are structural
checks without runtime execution.

The performance baseline and candidate are canonical releases built in the
same worktree and target directory. The baseline is main
`08f4f8e674de3107faf13bda78543429e205473e`; the candidate is
`97886ed254827d1a2d341797e1b8664c22349ef1`. Both include the same upstream
changes. The initial measurement command transcribed the baseline SHA suffix
incorrectly. Retained metadata records that argument and the correction from
Git; the baseline binary and all samples are unchanged.

`reproduce.py` constructs twelve valid, byte-identical output workloads:
ordinary final/partial links in both formats, 256 pinned Mach-O weak definitions
in final/partial links, 256/4,096 Wasm dynamic exports, and 8/9/4,096/16,384 Wasm
named exports in partial links. Before timing, Node checks every modeled Wasm
function name and return value, Mach-O symbol counts are checked, and three
Callgrind profiles run for each arm. Incorrect baseline regression outputs
are checked separately and never timed as valid outputs.

Each workload uses a fixed 3,000 balanced AB/BA pairs, warm inputs, fresh
outputs, disabled cache and one worker. Every invocation drains children and
checks its output hash. The 1% latency margin uses Holm correction at suite
alpha 0.025. An inconclusive comparison permits a fresh fixed 4,000-pair
confirmation at alpha 0.025, without pooling or early stopping.

These measurements cover Linux cross-linking on this host, rather than native
macOS or Windows latency or every possible workload.

All twelve workloads clear the 1% latency margin after Holm correction; no
confirmation run was needed. The largest point increase is 0.325%, with a
95% interval of 0.043% to 0.607%, for 4,096 dynamic Wasm exports. Named-export
partial links improve by 2.006x at 4,096 functions and 6.246x at 16,384. The
largest instruction increase is 0.476%; the corresponding large named-export
instruction counts fall by 71.38% and 90.98%.

| Workload | Candidate / baseline latency | 95% interval | Instruction change |
| --- | ---: | ---: | ---: |
| macho-ordinary-final | 0.996295 | 0.990704–1.001918 | +0.021% |
| macho-ordinary-partial | 0.995670 | 0.990019–1.001353 | +0.005% |
| macho-pinned-weak-256-final | 1.000811 | 0.997750–1.003881 | +0.167% |
| macho-pinned-weak-256-partial | 1.000496 | 0.996823–1.004182 | +0.115% |
| wasm-ordinary-final | 0.998958 | 0.995032–1.002899 | +0.003% |
| wasm-ordinary-partial | 0.999432 | 0.995643–1.003235 | +0.005% |
| wasm-dynamic-256 | 1.000958 | 0.997044–1.004887 | +0.337% |
| wasm-dynamic-4096 | 1.003248 | 1.000431–1.006074 | +0.476% |
| wasm-named-8-partial | 0.995213 | 0.991462–0.998979 | -0.008% |
| wasm-named-9-partial | 0.998937 | 0.995148–1.002741 | -0.017% |
| wasm-named-4096-partial | 0.498478 | 0.496941–0.500020 | -71.376% |
| wasm-named-16384-partial | 0.160111 | 0.159486–0.160739 | -90.985% |

The measured candidate was subsequently merged with upstream's evidence-only
commit `5494e62a` into `c35d45e6`. `merge-code-identity.json` records identical
Git objects for all production crates, manifests, lockfile, build recipe and
benchmark helpers. The table belongs to measured revision `97886ed2`; the later
merge does not change the measured code.

`measurements.raw.json.gz` retains all samples and pair orders; `measurements.json`
is the compact report. `validation.tar.gz` retains fixtures, outputs, final
Callgrind profiles, build/test/audit logs and the originally recorded raw
measurement metadata. `validation.json` lists archive member hashes, checks and
limits. Exploratory artifacts include deliberately failing baseline outputs,
LLVM metadata failures and rejected hypotheses; they are not additional passing
tests. The initial PE differential log records comparator false positives; the
fixed comparator log records the final clean result.

To reproduce performance, build both revisions sequentially with the same
`target` directory and `scripts/build-release.sh -p bald`, saving each release
binary before changing revisions. With both saved binary paths:

```sh
python3 scripts/results/non-script-batch-2026-10-11/reproduce.py \
  /path/to/baseline/bald /path/to/candidate/bald \
  --baseline-revision 08f4f8e674de3107faf13bda78543429e205473e \
  --candidate-revision 97886ed254827d1a2d341797e1b8664c22349ef1 \
  --rounds 3000 --output /tmp/non-script-batch-reproduction.json
```

The harness constructs its artifacts in `/tmp/bald-large-batch-perf-2026101107`;
use a fresh host or preserve that directory before reproducing. It requires
Clang/LLVM 18, Node, Valgrind, taskset and the repository benchmark helpers.
