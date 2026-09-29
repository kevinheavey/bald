# Partial-link size change: speed check failed

Follow-up: [parser optimizations](application-parser-speed.md) preserve the
smaller bytes and bring combined instruction counts below this baseline in all
eight cases. Combined timings are mostly flat or faster; some individual final
stages still cost more. The original policy-only measurements below remain valid.

Measured 2026-09-12 at `f7fceeed`, using a production release build (ThinLTO,
one codegen unit). The smaller partial-linked applications are **not speed-neutral**.
Combined linker time increases by 0.9–2.5% in these eight cases, and user-mode
instruction counts increase by 1.3–2.3%. This does not meet the requirement that
size optimizations preserve link speed.

The [raw measurements](application-link-speed.json) contain every timing/counter
sample, per-stage results, input/library hashes, binary hash, and machine details.
Their `status: passed` means measurement/consistency checks completed, **not**
that the speed requirement passed.

## Method

Reused the native `-O2` application objects from the
[size measurements](application-size.md): zlib 1.3.2, Lua 5.5.1, and
nlohmann/json 3.12.0, with the same Emscripten/WASI toolchains.

The previous partial-link policy is exactly reproducible with
`--merge-data-segments`. The new policy uses the default. Both run the identical
release binary, so this isolates the default change, not compiler/build noise.
The flag is a benchmark control, not a proposed user-facing workaround.

- Capture actual compiler-expanded partial/final commands outside measurement.
- Time the linker directly; exclude compilation, Python driver startup,
  Binaryen optimization, compression, and application execution.
- Pin to CPUs 24/25 (two physical cores); two linker threads; warm filesystem.
- Three warmup pairs, 51 timing pairs, nine separate instruction-counter pairs
  per policy and application. Fresh outputs, deterministic randomized ordering.
- Include an A/A control using the previous policy again. Its combined-time
  medians differ by at most 0.34%; instruction medians by at most 0.016%.
- Count retired user-mode instructions with `perf`; require at least 99%
  counter coverage. All recorded counters have 100% coverage.
- Combined samples sum the two measured subprocess times in each pair;
  untimed output deletion and byte-hash checks are excluded. They are not
  whole compiler-driver or whole-build times.
- Verify stable output hashes across repetitions and identical A/A outputs.
  Snapshot explicit inputs and all candidate libraries in `-L` directories,
  and reject modifications during measurement.

## Results

Changes relative to the old merged partial-link policy; positive is slower or
more work. Ratios use medians of each metric, including paired combined samples.

| Application | Partial time | Final time | Combined time | Combined instructions |
|---|---:|---:|---:|---:|
| Emscripten JSON32 | +1.51% | +2.64% | +1.70% | +1.72% |
| Emscripten JSON64 | +2.52% | +2.91% | +2.49% | +1.72% |
| Emscripten Lua32 | +0.79% | +5.31% | +1.78% | +2.15% |
| Emscripten Lua64 | +0.71% | +5.27% | +1.72% | +2.10% |
| Emscripten zlib32 | +0.65% | +4.77% | +1.37% | +1.42% |
| Emscripten zlib64 | +0.51% | +4.84% | +1.38% | +1.32% |
| WASI Lua32 | +0.96% | +3.09% | +1.72% | +2.28% |
| WASI zlib32 | +0.49% | +1.98% | +0.91% | +1.58% |

For scale, JSON64's combined median increases from 80.100 to 82.096 ms;
WASI zlib32 increases from 12.956 to 13.074 ms. The absolute costs are small,
but the consistent counter increases and A/A controls do not support dismissing
the regression as noise. The existing generic 3% instruction-regression budget
would allow these combined results; that is not a speed-neutral acceptance bar.

## Disposition

No new production optimization is included with this report. Local allocation
changes (preallocating relocation buffers and borrowing unmodified chunks) were
tested but did not eliminate the regression; they were removed before commit.

The existing default is left intact because it also fixes premature data merging
in relocatable output and matches LLVM's default. Reverting it would restore
that compatibility limitation and lose the previously measured size savings.
This is an unresolved performance cost of that fix, not an accepted exception
to the user's speed requirement. Further size work should first address this
cost and repeat the same checks; do not hide it behind a new opt-in flag.

Direct links are unaffected by the default-policy change and were not timed in
this pass. This report makes no LTO, cold-cache, other-thread-count, or
whole-bundle build-time claim.

## Reproduction

Build `bald-wasm` from `f7fceeed` using `cargo build --release -p bald-wasm`.
Prepare the existing acceptance directory using the commands in the size report,
then run (select two available physical cores on the measurement machine):

```sh
taskset -c 24,25 python3 scripts/bench-wasm-partial-size.py \
  --applications /tmp/bald-wasm-size.IxeoAI/applications \
  --linker target/release/bald-wasm \
  --directory /tmp/bald-wasm-partial-speed-new-run \
  --report /tmp/application-link-speed.json \
  --samples 51 --counters 9
python3 scripts/test-bench-wasm-partial-size.py
```

The scratch directory must not already exist. `--before` optionally selects a
separate baseline binary for future implementation comparisons; the benchmark
then also verifies that the implementation preserves bytes under the new policy.
