# Mold pin moved to 9fcf4a97 (2026-10-09)

`scripts/update-benchmark-linkers.sh` now pins Mold `9fcf4a97` (3.0.0 plus 69
commits, to 2026-10-09). It still named `b7d67b02`, although every benchmark
since 10-05 measured `8de38c35`.

None of the 69 commits changes a link pass's speed. Three change how Mold is
built: `fbf10d9c` compiles each crate as one codegen unit, `7daa95e0` adds
`-Cllvm-args=-addrsig` through `.cargo/config.toml` and links the release
build with `--icf=all`, and `cb8a30cf` relinks the distributed executable
with itself. `scripts/build-mold-pgo.sh` sets `RUSTFLAGS`, which overrides
`.cargo/config.toml`, so the PGO build gets the first and the `--icf=all`
link but not `-addrsig`.

## Old against new

PGO builds from `scripts/build-mold-pgo.sh` on devbox: `8de38c35` (sha256
`cf9d87ee...`, the binary of the 10-09 scorecard and captured-corpus run)
against `9fcf4a97` (`c7305bbb...`). Paired, order flipped each pair, default
fork mode, outputs on ext4, 95% t intervals:

| Workload | Threads | Pairs | New/old |
|---|---:|---:|---:|
| Chrome release x86-64 | all | 20 | 1.000 [0.988, 1.012] |
| Clang release | all | 20 | 0.996 [0.977, 1.015] |
| Blender release | all | 20 | 0.983 [0.956, 1.012] |
| TensorFlow release | all | 20 | 1.009 [0.995, 1.024] |
| Godot debug | all | 20 | 1.002 [0.990, 1.014] |
| ClickHouse release | all | 20 | 1.004 [0.992, 1.017] |
| Mold self-link (w6) | 4 | 40 | 0.985 [0.963, 1.008] |
| ripgrep debug (w10) | 4 | 40 | 0.994 [0.980, 1.008] |

Every interval contains 1. The 10-09 Mold rows in
[BENCHMARKS.md](../../../BENCHMARKS.md), measured with `8de38c35`, stand for
the new pin.
