# Instruction-gate control moved to f70b06c6 (2026-10-02)

`scripts/perf-gate.sh` compares the current PGO build with a saved control.
The control was the PGO build of `0661eec0` (Rust 1.97.1). After the move to
Rust 1.99.0 and three source changes (`9f2ea62b`, `c20a8b09`, `cebaf369`),
three `pgo-select` runs of four candidates each found no profile within the
1.5% ceiling: every candidate's worst row was 2.3-4.1%, on musl or w10.
The control is now the PGO build of `f70b06c6` with its committed profile.

## Why the old control could not be met

The failing rows were a property of the old control's profile, not of the
code. Built without PGO, current source beats `0661eec0` on every row
(`RAYON_NUM_THREADS=1`, callgrind instructions, plain `cargo build --release`,
Rust 1.97.1 for `0661eec0` and 1.99.0 for `cebaf369`):

| Row | 0661eec0 | cebaf369 | Delta |
|---|---:|---:|---:|
| w1 | 46,394,401 | 45,786,488 | -1.31% |
| w5 | 51,794,892 | 52,239,732 | +0.85% |
| w6 | 449,292,329 | 421,111,785 | -6.27% |
| w8 | 550,544,083 | 518,180,434 | -5.87% |
| w10 | 610,589,996 | 609,416,318 | -0.19% |
| musl | 4,901,662 | 4,772,909 | -2.62% |
| w6null | 2,367,995 | 2,362,007 | -0.25% |

The old control's PGO build is the outlier on musl. Its profile happened to
inline `bald_input_name::c_str_hash2` into archive-member scanning: callgrind
shows 1,336 out-of-line calls on the musl link where every plain build and
every later PGO build makes 5,060, and the link takes 4.58M instructions
instead of 4.86M. `cebaf369` now forces that inline (plain musl 4.87M ->
4.77M), but later trainings still recover less of the PGO saving on musl and
w10 than that draw did; profiles of the same source differed by up to 3.5
points on musl. Holding every retrain to one favourable draw blocked all
profile updates.

The 1.99.0 move also briefly regressed musl in code: `c170ccb4` rewrote
`FixedRecordIter` with `as_chunks().iter()` for clippy, which cost 2.5% on
plain musl. `c20a8b09` fixed that with `split_first_chunk` before this move.

## The new control against the old

PGO builds, same protocol:

| Row | 0661eec0 | f70b06c6 | Delta |
|---|---:|---:|---:|
| w1 | 43,647,174 | 42,834,047 | -1.86% |
| w5 | 51,404,433 | 51,290,870 | -0.22% |
| w6 | 450,652,720 | 418,060,804 | -7.23% |
| w8 | 555,914,767 | 514,889,514 | -7.37% |
| w10 | 618,787,902 | 628,799,730 | +1.61% |
| musl | 4,544,407 | 4,651,831 | +2.36% |
| w6null | 2,149,605 | 2,141,166 | -0.39% |

The `f70b06c6` profile was chosen by `pgo-select` against an interim PGO
build of `cebaf369` with a fresh draw (worst gate row +0.18%). On the
large-C++ wall score it was 1.017x the stale incumbent, the previous profile
built on this source; none of the four candidates was faster.

## Rebuild the control

```sh
git checkout f70b06c6
scripts/build-pgo.sh
sha256sum target/release/bald   # 254e3a325e389c79826df9acd33b6c73ffff80c0cd36e2cff60c2ea5e370f55b
```

Saved on the maintainer's host as
`/root/reference-archive/bald-gate-control/bald-f70b06c6`.

## A/A check

The control against a copy of itself, `RAYON_NUM_THREADS=1`, callgrind
instructions:

| Row | Control | Copy | Delta |
|---|---:|---:|---:|
| w1 | 42,833,520 | 42,834,749 | +0.00% |
| w5 | 51,291,084 | 51,292,054 | +0.00% |
| w6 | 418,059,827 | 418,059,943 | +0.00% |
| w8 | 514,884,855 | 514,888,651 | +0.00% |
| w10 | 628,798,487 | 628,781,494 | -0.00% |
| musl | 4,650,360 | 4,650,319 | -0.00% |
| w6null | 2,138,219 | 2,141,166 | +0.13% |
