# Instruction-gate control moved to 72045fd2 (2026-09-29)

`scripts/perf-gate.sh` compares the current PGO build with a saved control.
The control was the PGO build of `c6c18374` (09-25), trained with a dense
profile. Since then the profile has been stored sparse (`llvm-profdata merge
--sparse`, so functions never run in training are optimized normally instead
of as cold) and retrained several times, and the CREL and ICF fixes landed, so
the old control measured a change of profile shape as well as of code. The new
control is the PGO build of `72045fd2` with the committed profile.

## Rebuild the control

```sh
git checkout 72045fd2
scripts/build-pgo.sh
sha256sum target/release/bald   # 0df5a9c80dc1985d4e7a85614bf507823503fb1da9e82792fddce9da7e825420
```

Saved on the maintainer's host as
`/root/reference-archive/bald-gate-control/bald-72045fd2`.

## A/A check

The control against a copy of itself, `RAYON_NUM_THREADS=1`, callgrind
instructions:

| Row | Control | Copy | Delta |
|---|---:|---:|---:|
| w1 | 43,666,764 | 43,666,793 | +0.00% |
| w5 | 51,430,032 | 51,434,565 | +0.00% |
| w6 | 450,681,622 | 450,687,606 | +0.00% |
| w8 | 555,937,468 | 555,937,723 | +0.00% |
| w10 | 618,814,853 | 618,816,865 | +0.00% |
| musl | 4,565,109 | 4,568,149 | +0.06% |
| w6null | 2,171,692 | 2,171,962 | +0.01% |

## W10 was recaptured

Absolute counts are not comparable with the 09-25 record. The W10 workload (a
Rust debug link of ripgrep) reads its 32 ripgrep rlibs from
`reference/ripgrep/target/debug/deps`, and that checkout was deleted during
disk cleanup on 09-29 because no script or document named it. It was cloned
again (ripgrep `3fce3b5b`, `ignore-0.4.33`, the newest commit before the
original 08-30 capture) and W10 was recaptured with the block from
`scripts/bench-setup.sh`. The rlib hashes changed, so the response file
differs from the old one (357 arguments against 356, the same 257 codegen
units), and the w10 count is about 3% above the old 601 million with no code
change behind it. The other rows are unaffected. The PGO profile was trained
on the earlier W10.
