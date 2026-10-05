# Mold README suite on the second host against Mold 3.0.0 (2026-10-06): 77 wins, no losses, all 84 cases

The same runner and corpus as the [10-05 run](../mold-qualification-2026-10-05-i9/README.md),
on the same Intel Core i9-14900K (Linux 6.17.0). Bald is the PGO build of
`b2178154` (sha256 `4ebdaf54...`). Mold is 3.0.0 (`8de38c35`, sha256
`3a55645e...`), built with `scripts/build-mold-pgo.sh` and Rust 1.99.0. Blender's
`libjack.so.0`, which this host lacks, came from Ubuntu's `libjack-jackd2-0`
1.9.21 through `--runtime-library-dir`, so every one of the 84 cases has a
result on this host for the first time.

Bald won 77 cases, lost none, and 7 were inconclusive. Geometric-mean
Mold/Bald is 1.341, against 1.338 over the same cases in the
[Mold 3.0.0 check](../mold-v3-check-2026-10-05-i9/README.md).

- libmergedlo debug, the narrowest win in the check (1.08-1.19), now wins
  1.15-1.77 after the `.gdb_index` changes (`5d3e7c74`, `b1b974d9`).
- Six of the inconclusive cases have Mold/Bald 1.16-1.21; outliers widened
  their intervals.
- ClickHouse debug with a reused output and fork (0.777, inconclusive) is
  bimodal: Bald took 1.5 s or 2.2 s, and 8 of 12 samples were slow.
  Investigation so far:
  - In the runner's reused-output cases, every slow Bald link directly
    followed a Mold link. Every Bald link that followed a Bald link was fast
    (1.48-1.59 s).
  - Bald's route records show the extra time in the resolve phase (500-880
    against ~245 ms), with 9-13 more CPU-seconds.
  - Profiles of slow links show the string-merge rescan starting ~300 ms
    late and the merge dedup taking about three times its usual CPU, on
    the critical path.
  - Compaction, reclaim and swap counters stay flat, and huge-page faults
    are equally low in slow and fast reused links.
  - The links run alone, back to back or through the runner's own launcher
    were not slow.
- TensorFlow debug with a reused output again took 8-15 s for both linkers
  (about 4 s fresh), as in the earlier runs on this host with full swap.

[All cases](cells.md), with the check's ratio beside each. The
[report](qualification.json) keeps every sample, round order and host control;
its resolved-input listing is reduced to per-arm file counts.
