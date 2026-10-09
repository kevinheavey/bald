# Mold README suite on the second host, retrained build (2026-10-04): 51 wins, 5 losses

The same runner, corpus, `ld.lld` reference and Mold binary (`b7d67b02` built
with Rust 1.99.0, sha256 `24f550de...`) as the
[10-03 rerun](../mold-qualification-2026-10-03-i9-rerun/README.md), on the
same Intel Core i9-14900K (Linux 6.17.0). Bald is the PGO build of `6b469500`
(sha256 `0d9de227...`, profile `b7a4cfb8...`), which adds the version-script
memo, the --gdb-index and COMDAT-time preparation settles, the fast
preparation hold, and a retrained profile. The run started at load 1.79 and
completed without compiler interference.

Of 72 cases with a result Bald won 51, lost 5 and 16 were inconclusive;
geometric-mean Mold/Bald is 1.171. Over the 71 cases the 10-03 rerun also
completed it is 1.163 against 1.167: level overall, with Bald's medians 0.5%
lower and Mold's unchanged.

- TensorFlow debug (fresh) moves from 0.93/0.88 to 1.05/1.01 and libmergedlo
  debug (fresh) from 0.95/0.98 to 1.03/1.10. Godot debug fresh now wins.
- Remaining losses: Clang debug fresh (0.96, 0.95), and ClickHouse debug reused
  (0.72, 0.70), where Bald's minimum (1.94-1.98 s) is unchanged and outliers
  raised its median.
- Clang debug reused without fork (0.657) rests on two samples, as the runner
  stopped that case early, both about 3.0 s. Run separately with alternating
  builds and their own reused outputs, this build and the 10-03 one were
  level on Clang and ClickHouse debug reused (medians +1.8% and +1.7%,
  minimums 2.22 s each and 1.98 against 2.01 s), so that case is not a
  regression of this magnitude.

Blender (no `libjack.so.0` on this host) and Chrome debug arm64 (Mold refuses
it) have no result, as before.

[All cases](cells.md), with the 10-03 rerun's ratio beside each. The
[report](qualification.json) keeps every sample, round order and host control;
its resolved-input listing is reduced to per-arm file counts.
