# Mold README suite on the second host after the merge-dedup work (2026-10-05): 64 wins, no losses

The same runner, corpus, `ld.lld` reference and Mold binary (`b7d67b02` built
with Rust 1.99.0, sha256 `24f550de...`) as the
[10-04 run](../mold-qualification-2026-10-04-i9/README.md), on the same Intel
Core i9-14900K (Linux 6.17.0). Bald is the PGO build of `02a6dd37` (sha256
`386d841c...`).

Of 72 cases with a result Bald won 64, lost none and 8 were inconclusive;
geometric-mean Mold/Bald is 1.359, against 1.171 over the same cases on 10-04.
Every inconclusive case has a Mold/Bald ratio above 1 (1.08-1.28) and a
confidence interval widened by outlier samples (TensorFlow debug's fresh and
reused links, ClickHouse and Firefox arm64 debug reused with fork, Godot debug
reused without fork, PyTorch and Chrome debug fresh with fork).

- The 10-04 losses now win: Clang debug fresh 0.95-0.96 -> 1.55-1.59, and
  ClickHouse debug reused 0.70-0.72 -> 1.17 without fork (1.08, inconclusive,
  with fork).
- The changes behind it (`bf556ae5..02a6dd37`): string-merge dedup results in
  scan order instead of scattered per-fragment records; a second 64-bit
  fragment hash so giant links identify duplicates by a 128-bit hash and
  length; table estimates from the scan; the undefined-symbol check skipping
  debug relocations; the merge rescan in short chunks; and giant links taking
  every physical core of this 24-core host.

Blender (no `libjack.so.0` on this host) and Chrome debug arm64 (Mold refuses
it) have no result, as before.

[All cases](cells.md), with the 10-04 ratio beside each. The
[report](qualification.json) keeps every sample, round order and host control;
its resolved-input listing is reduced to per-arm file counts.
