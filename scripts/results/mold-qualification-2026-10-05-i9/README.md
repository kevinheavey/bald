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

## Quiet reruns of the inconclusive cases

The inconclusive cases came from intermittent slow runs on a shared host,
mostly of Bald (for example ClickHouse debug reused with fork: 1.5 s or
2.3 s). Alone or alternated with Mold through the runner's own launcher on a
quiet host they did not recur, and both linkers show such 2x outliers once
other work takes half the CPUs. The same build reran the affected workloads
on a quiet host ([a](reruns/rerun-a.json), [b](reruns/rerun-b.json),
[c](reruns/rerun-c.json); run b lost Chrome and TensorFlow debug to another
session's compiler, and the weekly fstrim overlapped part of run a):

| Case | Suite | Quiet rerun |
|---|---:|---:|
| ClickHouse debug reused, fork | 1.076 | 1.091 [1.051, 1.112] win |
| Godot debug reused, no fork | 1.146 | 1.151 [1.119, 1.178] win |
| PyTorch debug fresh, fork | 1.241 | 1.195 [1.165, 1.225] win |
| Chrome debug fresh, fork | 1.279 | 1.061 [1.033, 1.274] win |
| Firefox debug arm64 reused, fork | 1.272 | 1.284 [1.181, 1.306] win |
| TensorFlow debug reused, no fork | 1.143 | 1.540 [1.341, 1.643] win |
| TensorFlow debug fresh, no fork | 1.203 | 1.078 [0.943, 1.221] inconclusive |
| TensorFlow debug fresh, fork | 1.192 | 1.086 [0.944, 1.183] inconclusive |

Every other case in those workloads also won in the reruns. TensorFlow debug
fresh stays inconclusive: both linkers peak near 40 GB of resident memory on
this 125 GB host and swing 20% between runs. Timed alone, Bald took 4.3-4.5 s
against Mold's 5.5-6.1 s (user 75 against 95 CPU-s, system 19 against 48-53).

## TensorFlow debug after two fixes

The fresh-output TensorFlow cases stayed inconclusive because about one Bald
run in four took 5.5-5.8 s instead of 4.0 s, nearly always right after a
Mold link. Two causes, both fixed:

- Bald's output reservation stopped at the unmerged input (4.15 of 10.2 GB),
  so the write waited 198 ms for the final fallocate. It now also counts the
  deduplicated strings (`d053b865`).
- With the page cache full of the corpus, free huge-page memory after a
  giant link (about 7 GB) could not cover the link's working set, and
  advised faults stalled in compaction (~2,900 stalls, +800 ms). Bald now
  drops huge-page advice in that state (`2705bf45`); devbox, with ~26 GB of
  free huge memory, keeps it.

[Rerun](reruns/rerun-d.json) with the PGO build of those changes (before the
`fbd21ea5` profile retrain, same ELF code):

| Case | Before | After |
|---|---:|---:|
| TensorFlow debug fresh, no fork | 1.078 [0.943, 1.221] | 1.208 [1.170, 1.400] win |
| TensorFlow debug fresh, fork | 1.086 [0.944, 1.183] | 1.182 [1.068, 1.256] win |
| TensorFlow debug reused, no fork | 1.540 | 1.368 [1.163, 2.672] win |
| TensorFlow debug reused, fork | 1.421 | 1.858 [1.622, 2.128] win |

With these reruns every case on this host has a winning result.
