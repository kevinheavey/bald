# Optimized worker, alias and decoder checkpoint

Source `cc29d056` wins 51/54 supported primary Wild rows, but four rows remain
unresolved after independent 16-sample checks. The primary automatic tail lead
does not override its failed confirmation, and the eight-worker tail loses its
previous lead on this build. The across-the-board objective is not complete.

| Unresolved row | Primary Bald / Wild ms | Independent 16-sample Bald / Wild ms |
|---|---:|---:|
| Archive-tail, 8 | 30.880 / 30.209 | 30.682 / 30.542, fail |
| Archive-tail, automatic | 30.413 / 31.101 | 30.481 / 29.790, fail |
| Ripgrep, 8 | 28.225 / 26.475 | Not rerun |
| Ripgrep, automatic | 27.210 / 27.130 | 27.127 / 26.424, fail |

The new near-tie on automatic ripgrep received one independent check; the
clear eight-worker loss was not rerun. No unchanged failed binary is measured
repeatedly until it wins. All three failed confirmations remain in the archive.

The binary SHA-256 is
`3150163d10afb7ab739334e795e23fd1b85a1aba4174e69902f1508b7ee361f1`.
Fixed-corpus PGO retains 29,501 unchanged function records and 18,416 fresh
records. The source fingerprint matches the committed build. Acceptance
fixtures remain held out; no global training profile is promoted.

Validation passes 105 Rayon unit tests on the identical repaired worker source,
89 Wasm unit tests, 185 integration checks (nine skips), 46 GC32, 46 GC64,
2,694 malformed-input comparisons and the 4 MiB private-output publication
check. All 56 paired before/after rows pass runtime preflight, output identity,
raw sample/median/counter checks and the 3% instruction guard. Maximum ratio:
1.004947852516827, on comdat-final at one worker.

| Paired before/after | Before ms | After ms | Instruction ratio |
|---|---:|---:|---:|
| Tail, 1 | 43.401 | 42.754 | 1.00059311 |
| Tail, 8 | 30.244 | 30.887 | 0.99447653 |
| Tail, 2 | 41.218 | 41.445 | 0.99442907 |
| Tail, automatic | 31.931 | 31.838 | 0.99495173 |
| Ripgrep, 1 | 42.171 | 42.265 | 0.99166266 |
| Ripgrep, 8 | 29.574 | 28.258 | 0.99198169 |
| Ripgrep, 2 | 37.000 | 37.125 | 0.99113476 |
| Ripgrep, automatic | 27.495 | 28.092 | 0.99094641 |

Instruction savings are present on parallel tail and ripgrep, but elapsed
results are mixed. The repaired worker state remains a correctness fix;
its low-latency scheduling can be tuned without restoring the faulty retry
state. Existing parallel A/A spread limits small elapsed claims, and the repair
does not establish a replacement calibration.

Primary rows retain eight elapsed/instruction samples and two RSS samples.
Pinned Wild `bfc64fd6da2812351e9b4047613cb2dbadcfa936` rejects the two
large-code-archive rows; they are explicitly untimed and excluded from 54.
There is no new LLD comparison. All timing is isolated from builds,
correctness, profiling and archive work.

`wild-sleep-aliases-pgo-records.tar.gz` contains 11 benchmark records / 115 rows:
56 before/after, 56 after/Wild including two untimed, and three independent
confirmations. It includes source/binary identities, manifests, raw samples,
build/training/correctness logs and publication checks. Binaries, build trees
and raw profiles are excluded. Readback verifies all samples, medians,
preflights, hashes and counters; no instruction guard fails.

Archive size: 3,836,675 bytes. SHA-256:
`1f4d7dd8c4cd8567be19ef0a8b4a0b1fb9692d68111f779de7a452ba2c64d08a`.
