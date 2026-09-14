# Optimized name, worker and layout checkpoint

Source `21f79294` wins 51 of 54 supported rows in the primary paired Wild
comparison. Independent 16-sample comparisons confirm archive-tail at eight
workers and pulldown at eight, and resolve the primary archive-dense loss.
Archive-tail automatic fails confirmation. Three gaps remain: ripgrep at eight
and automatic workers, and archive-tail automatic. The across-the-board goal
is not complete.

| Independent confirmation | Bald ms | Wild ms | Result |
|---|---:|---:|---|
| Archive-tail, 8 | 30.145 | 30.376 | Pass |
| Archive-tail, automatic | 31.179 | 30.665 | Fail |
| Pulldown, 8 | 11.544 | 11.636 | Pass |
| Archive-dense, 8 | 9.564 | 10.641 | Pass |

Primary ripgrep results are 28.873 vs 25.853 ms at eight workers and 27.739 vs
26.875 ms automatic. The shorter primary archive-tail automatic lead does not
override its failed confirmation. No unchanged reruns are used to erase losses.

The optimized binary SHA-256 is
`60df71258dc6b6ed0a3d5d941600860a59e159a07e6c44259e7ac01cb9fd33b4`.
PGO combines 29,501 retained records and 18,414 fresh records from the fixed
training corpus; acceptance fixtures remain held out. No global profile is
promoted. Correctness passes 89 Wasm units, 102 Rayon units, 185 integration
checks (nine skips), 46 GC32, 46 GC64, 2,694 malformed-input comparisons, and the
4 MiB private-output publication check.

All 56 paired before/after rows pass output identity, runtime preflight,
sample/counter checks and the 3% instruction guard. The maximum ratio is
1.0159210546651074 on comdat-final at one worker. Eight elapsed/instruction
samples and two RSS samples are retained per primary row. Wild rejects the two
large-code-archive rows; these are explicitly untimed and excluded from 54.
The Wild comparator remains pinned at `bfc64fd6da2812351e9b4047613cb2dbadcfa936`.
There is no new LLD comparison in this checkpoint.

Compared with the previous optimized Bald, archive-tail8 changes
31.673 → 30.565 ms. Ripgrep changes 42.520 → 42.233 ms at one worker,
29.045 → 28.934 ms at eight, 37.369 → 37.122 ms at two, and
28.974 → 27.314 ms automatic. Parallel A/A calibration previously showed
spread up to 5.13%, so small elapsed differences need cautious interpretation.

A fresh profile covers ripgrep and archive-tail at eight/automatic workers,
with eight traces and eight cycle replays per arm/combination. Bald input and
archive resolution together account for roughly 11.6–12.2 ms of traced wall
time on these cases. Ripgrep operator validation contributes about 9–10% of
sampled CPU; stripped-DWARF relocation validation about 5%. These profiles
identify further work; they are not controlled timing comparisons with older
profiles, and Wild phase labels are not equivalent.

`wild-frontier-layout-pgo-records.tar.gz` contains ten benchmark records and
116 rows: 56 before/after, 56 after/Wild (including two untimed), and four
independent confirmations. It also includes manifests, frozen identities,
build/training/correctness logs, profile traces and reports. Build trees,
binaries and raw perf files are excluded. Archive readback verifies all
sample/median/hash/counter/preflight checks and finds no instruction guard
failure. Timing is isolated from builds, correctness, profiles and archiving.

Archive size: 4,010,870 bytes. SHA-256:
`300d5c69c8e35863371c8539ec62d9018eec94091c816743565da0020ca8b42a`.
