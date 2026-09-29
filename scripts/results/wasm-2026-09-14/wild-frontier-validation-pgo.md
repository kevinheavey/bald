# Optimized frontier and validator checkpoint

Source `e6c9521d` passes the complete 56-row paired instruction guard and wins
50/54 supported primary Wild comparisons. An independent 16-sample check
resolves the small primary archive-dense8 loss: Bald 9.917 ms versus Wild
11.328 ms. The three earlier gaps remain unresolved:

| Primary comparison | Bald ms | Wild ms |
|---|---:|---:|
| Ripgrep, 8 workers | 29.322 | 26.091 |
| Ripgrep, automatic | 28.372 | 25.139 |
| Archive-tail, automatic | 31.102 | 29.469 |

No unchanged failed comparison is rerun until it wins. Archive-dense primary
was 9.891 vs 9.812 ms; its one independent confirmation is retained alongside
that primary loss. Previously established leads remain primary wins on this
build. The across-the-board objective is not complete.

The optimized binary SHA-256 is
`db116359beffcad2ce42312aefe7abc0c2b7181d6102f98cb9a1bf7179f3b989`.
Fixed-corpus PGO retains 29,501 unchanged function records and 18,416 fresh
records. The build fingerprint matches the committed candidate; acceptance
fixtures remain held out and no global profile is promoted.

Correctness passes 89 Wasm unit tests, 185 integration tests (nine skips),
46 GC32, 46 GC64, 2,694 malformed-input comparisons and the 4 MiB private-output
publication check. The unchanged Rayon implementation retains its earlier
validation; no new Rayon unit run is claimed here.

All 56 before/after rows pass runtime preflight, output identity, raw
sample/median/counter checks and the 3% instruction guard. The maximum
instruction ratio is 1.0042849429688208, on mostly-dead8. Primary rows retain
eight elapsed/instruction samples and two RSS samples. Two large-code-archive
rows unsupported by pinned Wild are explicitly untimed and excluded from 54.
Wild remains `bfc64fd6da2812351e9b4047613cb2dbadcfa936`; there is no new LLD comparison.

Compared with optimized source21, tail8 changes 30.525 → 29.721 ms and
ripgrep8 29.007 → 28.518 ms. Automatic tail changes 30.213 → 30.591 ms and
automatic ripgrep 28.326 → 28.669 ms. Ripgrep1 changes 42.361 → 42.250 ms
and two workers 37.453 → 37.243 ms. Unlike the ordinary screen, optimized
ripgrep instructions rise 0.41% at one worker and 0.26% at eight; all stay within
the guard. These mixed results do not establish a general elapsed improvement.
The prior paired parallel A/A spread of up to 5.13% still limits small timing
claims. Timing is isolated from builds, correctness and archive work.

`wild-frontier-validation-pgo-records.tar.gz` contains nine benchmark records
and 113 rows: 56 before/after, 56 after/Wild including two untimed rows, and
one independent confirmation. It includes manifests, source/binary identities,
raw samples, build/training/correctness logs and publication results. Binaries,
build trees and raw profiles are excluded. Readback verifies every recorded
sample, median, hash, counter and preflight check, with no instruction guard
failure.

Archive size: 3,781,291 bytes. SHA-256:
`742de1f2e92d68fe99429e75e2f923ad50dd6172c9514099810606fa04931057`.
