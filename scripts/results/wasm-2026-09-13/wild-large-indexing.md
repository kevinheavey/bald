# Direct archive-provider indexing and large-link parser follow-ups

This follows [validation and data sorting](wild-large-validation-layout.md).
The source baseline is `ca25d231`. Three additional changes are checked separately
before the combined optimized comparison.

## Adjacent CODE relocation chunks

When a relocation leaves the previous function body, try the immediately next
body before binary search. Keep the checked current-body range first, and retain
binary search for arbitrary ordering, gaps and invalid boundaries. This saves
about 3 ms on the large single-object link. All field, symbol, padding and overlap
checks remain enabled.

The first prototype tried this for every section kind and increased ripgrep's
instructions by 3.01%, exceeding the existing guard. The accepted version limits
the extra probe to CODE, whose compiler-produced entries commonly advance one
body at a time. Rust controls still use up to 2.82% more instructions and have
mixed elapsed results; this is a tradeoff, not a universal parser speedup. The
combined optimized comparison must assess it with the other changes.

The range oracle now covers additional adjacent regions, reverse ordering,
empty regions and field/header boundaries. Runtime preflights exercise the CODE
path and preserve every baseline output hash.

## Index archive providers by existing symbol IDs

Wasm already interns names into dense IDs. Its provider table now uses those
IDs directly instead of hashing them into another row-number table. The general
name-keyed MemberOrder adapter shares the same IdMemberOrder selection policy:
original member precedence, duplicate claims, discarded definitions and symbol
restarts retain their behavior. IDs outside the initial provider domain return
no provider; invalid construction domains return an error.

The final constructor revisits the caller's member-ID lists to size and fill the
flat provider rows, avoiding a second temporary (symbol, member) claim array.
The ordinary attribution below measures the first direct-index candidate before
that temporary-array removal. The final constructor is covered by the combined
optimized build, rather than being assigned those earlier timings.

The shared extraction tests compare both lookup adapters with full member scans
across cycles, discarded claims and varied root ordering. A new test covers
empty domains, out-of-range IDs, nonselecting inspection and replaced roots.

## Borrow validation handles in large serial links

Large explicit single-worker validation now uses the same borrowed resources as
the parallel path. Tiny modules retain the existing library fast path. Function
validation and structural diagnostic precedence remain the same. The five large
single-worker medians fall by roughly 0.6–1.0 ms; the four smaller controls are
essentially unchanged.

## Ordinary-release measurements

All arms are ordinary release builds without Rust PGO. Each before arm includes
the preceding accepted source changes. Elapsed medians are milliseconds:

| Change | Workload | Workers | Before | After | Instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| Adjacent CODE | large-code-partial | 8 | 101.885 | 98.793 | -0.94% |
| Adjacent CODE | large-code-archive-tail | 8 | 90.970 | 91.151 | -0.60% |
| Adjacent CODE | rust-ripgrep | 8 | 55.245 | 54.690 | +2.73% |
| Direct provider IDs | large-code-partial | 8 | 98.729 | 98.185 | -0.03% |
| Direct provider IDs | large-code-archive-tail | 8 | 91.358 | 85.166 | -2.39% |
| Direct provider IDs | archive-sparse | 8 | 5.654 | 4.814 | -15.66% |
| Direct provider IDs | rust-ripgrep | 8 | 55.908 | 54.086 | -0.46% |
| Serial borrowed handles | large-code-partial | 1 | 101.815 | 100.839 | -0.01% |
| Serial borrowed handles | large-code-archive-tail | 1 | 99.789 | 98.832 | -0.01% |
| Serial borrowed handles | rust-ripgrep | 1 | 89.882 | 89.856 | +0.20% |

The direct-ID candidate saves about 6 ms and 4 MiB on the eight-worker large
archive tail. It also improves sparse archives, which no longer pay for the
redundant hash table despite selecting few members. Eager and single-object
controls remain essentially unchanged by provider indexing.

The accepted screens preserve every before/after output hash and pass the
independent audits, including the instruction guard. The rejected unrestricted
hint's failed guard remains in its own records. Measurements use the unchanged
runner, eight samples per metric, two RSS samples, alternating arms, runtime
checks and fingerprints. CPUs 24–31 use the performance governor during timing
and are restored afterward; builds and tests do not overlap acceptance timing.

The final combined ordinary executable passes 15 shared extraction tests,
51 Wasm unit tests, 182 integration tests with nine dependency skips,
46 GC/type-reference tests per memory width, and 2,694 malformed cases with zero
failures. No final benchmark inputs are added to the PGO training corpus.

[Raw records](wild-large-indexing-records.tar.gz) retain manifests, samples,
patches, audits and logs under `bald-wasm-adjacent-relocs.Ql0xpx`,
`bald-wasm-dense-providers.1iJwou` and `bald-wasm-serial-validator.VfFBaK`;
combined correctness logs are under `bald-wasm-large-pgo.k3tmTz`.
Inputs remain the [ordinary](https://github.com/kevinheavey/bald/blob/fc16800948cddf8e9fa167b141d95cf937d56dd5/scripts/results/wasm-2026-09-13/wild-inputs.tar.gz) and [large](https://github.com/kevinheavey/bald/blob/fc16800948cddf8e9fa167b141d95cf937d56dd5/scripts/results/wasm-2026-09-13/wild-routing-inputs.tar.gz)
corpora. The subsequent optimized comparison measures the complete final batch.
