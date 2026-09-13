# Parse the native archive frontier in parallel

After [flat relocation storage](wild-flat-relocations.md), selected native
archive members still undergo full parsing one at a time inside resolution.
Bald now parses bounded batches on the worker pool already created for input
work. At most twice the pool's worker count is queued, and a batch needs at
least two members and 256 KiB of input. The next batch waits until the cache
empties. Single-worker, wrapping and mixed/bitcode links retain serial parsing.

Candidates are the first unselected providers of currently unresolved names.
Archive selection itself remains serial and unchanged. Parsing has no reporting
side effects; errors and traces are consumed only when the original selector
reaches that member. This matters when one member introduces a dependency on an
earlier member than another candidate already parsed by a worker. COMDAT and
symbol state are applied only after selection, just as before.

The regression exercises that new-dependency ordering with ordinary and thin
archives at one, two and eight workers. It checks successful runtime/output
identity and trace order, then corrupts two members' relocation targets without
breaking the initial symbol scan. The earlier newly discovered dependency must
win error precedence; the speculative member must not appear in traces, and an
existing output must survive. The regression also passes on the baseline.

## Ordinary-release attribution

Baseline is `41263fab`; both arms use ordinary release builds without Rust PGO.
Medians in milliseconds:

| Workload | Workers | Before | After | Instructions |
| --- | ---: | ---: | ---: | ---: |
| wasi-zlib | 1 | 4.766 | 4.766 | +0.00% |
| wasi-zlib | 8 | 6.208 | 6.283 | +1.87% |
| rust-pulldown-cmark | 1 | 17.547 | 17.561 | -0.01% |
| rust-pulldown-cmark | 8 | 19.031 | 18.381 | +0.95% |
| rust-ripgrep | 1 | 90.695 | 91.202 | +0.01% |
| rust-ripgrep | 8 | 71.629 | 55.505 | +0.43% |
| large-code-archive-tail | 1 | 110.043 | 109.799 | +0.00% |
| large-code-archive-tail | 8 | 108.872 | 96.278 | +0.09% |

Ripgrep improves about 23% at eight workers; the large archive tail improves
about 12%. Their single-worker times are essentially unchanged. Eight-worker
ripgrep RSS falls from 105.0 to 102.7 MiB, while the large archive grows from
74.6 to 75.3 MiB. This is bounded by queued member count, not a strict byte cap.

The 28-condition screen preserves every output hash and passes the independent
audit. The largest instruction increase is 1.87% on eight-worker zlib, whose
median is 1.2% higher. The change targets archive parallelism; eager, tiny and
single-partial controls mostly vary around unchanged instruction counts and
latency. The subsequent optimized comparison assesses the combined changes
against Wild and LLD; these source-attribution timings alone do not establish
competitive leadership.

Measurements use the unchanged runner, alternating arms, eight samples per
metric and two RSS samples, pinned CPUs 24–31 under the performance governor,
restored to schedutil afterward. Builds and tests run outside acceptance timing.
Runtime/structure preflights, binary/input hashes and full counter coverage are
retained. No large confirmation campaign was added.

Validation passes: 51 unit tests, 182 integration tests with nine dependency
skips, 46 GC/type-reference tests per memory width, and 2,694 malformed cases
with zero failures.

[Raw records](wild-archive-frontier-records.tar.gz) contain samples, manifests,
logs, patch, audit and the measurement invocation under
`bald-wasm-archive-frontier.jbhGMR`. Inputs remain the existing
[ordinary](wild-inputs.tar.gz) and [large](wild-routing-inputs.tar.gz) corpora.
