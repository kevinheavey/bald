# Reuse unchanged PE archive extraction after default libraries

The PE driver retains the exact ordered extraction result when an appended
library cannot change any previous archive lookup. The first provider for an
already indexed symbol remains first. A newly indexed provider invalidates the
result if extraction previously looked up that symbol and found no provider.

All failed lookups are retained, including symbols subsequently defined by
another selected member. Keeping only final undefined symbols would be unsafe:
a newly available provider can change earlier member selection and duplicate
symbol diagnostics. Entry changes, added eager objects, and the initial pure
object shortcut still force fresh extraction. Default-library discovery remains
one library at a time with the existing directive and exclusion order.

## Native Windows results

Baseline production Rust matches `81e7f447` and the retained `1ce20c28` build.
Each application had one warmup pair followed by four AB/BA pairs, full PDBs,
fresh functional and live debugger checks, and independent output rehashes.
These are Bald-only development diagnostics with as-is OS caches, not new RAD
scores or evidence about tail latency. No build or heavy audit overlapped links.

| Application | Baseline median | Candidate median | Baseline mean | Candidate mean | Candidate wins |
| --- | ---: | ---: | ---: | ---: | ---: |
| clang | 1.246353 s | 1.228483 s | 1.245459 s | 1.229126 s | 4/4 |
| godot | 1.106705 s | 1.095635 s | 1.112130 s | 1.095568 s | 3/4 |
| blender | 2.157050 s | 2.141653 s | 2.154865 s | 2.146649 s | 3/4 |
| lld | 0.768772 s | 0.767418 s | 0.768784 s | 0.768532 s | 2/4 |
| ripgrep | 0.110393 s | 0.110610 s | 0.111823 s | 0.110055 s | 3/4 |
| sqlite | 0.043552 s | 0.043108 s | 0.043550 s | 0.043209 s | 2/4 |

Clang improved in all four pairs (median 1.43%, mean 1.31%); Godot improved in
three (median 1.00%, mean 1.49%). Their mean archive-related phases fell by
24.851 ms and 25.250 ms respectively. The other whole-link results are broadly
flat at this sample size; ripgrep's median increased 0.20% while its mean fell.
LLD saved 16.097 ms in archive phases without a consistent whole-link gain.

Per link, the candidate skipped eight extraction passes on Clang and LLD, five
on Godot, three on SQLite and one on ripgrep. Blender still requires all eight
passes, so this optimization does not address its remaining repeated work.
All 24 measured baseline/candidate PDB pairs were byte-identical.

## Correctness and retained evidence

The candidate passes 87 Linux and 89 native Windows PE integration tests,
plus 14 archive/driver unit tests on each host. Formatting and Clippy on both hosts
pass. The new regression compares explicit and default libraries for
both lookup orders when a member supplies a definition omitted from its index;
one order must report a duplicate and the other must succeed. Existing tests
also cover primary/fallback replacement, late directive conflicts, eager default
objects, entry inference and malformed lazy members.

All 60 native outputs from the paired suite passed fresh runtime and debugger
validation. Temporary artifacts were independently rehashed before audited
reclamation. Scored outputs are preserved. Raw logs, reports, sources and tools
remain private; compiled Windows workloads remain on Windows.

Chromium also passed a fresh native runtime and live debugger check, with pinned
input/context checks and independently audited reclamation of its three outputs.
Its single 22.452 s link is a correctness screen, not a performance comparison.
The report remains at `D:\bald-workloads\perf-validation\default-library-reuse-chromium`.

Paired reports are under `D:\bald-workloads\.bald-iteration\pairs`:
`20260907-114431-374399` and `20260907-114845-320058`.
The final build/screen report is `runs/20260907-114403-051354`.
Private local notes, logs and the source patch use `/tmp/bald-default-reuse*`.

Tool SHA-256 identities:

- Baseline: `2cec8132708267c2592141957ed39832f2385c26f2b54dec9f97b179bfc71836`
- Candidate: `8697fbe5ec58733801ff4eb0644a766ae9c64def787c110bf572cf7f88d3903a`
