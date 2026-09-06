# Blender Windows link optimization — 2026-09-06

Candidate `f6514330983f891bd857d25d347f15a63ee78e3d`, on `codex/windows-perf`.

Bald's median link time is **6.35% below ordinary RAD** on this Blender configuration. The paired 95% interval favors Bald. All 36 warmup and measured outputs passed validation.

| Linker | Median complete link time | Paired linker/Bald ratio | 95% bootstrap interval |
| --- | ---: | ---: | --- |
| Bald | 2.311850 s | 1.0000 | — |
| RAD | 2.468687 s | 1.0491 | [1.0113, 1.1236] |
| RAD, large pages | 3.742223 s | 1.6141 | [1.0390, 2.0167] |
| LLD | 3.364342 s | 1.4545 | [1.3929, 1.5315] |

Paired ratios above 1 favor Bald. Intervals resample whole measured rounds. [Full sample and identity metadata](windows-blender-f6514330-summary.json) retains every sample, execution order, artifact hash and tool identity.

Bald's prior scored median was 3.168702 s at `42b8a14c`; the new median is 27.04% lower. That historical difference is not a contemporaneous paired comparison.

Timing variability remains: Bald's measured range was 2.196959–4.334607 s, versus 2.400727–2.486033 s for ordinary RAD. Every sample, including Bald's slowest run, is retained in the summaries. The arithmetic means were 2.542948 s for Bald and 2.451179 s for RAD; the measured median lead does not establish a tail-latency win.

## Changes

- Load each repeated input path once and skip redundant archive indexing. Blender lists 496 file inputs but only 267 distinct paths; repeated archives previously caused roughly 8.50 GB of reads for 3.76 GB of distinct input content. Ordinary object occurrences remain intact, preserving duplicate-definition diagnostics.
- Use large pages for Windows allocator magazines when the account already has lock-memory privilege. Each magazine acquires its own reservation, and an ownership bitmap prevents unrelated mappings in the address window from being classified as allocator memory. Without large-page support or privilege, the allocator keeps its existing reservation and demand-commit strategy. Failed large-page requests fall back to ordinary pages.
- Reduce PDB type-grouping passes, shrink rank metadata, hash normalized records without unnecessary copies, and compare remapped records directly. Structural fingerprints still require exact record verification, with scalar fallback on collisions.
- Shrink COMDAT fallback metadata from 24 to 8 bytes per section without changing leader selection.

Windows requires large-page allocations to reserve and commit together; the magazine ownership design follows that API constraint. [Microsoft VirtualAlloc documentation](https://learn.microsoft.com/en-us/windows/win32/api/memoryapi/nf-memoryapi-virtualalloc).

## Validation

Native Windows checks passed: Clippy with warnings denied, 53 affected unit tests, 56 PE integration tests, and a second five-test allocator run with `BALD_LARGE_PAGES=0`. Linux checks passed: Clippy, 50 affected unit tests, 55 PE integration tests, formatting and diff checks.

Regressions cover repeated archives and ordinary-object duplicates, executable/PDB byte equality for repeated library lists, large-page ownership collisions, cross-thread allocation/free/reallocation, zeroing and alignment, exact PDB remapping and padding, forced fingerprint collisions, and grouping across batch boundaries. SQLite, ripgrep, Godot, Clang and LLD also passed native functional and live-debugger probes with the candidate. Their short before/after timing diagnostics favored the candidate, but they were not scored RAD comparisons.

## Method and retention

The scored Blender comparison rebuilds a clean committed candidate and uses eight measured rounds plus one warmup per arm. Every run emits fresh outputs and passes functional, source-breakpoint, typed-field and stack checks. The schedule balances run position and predecessor. No samples are discarded. Input and tool identities are checked before and after the run; timing includes the complete linker process, including exit. Compilation, runtime preparation, validation and hashing are outside the link timer.

Blender 4.5.3 is pinned to `67807e1800cc48cc7bff3c793525e1179a4d64ca`, with Windows dependency revision `a5426d2cc41dddeaea3dfa150c24798e02f757fc`. It retains full PDB generation, GC/ICF and Cycles, with LTO and incremental linking disabled. RAD is 0.9.28-alpha and LLD is 22.1.8. The host is Windows Server 2025 on a Ryzen 7950X, with 32 logical processors and 128 GiB RAM. Inputs use the OS warm cache. This establishes results for this pinned configuration, not all Blender builds or Windows systems.

The run started at `2026-09-06T19:14:12.125668+00:00` and finished at `2026-09-06T19:23:23.939267+00:00`. After completion, all **126 recorded artifacts**, totaling **41,641,090,552 bytes**, were rehashed and matched. Runtime support covered 18,396 paths backed by 511 distinct files; those hashes also matched. Native binaries and inputs remain on Windows; this repository stores result metadata.

Reproduce from an initialized native shell with prepared inputs:

```powershell
uv run --python 3.13 scripts/bench-windows-apps.py --only blender --rounds 8
```
