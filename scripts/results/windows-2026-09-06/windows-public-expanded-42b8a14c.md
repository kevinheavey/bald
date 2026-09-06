# Public Windows workload expansion — 2026-09-06

Clang, LLD and Blender now have pinned native preparation recipes, reusable link captures and per-output runtime/debugger validation. These are public additions beyond Chromium, Godot, ripgrep and SQLite. They are not reproductions of RAD's access-restricted UE5/Fortnite chart inputs.

RAD leads all three new workloads. Bald takes about 5.2% longer on Clang and LLD, and 31.4% longer on Blender, which exposes the largest optimization opportunity in this expansion.

## First scored comparison

Bald revision `42b8a14c92ea64f582cf6cc9f7e8f7a1bdb7f0b1`. [Full timing and identity metadata](windows-public-expanded-42b8a14c-summary.json) retains every sample, artifact hash, tool identity, execution order and paired interval.

| Application | Bald | RAD | RAD large pages | LLD | Bald/RAD median time |
| --- | ---: | ---: | ---: | ---: | ---: |
| Clang 22.1.8 | 1.543915 s | 1.467648 s | 3.106387 s | 2.209856 s | 1.052× |
| LLD 22.1.8 application | 0.908528 s | 0.863686 s | 1.973272 s | 1.314089 s | 1.052× |
| Blender 4.5.3 | 3.168702 s | 2.411468 s | 2.983808 s | 3.370299 s | 1.314× |

The final column is greater than 1 when Bald takes longer. The LLD application is the program being built; the LLD arm is the installed linker used to build it.

| Application | Paired RAD/Bald ratio | 95% bootstrap interval |
| --- | ---: | --- |
| Clang 22.1.8 | 0.9547 | [0.9402, 0.9656] |
| LLD 22.1.8 application | 0.9519 | [0.9387, 0.9664] |
| Blender 4.5.3 | 0.7590 | [0.7391, 0.7872] |

Paired ratios above 1 favor Bald. Intervals resample whole measured rounds. Each of the four arms has eight measured rounds and one warmup. The eight-round schedule balances every arm's run position and preceding linker, including self-predecessors and round boundaries. No samples were discarded. Inputs use the OS's warm cache; this is not a cold-cache benchmark.

The comparison ran from `2026-09-06T17:21:03.053942+00:00` to `2026-09-06T17:38:38.805600+00:00` on the existing Windows Server 2025 / Ryzen 7950X host with 32 logical processors and 128 GiB RAM. RAD is 0.9.28-alpha; the compiler and LLD comparator are 22.1.8. Both RAD page modes remain visible. Build/runtime preparation and hashing are outside link timing.

## Workloads and compatibility

- Clang and LLD: LLVM `ca7933e47d3a3451d81e72ac174dcb5aa28b59d1`, optimized x64 native-object builds with the X86 target backend and full debug records. Optional zlib/zstd/libxml2 dependencies are disabled.
- Blender: `67807e1800cc48cc7bff3c793525e1179a4d64ca`, Windows dependency submodule `a5426d2cc41dddeaea3dfa150c24798e02f757fc`, release build with full PDB, Cycles retained, PCH/unity builds and precompiled GPU kernels disabled.
- All links retain GC/ICF and disable LTO/incremental linking. Captured commands are replayed with changed output locations and documented linker-specific controls.

The expansion required fixes for explicit manifest resource IDs, PE image-version spelling, optional executable import libraries, reuse of explicitly supplied default libraries, and bigobj headers/symbols/wide associative COMDAT references. The capture shim now preserves archive basenames so embedded default-library references remain valid. Supported MSVC advisory-suppression switches do not downgrade missing or malformed debug input errors.

Blender retains its external application manifest. Its private runtime assemblies use a verified cache on the output volume and ordinary hardlinked files in each sample directory. This preserves Windows activation-context checks and avoids cross-volume directory junctions. Every runtime support file is checked against the pinned capture before use and rechecked after validation.

## Validation and retention

All **108 samples**, including warmups, passed functional execution and live source/typed-field/stack checks:

- Clang compiled a C++ template fixture to optimized IR returning 42 and rejected a deliberate static assertion.
- LLD linked a fixture executable that returned 42 and rejected an undefined-symbol case.
- Blender created and subdivided a mesh and verified vector math in background mode.

After the run, all **270 recorded EXE/PDB/import-library/manifest files**, totaling **95,208,196,088 bytes**, were rehashed and matched. Runtime support covered **18396 paths** backed by **511 distinct files**; their content also matched. Native inputs and binaries remain on Windows; this repository contains source and result metadata.

Native checks reported 56 affected unit tests, 62 PE integration tests and 17 harness tests passing. Linux affected-unit and PE checks, Clippy with warnings denied, formatting and diff checks passed. New regressions cover wide-section bigobj objects both directly and in archives, associative section IDs above 65535, malformed/truncated records, timestamp-independent PDB identities, explicit default-library reuse, manifest IDs, executable import libraries, and runtime-cache integrity. Live application probes cover the exercised behaviors and do not establish exhaustive application or PDB equivalence.

## Reproduce

See [the Windows runbook](../../windows-perf.md#public-application-suite-beyond-chromium). After preparing the corpora in an initialized native shell:

```powershell
uv run --python 3.13 scripts/bench-windows-apps.py --only clang lld blender --rounds 8
```

Application sources compile only during preparation. Later comparisons link the preserved objects and libraries directly; the harness still builds a fresh Bald candidate.
