# PE DLL metadata RVAs and raw section extents

Commit `4017c15eb725fad8d70df1a888e8858616feb9f6` corrects direct-DLL import
reading outside linker-script support. The previous reader bounded all export
tables and strings by the advertised export directory range, required that
directory to occupy a section, and used only VirtualSize for section extents.
It rejected DLLs that the loader controls execute successfully.

Four retained layouts exercise the resulting behavior:

* A 40-byte advertised export directory points to tables and strings beyond
  that range. The directory's range identifies forwarders; its members are
  independently mapped RVAs.
* A directory in file headers points to export tables in a section.
* A section's export name table points back to a name stored in headers.
* Sections with zero VirtualSize still provide initialized raw data, including
  the directory and data exports. Mapping/classification uses the larger extent.

The reader caches the export-table section and borrows its raw bytes. Header
and cross-section references use a cold mapping path; section lookup uses
binary search without another mapping allocation. Choosing the name-table
section once also keeps header directories with conventional section tables on
the cached path. Reads remain bounded by physical file bytes, declared raw sizes
and SizeOfHeaders. Existing truncation/ordinal/overrun checks still pass, and
the new header-name test rejects a NUL terminator outside the declared headers.

The [Microsoft PE specification](https://learn.microsoft.com/en-us/windows/win32/debug/pe-format)
describes independent export-table RVAs, increasing section VAs, and raw sizes
that may exceed virtual sizes. The zero-VirtualSize and header layouts also
have concrete Wine loader controls; no native Windows runtime claim is made.

The final integrated candidate is merge
`7a4f8841619396cc2b68eee2ea283bc290a1e066`, compared with main
`55d8fc352595f500110d1ff298a779c28c3c0583`. Both arms use
`scripts/build-release.sh -p bald -p bald-pe`, the same worktree/target and no
PGO. Binary hashes and build logs are retained. `build-code-identity.json`
records the production diff and identical manifests, build recipe and benchmark
helpers. Source stayed unchanged after the integrated release build.

An earlier comparison of `4017c15e` against `e1a7d570` cleared all twelve
workloads, with a largest point increase of 0.389%. Main subsequently gained
startup/SIMD optimizations. That comparison remains separately under
`pre-integration/`; final builds and all correctness/performance checks were
repeated against the updated main. A second comparison (`dcaa52f4` against `38260764`) also cleared all twelve
workloads, with a largest point increase of 0.527%; it remains under
`integration-38260764/`. Main then gained response-stream retention during
dynamic plugin handoff, requiring a final rebuild and comparison. The reader
crate has the identical Git object throughout. Samples are not pooled.

Fourteen reader unit tests and 37 related integration tests pass: six
direct-DLL, eighteen export, nine i386 and four import tests. The new integration
test executes all four layouts on both x64 and i386 under Wine. The previous
ordinal, forwarder, custom-section and GNU-compatible tests remain passing.
Clippy runs all reader targets with warnings denied.

`verify-regressions.py` preserves eight canonical release fixtures. Each baseline
link refuses the modified DLL. The baseline's earlier link against the original
DLL and LLVM's explicit-import-library link independently execute against the
modified DLL and return 42. Both candidate frontends then link the DLL directly
and return 42. All 32 executions pass; checksums are cleared after fixture edits.

`check-malformed.py` uses seed `2026101203` for 1,024 bounded metadata mutations,
each attempted by both frontends. All 2,048 invocations finish without crashes
or hangs; 866 succeed and 1,182 reject. Every failed link preserves an existing
output sentinel. Mutations may remain valid: acceptance is recorded and is not
treated as a runtime-correctness result. Inputs and per-case outcomes are saved.

Twelve performance workloads cover ordinary PE links and direct-DLL inputs with
64 or 4,096 exports, on x64 and i386, through both frontends. The benchmark uses
valid, byte-identical baseline/candidate outputs. Before native timing, all 24
arm images and LLVM's explicit-import-library controls execute under Wine and
return the modeled value 42. Three Callgrind profiles per arm are retained.
The refused baseline regression images are never timed as valid outputs.

Native timing uses CPU 0, matched-length executable paths, warm inputs, fresh
outputs, one worker, disabled cache and fixed timestamps. Each workload uses
3,000 fixed balanced AB/BA pairs. Every invocation checks exit status,
descendant drain and output hash. A 1% latency margin uses Holm correction at
suite alpha 0.025. An inconclusive case permits a separate fixed 4,000-pair
confirmation at alpha 0.025, without pooling or early stopping. Measurements
cover Linux cross-linking, not native Windows latency or all possible inputs.

Reproduction requires clang, lld-link, Valgrind and Wine; the Rust integration
test additionally uses both MinGW toolchains. Run the timing harness without
Python isolated mode to import repository benchmark helpers. Choose an allowed
CPU on the host.

```sh
python3 scripts/results/pe-dll-rvas-2026-10-12/reproduce.py \
  /tmp/repro/base /tmp/repro/cand --baseline-revision 55d8fc35 \
  --candidate-revision 7a4f8841 --work-dir /tmp/repro/inputs --cpu 0 \
  --phase profile --output /tmp/repro/measurements.raw.json
python3 scripts/results/pe-dll-rvas-2026-10-12/validate-runtime.py \
  /tmp/repro/measurements.raw.json --wine-prefix /tmp/repro/wine \
  --output /tmp/repro/runtime-validation.json
python3 scripts/results/pe-dll-rvas-2026-10-12/reproduce.py \
  /tmp/repro/base /tmp/repro/cand --baseline-revision 55d8fc35 \
  --candidate-revision 7a4f8841 --work-dir /tmp/repro/inputs --cpu 0 \
  --phase timing --runtime-validation /tmp/repro/runtime-validation.json \
  --output /tmp/repro/measurements.raw.json
```



All twelve workloads clear the 1% latency margin after Holm correction. No
confirmation run was needed. The largest point increase is
0.399% (bald-x64-dll-64).

| Workload | Candidate / baseline latency | 95% interval | Instruction change |
| --- | ---: | ---: | ---: |
| bald-x64-ordinary | 1.003119 | 1.001985–1.004254 | -0.001% |
| bald-x64-dll-64 | 1.003992 | 1.002482–1.005505 | +0.197% |
| bald-x64-dll-4096 | 1.003185 | 1.002215–1.004156 | +0.543% |
| bald-pe-x64-ordinary | 0.999748 | 0.998347–1.001152 | -0.002% |
| bald-pe-x64-dll-64 | 0.998902 | 0.997605–1.000201 | +0.208% |
| bald-pe-x64-dll-4096 | 0.997937 | 0.997569–0.998305 | +0.546% |
| bald-i386-ordinary | 1.002825 | 1.001778–1.003873 | -0.001% |
| bald-i386-dll-64 | 1.003189 | 1.002164–1.004215 | +0.201% |
| bald-i386-dll-4096 | 1.002008 | 1.001610–1.002407 | +0.518% |
| bald-pe-i386-ordinary | 0.998702 | 0.997223–1.000183 | -0.002% |
| bald-pe-i386-dll-64 | 0.999118 | 0.997773–1.000464 | +0.208% |
| bald-pe-i386-dll-4096 | 0.999087 | 0.998713–0.999460 | +0.520% |

The compressed raw report retains all 36,000 paired measurements and their
balanced orders. Performance/runtime archives retain all generated fixtures,
72 Callgrind profiles, eight release regression layouts, 1,024 mutation
inputs and logs. Both manifests record per-member and archive hashes. Linker
binaries and Wine prefixes are excluded; DLLs and generated PE images remain.
Clippy, formatting, crate-size, wildcard-import and Git-size checks pass.

The final source push incorporates evidence-only upstream commit `553670d1`.
`merge-code-identity.json` proves that the complete crates tree, manifests,
build recipe and benchmark helpers remain identical to measured merge
`7a4f8841`. The published source merge is `444e8253`; no source rebuild or
additional measurements are needed for that documentation-only integration.
