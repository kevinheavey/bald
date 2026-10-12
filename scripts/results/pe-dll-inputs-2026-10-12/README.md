# PE DLL-input correctness and performance

Source commit `0d9f0a23255482731b67ac9c96b1b957a1335e63` fixes three
direct-DLL import defects outside linker-script support:

* Export names were matched to address-table entries by name-table position.
  Sparse or reordered ordinals could classify a function as data and omit its
  callable thunk. The reader now follows each name's ordinal-table index,
  including aliases sharing a slot. Import hints still use name-table positions.
* Forwarded functions whose export strings occupy `.rdata` were classified as
  data. Forwarder RVAs now retain code-import thunks rather than being treated
  as local data addresses.
* Data exported from custom sections was classified as code. Bare data
  references then read a jump thunk's instruction bytes: the retained baseline
  returns 255 instead of 42. Data classification now follows section permissions
  rather than three conventional section names.

Ordinal/address bounds are validated instead of silently substituting a zero
address. A sorted section-range index avoids scanning every section for every
export; the additional index allocation is per DLL, not per export. Forwarders
provide no local code/data type information, so they retain the existing default
code-import behavior used for forwarders in `.edata`.

These cases follow the [Microsoft PE export table specification](https://learn.microsoft.com/en-us/windows/win32/debug/pe-format#the-edata-section-image-only).
They deliberately correct GNU ld compatibility behavior where copying its
classification rules would produce an invalid link or wrong runtime value.
Existing GNU-compatible direct-DLL tests remain passing.

The baseline is main `4163efbd86678e23a7936beb676a477926a83184`. Its canonical
release binaries were built at `059eeecd24fc5aaba35d46dc845145758fed0983`;
`baseline-code-identity.json` proves identical production crates, manifests,
build recipe and benchmark helpers. The candidate uses the same canonical
`scripts/build-release.sh -p bald -p bald-pe` recipe and target directory,
without PGO. All binary hashes are retained. No source changes followed the
candidate release build; the later i386 test-fixture correction changes tests
only.

Validation includes ten reader unit tests and 36 PE integration tests: five
direct-DLL tests, eighteen export tests, nine i386 tests and four import tests.
Wine execution runs outside the sandbox that otherwise blocks Wine. The new
integration test covers all three defects on both architectures, comparing
direct DLL inputs with explicit import-library inputs.

`verify-regressions.py` preserves six post-fix release fixtures (three defects
on each architecture), proves each baseline failure and executes four candidate
controls per fixture: both canonical frontends, each using the DLL and its
explicit import library. All 24 candidate executions return 42. Function
reproducers disable auto-import to check the missing callable thunk directly;
the custom-data case uses the MinGW runtime's normal auto-import support.
LLVM 18's i386 DEF parser incorrectly prefixes a forwarder's DLL name with `_`;
the fixture uses a command-line export to preserve the intended target name.

Twelve performance workloads cover ordinary PE links and direct-DLL inputs with
64 or 4,096 exports, for x64 and i386, through universal and standalone PE
frontends. Only valid, byte-identical baseline/candidate outputs are timed.
Before timing, `validate-runtime.py` executes all 24 arm images plus LLVM's
explicit-import-library controls under Wine; every image returns the independent
modeled value 42. Three Callgrind profiles per arm precede native measurement.

Timing uses CPU 0, matched-length executable directories, warm inputs, fresh
outputs, one worker, disabled cache and fixed timestamps. Each case uses 3,000
fixed balanced AB/BA pairs. Every invocation verifies status, descendant drain
and output hash. The 1% latency margin uses Holm correction at suite alpha
0.025. An inconclusive case allows a separate fixed 4,000-pair confirmation at
alpha 0.025, without pooling or early stopping. These are Linux cross-linking
measurements; they do not establish native Windows latency or a bound for every
workload.

Reproduction tools require clang, lld-link, both MinGW compiler toolchains,
Valgrind and Wine. Run the benchmark harness without Python isolated mode so it
can import the repository's benchmark helpers. Use an allowed CPU on your host.

```sh
python3 scripts/results/pe-dll-inputs-2026-10-12/reproduce.py \
  /tmp/repro/base /tmp/repro/cand --baseline-revision 4163efbd \
  --candidate-revision 0d9f0a23 --work-dir /tmp/repro/inputs --cpu 0 \
  --phase profile --output /tmp/repro/measurements.raw.json
python3 scripts/results/pe-dll-inputs-2026-10-12/validate-runtime.py \
  /tmp/repro/measurements.raw.json --wine-prefix /tmp/repro/wine \
  --output /tmp/repro/runtime-validation.json
python3 scripts/results/pe-dll-inputs-2026-10-12/reproduce.py \
  /tmp/repro/base /tmp/repro/cand --baseline-revision 4163efbd \
  --candidate-revision 0d9f0a23 --work-dir /tmp/repro/inputs --cpu 0 \
  --phase timing --runtime-validation /tmp/repro/runtime-validation.json \
  --output /tmp/repro/measurements.raw.json
```

All twelve workloads clear the 1% latency margin after Holm correction. No
confirmation run was needed. The largest point increase is
0.014% (bald-i386-dll-64).

| Workload | Candidate / baseline latency | 95% interval | Instruction change |
| --- | ---: | ---: | ---: |
| bald-x64-ordinary | 0.999926 | 0.998702–1.001153 | +0.003% |
| bald-x64-dll-64 | 0.998947 | 0.997824–1.000072 | +0.075% |
| bald-x64-dll-4096 | 0.997372 | 0.996988–0.997757 | +0.321% |
| bald-pe-x64-ordinary | 0.999567 | 0.998046–1.001090 | +0.009% |
| bald-pe-x64-dll-64 | 0.998162 | 0.996796–0.999529 | +0.110% |
| bald-pe-x64-dll-4096 | 0.998072 | 0.997634–0.998511 | +0.324% |
| bald-i386-ordinary | 0.999659 | 0.998509–1.000810 | +0.003% |
| bald-i386-dll-64 | 1.000135 | 0.999048–1.001224 | +0.088% |
| bald-i386-dll-4096 | 0.997082 | 0.996705–0.997459 | +0.268% |
| bald-pe-i386-ordinary | 0.998164 | 0.996688–0.999641 | +0.009% |
| bald-pe-i386-dll-64 | 0.997946 | 0.996608–0.999284 | +0.126% |
| bald-pe-i386-dll-4096 | 0.997975 | 0.997561–0.998389 | +0.273% |

`measurements.raw.json.gz` retains all 36,000 paired measurements and their
balanced orders. `measurements.json` is the compact report. Performance and
runtime archives preserve generated fixtures, all 72 Callgrind profiles,
release regression images and test/build/runtime logs. Both archive manifests
record each member hash and the archive hash. Linker binaries and Wine prefixes
are excluded; input DLLs and generated PE test images are retained.

Clippy (all targets, warnings denied), formatting, crate-size, wildcard-import
and Git-size checks pass. Native Windows execution remains separate from Wine.
