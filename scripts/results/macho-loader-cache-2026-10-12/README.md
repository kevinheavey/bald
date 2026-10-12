# Mach-O loader metadata and relink generation fixes

Fix `dec64402` repairs four bugs outside linker-script support:

- Chained rebases below a nonzero executable image base were clamped to offset
  zero, silently turning a pointer into a pointer to the image header. Preserve
  the wrapped offset so the existing pointer encoder rejects an unrepresentable
  value. Classic rebases still support these addresses.
- Authenticated arm64e references to exported weak definitions were rebased to
  the image's own copy. They now use weak lookup and retain the signing key,
  discriminator, address diversity, and signed low-word addend.
- Binary dylibs with an empty export command incorrectly exposed external
  definitions from their symbol table. Export commands are authoritative;
  symbol-table fallback remains available when no export command exists.
- Deferred Mach-O snapshot recording reopened input paths after the parent had
  returned. A build could rewrite an implicit addend in that interval, leading
  to newer input bytes being recorded against the old output and later stale
  patches. Snapshot and incremental-state proofs now use the original input
  ledger and the UUID returned by the signature writer, check input identities
  around recording, and run before cache persistence consumes that ledger.
  This work stays deferred. Ordinary patch, null, and incremental routes remain
  available.

The export rule follows Apple's `getExportsTrie` / `findExportedSymbol` in
[MachOLoaded.cpp](https://github.com/apple-oss-distributions/dyld/blob/main/common/MachOLoaded.cpp).
Pointer/signing field models follow Apple's
[fixup-chains.h](https://github.com/apple-oss-distributions/dyld/blob/main/include/mach-o/fixup-chains.h).
The empty-export matrix also agrees with LLVM 18.1.3. LLVM 18's Linux cross
assembler ignores `@AUTH`, so the signing regression sets the documented
ARM64_RELOC_AUTHENTICATED_POINTER input fields explicitly and independently
checks the output lookup policy, addend, and signing fields.

All four maintained regressions fail against the old canonical release and pass
against the candidate, for both `bald` and `bald-macho`: 16 checks. Signing covers
32 key/address-diversity/addend combinations, and each rapid-relink regression
checks 128 successive generations. The old rapid-relink test produces a stale
pointer during the first few updates. The full validation reports 194 passing
tests, including all 45 existing/new relink tests. Some native assertions return
early on Linux; native Mach-O execution was unavailable. This is structural and
address-model validation, not a claim of native Apple loader execution.

A fixed seed (2026101204) produces 1,024 malformed-object mutations checked with
both frontends: 2,048 invocations, 218 accepted and 1,830 rejected, with no crash,
panic, or hang. Rejected links preserve a nonreusable 0644 predecessor. Reused
output storage has the repository's existing rollback contract. Accepted
mutants are not a semantic correctness oracle. Both PE performance control
images execute under Wine and return 42; the ELF control executes and returns
42 as well.

The final matched baseline is `76180d4fd7f20445131eb1764107b713d884496e`;
the measured candidate is `150b2af09522ed38ed4819381d9548d2790e8a58`.
Both use `scripts/build-release.sh -p bald -p bald-macho`, the same worktree
path, target cache, manifests, and build recipe. `build-code-identity.json`
lists the exact source differences. Main's later update `aa94261e` added evidence
only; merged/pushed `41b55b2a` has the identical production tree and manifests,
proved in `merge-code-identity.json`.

Each of 17 workloads has three whole-process Callgrind profiles per arm before
any native timing. Profiling uses `--no-fork`, including deferred work. Timings
use warm inputs, one worker, equal-length executable/output paths, and 3,000
fixed balanced AB/BA pairs per workload: 51,000 pairs total. Fresh links remove
the output and cache; cache workloads assert their full, null, or patch route
and check output hashes on every sample. Default-fork samples measure parent
latency, then drain descendants before the next sample; the cached no-fork
workload includes teardown latency. The patch workload alternates two independently
validated input/output variants. Independent pointer/export checks precede
measurement; ordinary outputs must be byte-identical across arms.

All 17 comparisons clear the 1% noninferiority margin with Holm correction at
suite alpha 0.025, without a follow-up. The worst point estimate is -0.009%; its
95% interval is -0.129% to +0.111%. Cached full links with no fork improve by
4.780% locally. Instruction changes range from -0.490% to +0.907%. These results
bound local latency; they do not establish zero cost on every workload or host.

| Workload | Candidate latency change | Paired 95% interval | Instruction change |
| --- | ---: | --- | ---: |
| arm64-tiny | -0.467% | -0.699% to -0.236% | -0.097% |
| x86_64-tiny | -0.625% | -0.784% to -0.466% | +0.059% |
| arm64-strong-chained-300 | -0.606% | -0.709% to -0.502% | +0.141% |
| arm64-weak-classic-300 | -0.511% | -0.605% to -0.417% | +0.092% |
| arm64-weak-chained-300 | -0.546% | -0.641% to -0.451% | +0.060% |
| x86_64-weak-chained-300 | -0.632% | -0.721% to -0.542% | +0.037% |
| arm64-frontend-300 | -0.071% | -0.189% to +0.046% | -0.153% |
| x86_64-frontend-300 | -0.009% | -0.129% to +0.111% | -0.146% |
| input-dylib-classic | -0.598% | -0.709% to -0.486% | +0.210% |
| input-dylib-modern | -0.671% | -0.776% to -0.565% | +0.199% |
| cached-full-1 | -4.816% | -4.898% to -4.734% | -0.353% |
| cached-full-300 | -4.521% | -4.600% to -4.443% | -0.127% |
| cached-nofork-300 | -4.780% | -4.864% to -4.696% | -0.040% |
| cached-null-tiny | -0.892% | -0.992% to -0.791% | +0.042% |
| cached-patch-tiny | -0.428% | -0.528% to -0.329% | +0.005% |
| elf-ordinary | -0.745% | -0.824% to -0.666% | -0.490% |
| pe-ordinary | -0.485% | -0.553% to -0.417% | +0.907% |

`measurements.raw.json.gz` retains every timing and pair order;
`measurements.json` is the compact report. `profiles-and-inputs.tar.gz` retains
all 102 Callgrind logs and fixture inputs. `validation.tar.gz` retains test/build
logs, exploratory fixtures, and final performance outputs. Both archives' regular
members and SHA-256 manifests were verified. Separate JSON files retain baseline
failures, candidate results, mutation classifications, and Wine execution.

Reproduce with matched canonical builds at the named revisions:

```sh
python3 scripts/results/macho-loader-cache-2026-10-12/reproduce.py /path/to/base /path/to/cand --baseline-revision 76180d4f --candidate-revision 150b2af0 --work-dir /tmp/macho-loader-perf --output /tmp/macho-loader-measurements.json --phase profile
python3 scripts/results/macho-loader-cache-2026-10-12/reproduce.py /path/to/base /path/to/cand --baseline-revision 76180d4f --candidate-revision 150b2af0 --work-dir /tmp/macho-loader-perf --output /tmp/macho-loader-measurements.json --phase timing
python3 scripts/results/macho-loader-cache-2026-10-12/verify-regressions.py /path/to/base/bald /path/to/cand/bald --tests-dir /path/to/test-target/debug/deps --output /tmp/regressions.json
python3 scripts/results/macho-loader-cache-2026-10-12/check-malformed.py /path/to/cand --work-dir /tmp/macho-malformed --output /tmp/macho-malformed.json.gz
```

Each binary directory must contain `bald`, its `bald-dynamic` companion, and
`bald-macho`. Build the maintained integration harnesses from the fixed source
before `verify-regressions.py`. Repeat that command with `bald-macho` to check the
standalone frontend. The performance harness fixes CPU affinity to CPU 0 by
default; pass `--cpu` if that CPU is unavailable.
