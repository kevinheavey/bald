> This report records the initial release-wrapper implementation. Subsequent integration makes the policy package-local for ordinary Cargo installation; see [Cargo install verification](../codex-cloud-2026-10-11-cargo-install/README.md). The snapshots and measurements below are preserved as historical evidence.

# Static PIE startup investigation, 2026-10-11

The normal release build now reduces fixed startup work on native x86-64 GNU/Linux with a static glibc SDK. Three recurring one-thread weak cases beat both pinned reference linkers in a calibrated, independently repeated **warm-CPU grouped diagnostic**. This is not a replacement for the original idle-between-links scorecard, and it does not establish wins on every workload or host.

| Case, one thread | Wild/Bald, 95% CI | Time saved vs Wild | Mold/Bald, 95% CI |
|---|---|---:|---|
| chain-9 | 1.0771 [1.0535, 1.1012] | 7.2% | 1.3227 [1.2930, 1.3531] |
| chain-61 | 1.1910 [1.1603, 1.2226] | 16.0% | 1.3155 [1.2805, 1.3514] |
| archive-100-percent | 1.1258 [1.1051, 1.1468] | 11.2% | 1.3705 [1.3416, 1.4000] |

Ratios above 1 favor Bald. Time saved is `1 - 1/ratio`, not `ratio - 1`. The intervals are per-row intervals; all nine confirmation hypotheses (three cases times previous Bald/Wild/Mold) also pass Holm correction at family-wise alpha 0.05 for improvements exceeding the existing 1% margin. See `shipping-inference.json`.

## Cause and implementation

Tiny links spend a substantial fraction of elapsed time in fixed process/runtime startup; prior CPU-clock profiles found feature-discovery and dynamic runtime initialization. Static PIE removes the primary executable's dynamic-loader dependency while retaining PIE/ASLR. This is a general production build policy, selected by native target and SDK availability. It does not inspect benchmark names, input sizes, CPU models, or hypervisor identity. Archived AMD EPYC runs had similar weak cases, so a Xeon-specific whitelist is not supported by the evidence.

A fully static glibc process cannot safely load LLVM's dynamic TLS. The naive static build crashed inside LLVM after `__tls_get_addr` returned an invalid address; a standalone C reproducer showed the same limitation. The saved backtrace records that failure. The implemented solution executes sibling `bald-dynamic` when the first shared plugin is needed. Arguments, original argv[0], working directory, environment, process group and stdio are preserved. Linux keeps the PID even when exec is called by a worker. Close-on-exec completion pipes make the original fork parent wait for that PID and propagate failure correctly. No unsafe libc loader workarounds are used.

Install **both** executables together. A missing companion produces an installation diagnostic. Direct Cargo builds and unsupported/static-SDK-missing hosts retain their dynamic runtime. Plugins pay for the additional exec and replay; plugin performance was not benchmarked here. No cache, daemon, process reuse, removed teardown, reduced input, or relaxed output check contributes to the reported wins.

## Measurement and independent confirmation

`blocked.py` uses the existing `bench_exec` ready/go timer, existing cold-link environment, fresh processes and outputs, disabled Bald reuse cache, equal affinity and thread counts, warm inputs, seeded balanced rival ordering, and functional verification for every output. It changes CPU cadence: each block groups links without the original 100 ms quiet check between individual links. The host is checked before and after every block; compilation, a busy host or CPU-quota throttling aborts the campaign. No samples are trimmed. Paired log ratios are averaged within blocks, with Student-t inference over block means rather than pretending all within-block links are independent.

- Identical-binary calibration: 128 blocks × 128 rounds × 2 arms = 32,768 verified fresh links. Ratio 1.000074, 95% CI [0.994304, 1.005878], establishing parity inside the 1% margin. This used the pilot hybrid artifact, not the subsequent shipping binary; identities are retained.
- Pilot: 32 blocks × 32 rounds × 4 arms × 3 cases = 12,288 verified links. All three weak cases beat both rivals.
- Independent confirmation: the same preselected cases and fixed counts, using the actual `scripts/build-release.sh` artifacts, another 12,288 verified links. All nine comparisons pass the 1% threshold and Holm correction. Pilot and confirmation were not pooled.
- Original cadence regression check: 40 rounds × 4 arms × 8 cases × 2 thread counts = 2,560 verified links. It retains a quiet check before every link. Rival comparisons: {'inconclusive': 6, 'win': 26}. Against old Bald: {'inconclusive': 13, 'win': 3}. This check is diagnostic with unadjusted intervals; it does not prove equivalence where intervals are broad.

The original cadence still leaves one-thread chain-9, chain-61 and full archive extraction versus Wild inconclusive. The chain-9 point estimate even favors Wild in that run. The 2,000-object chain versus Mold also remains inconclusive at one thread. Those cases must not be published as original-cadence wins. All C++ debug and ripgrep debug/release checks at both widths retain wins over both rivals, and no regression against old Bald was detected. This is not a full 14-case rerun or evidence for an untested host.

## Validation and reproduction

The shipping pair passed 84 functional links (14 workloads × three linkers × two widths), with 4,002 traced input files. The runtime checker also passed actual GCC LTO, LLVM full and ThinLTO, default fork and `--no-fork`, immediate consumption of finished output, explicit and embedded-helper discovery, ELF static PIE/dynamic companion identity, and missing-companion failure. Affected crate tests, clippy with warnings denied, formatting, crate-size, wildcard-import and diff checks passed.

Activate `/workspace/tooling/bald-env.sh`, build with `scripts/build-release.sh -p bald --bin bald -j4`, and install `bald-dynamic` beside every saved primary. The archived scripts are exact copies; adapt their repository/corpus/reference paths together for another environment. They import the repository's shared benchmark helpers. Recreate the compact corpus and ripgrep captures using the original onboarding/archive references before running them.

```sh
python /workspace/bench-cloud/host-tuning/blocked.py \
  --label confirmation --after /workspace/bald/target/release/bald \
  --cases chain-9,chain-61,archive-100-percent --blocks 32 --rounds-per-block 32
python /workspace/bench-cloud/host-tuning/compare.py \
  --label idle-check --after /workspace/bald/target/release/bald \
  --cases chain-9,chain-61,chain-2000,archive-01-percent,archive-100-percent,cpp-debug,ripgrep-debug,ripgrep-release \
  --threads 1,4 --rounds 40
```

Keep the same saved baseline and pinned rivals. The machine was a virtualized Intel Xeon Platinum 8573C with a four-core quota and five allowed CPUs; the harness used the first four allowed CPUs equally for all arms. Full raw observations, campaign arguments, artifact hashes, compiler identity, reference revisions, shared-helper hashes and the complete dirty source patch are archived here. Base revision is `95cd1498fc5ec2d32c7002237ecdc61ab57d0d82`; it is not the revision of a committed implementation. No commit or publication was performed.

## Original-cadence diagnostic rows

| Case | Threads | Rival | Rival/Bald, 95% CI | Verdict (unadjusted) |
|---|---:|---|---|---|
| chain-9 | 1 | wild | 0.9392 [0.8107, 1.0880] | inconclusive |
| chain-9 | 1 | mold | 1.1446 [1.0236, 1.2799] | win |
| chain-61 | 1 | wild | 1.0123 [0.8926, 1.1479] | inconclusive |
| chain-61 | 1 | mold | 1.1558 [0.9937, 1.3443] | inconclusive |
| chain-2000 | 1 | wild | 1.9900 [1.6938, 2.3380] | win |
| chain-2000 | 1 | mold | 1.1011 [0.9858, 1.2299] | inconclusive |
| cpp-debug | 1 | wild | 2.2135 [2.0884, 2.3462] | win |
| cpp-debug | 1 | mold | 2.1279 [1.9974, 2.2669] | win |
| archive-01-percent | 1 | wild | 1.2297 [1.0835, 1.3956] | win |
| archive-01-percent | 1 | mold | 1.4998 [1.3631, 1.6502] | win |
| archive-100-percent | 1 | wild | 1.1122 [0.9598, 1.2887] | inconclusive |
| archive-100-percent | 1 | mold | 1.2391 [1.1186, 1.3725] | win |
| ripgrep-debug | 1 | wild | 2.5061 [2.3600, 2.6612] | win |
| ripgrep-debug | 1 | mold | 2.3244 [2.1291, 2.5376] | win |
| ripgrep-release | 1 | wild | 2.6512 [2.4137, 2.9121] | win |
| ripgrep-release | 1 | mold | 2.6893 [2.4145, 2.9953] | win |
| chain-9 | 4 | wild | 1.1663 [0.9858, 1.3799] | inconclusive |
| chain-9 | 4 | mold | 1.9133 [1.6177, 2.2629] | win |
| chain-61 | 4 | wild | 1.4452 [1.2923, 1.6162] | win |
| chain-61 | 4 | mold | 1.9257 [1.6153, 2.2957] | win |
| chain-2000 | 4 | wild | 3.2194 [2.9910, 3.4651] | win |
| chain-2000 | 4 | mold | 2.0267 [1.6850, 2.4376] | win |
| cpp-debug | 4 | wild | 3.1462 [2.9236, 3.3857] | win |
| cpp-debug | 4 | mold | 4.2406 [3.9340, 4.5710] | win |
| archive-01-percent | 4 | wild | 2.0502 [1.7683, 2.3770] | win |
| archive-01-percent | 4 | mold | 2.9753 [2.4449, 3.6208] | win |
| archive-100-percent | 4 | wild | 1.3748 [1.2240, 1.5440] | win |
| archive-100-percent | 4 | mold | 3.5266 [2.9187, 4.2612] | win |
| ripgrep-debug | 4 | wild | 2.0013 [1.8589, 2.1545] | win |
| ripgrep-debug | 4 | mold | 2.1632 [1.9913, 2.3499] | win |
| ripgrep-release | 4 | wild | 1.4039 [1.2488, 1.5783] | win |
| ripgrep-release | 4 | mold | 1.6139 [1.4812, 1.7584] | win |
