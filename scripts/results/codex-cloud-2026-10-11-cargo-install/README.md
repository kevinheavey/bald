# Cargo install runtime integration, 2026-10-11

Bald's package now owns the optimized runtime build policy in `crates/bald/build.rs`. Ordinary Cargo installation builds and installs both executables together. Native x86-64 GNU/Linux release builds automatically select static PIE for `bald` when SDK and runtime probes succeed; `bald-dynamic` keeps its ordinary dynamic runtime. No repository compiler wrapper or Cargo configuration is required. The obsolete wrapper was removed. The release script retains environment sanitization, artifact stamping, selection of the companion with `--bin bald`, and its previous compact-relocation flags for standalone frontend packages.

Cargo does not expose per-binary Rust target-feature flags, so the build script uses supported `rustc-link-arg-bin` directives. GNU INPUT scripts map the native runtime library names to the SDK's static archives only for the primary executable. The compiler driver's `-static-pie` selects the static PIE startup object. A small native Rust probe exercises threads and unwinding, checks ELF type DYN with no PT_INTERP or DT_NEEDED, and executes the result before enabling the policy. RELR is enabled only after a native runtime probe succeeds. Missing SDK or failed static runtime probe falls back to an ordinary dynamic primary. `BALD_DYNAMIC_RUNTIME=1` explicitly selects that fallback. Debug, unsupported-target and cross builds skip the native policy.

## Verification

- Installed the **real Bald package** through `cargo install --path crates/bald`, using an isolated install root and existing target cache. No wrapper, release script, custom rustflags or manual binary copying was used. Cargo installed `bald` and `bald-dynamic` side by side. The local workspace's release profile applied; this is not a test of a published registry release.
- An isolated tiny package using the exact build script, with no workspace configuration or release script, passed default Cargo installation, explicit dynamic override, simulated missing static SDK and debug installation. Every installation contained both working executables; only the default release primary was static PIE. Cross-build and unsupported-target policy guards were checked separately. This verifies that the package build logic also works outside the development workspace.
- The real installed pair passed ELF static PIE/dynamic companion checks, actual GCC LTO, LLVM full/ThinLTO, default fork and no-fork completion, immediate output consumption, explicit and embedded-helper discovery, and missing-companion diagnostics.
- All 84 functional corpus links passed (14 workloads, three linkers, one/four threads), with 4,002 traced input files. The tested target binaries are byte-identical to the installed pair.
- Clippy for both Bald binaries and the package build script passed with warnings denied. Formatting, crate-size (609 crates), wildcard-import, shell syntax and diff checks passed.
- The timing campaign began only after compilation and formatting completed and the 20 GiB free-space guard passed. A preliminary validation attempt was stopped before timing by overlapping Cargo formatting, then by insufficient free space; superseded experiment binaries were losslessly compressed and validation restarted. No rejected timings were retained. Historical candidate binaries in `/workspace/bench-cloud/host-tuning` ending in `.gz` can be restored with `gzip -dk`.

## Installed-binary performance confirmation

| Case, one thread | Wild/Bald, 95% CI | Time saved vs Wild | Mold/Bald, 95% CI |
|---|---|---:|---|
| chain-9 | 1.0713 [1.0460, 1.0973] | 6.7% | 1.3358 [1.3054, 1.3669] |
| chain-61 | 1.1980 [1.1765, 1.2200] | 16.5% | 1.3151 [1.2872, 1.3437] |
| archive-100-percent | 1.1277 [1.0914, 1.1652] | 11.3% | 1.3436 [1.3049, 1.3834] |

All three preselected cases again beat old Bald and both rivals. All nine hypotheses survive Holm correction at family-wise alpha 0.05 for improvements exceeding the existing 1% margin. Per-row confidence intervals are shown above; see `inference.json` for corrected decisions.

This repeats the **warm-CPU grouped diagnostic** from [the preceding investigation](../codex-cloud-2026-10-11-static-pie/README.md), not the original idle-between-links scorecard. The unchanged shared timer measures a fresh process and fresh verified output for every link; Bald cache is disabled. All arms use equal affinity/thread counts and balanced seeded orders. Each of 32 blocks contains 32 rounds for four arms on each of three cases: 12,288 verified timed links. Independent block means of paired log ratios supply the confidence intervals; no observations are trimmed. Host quietness, compiler activity and quota throttling are checked around every block. Earlier A/A calibration established parity within 1%; it was not repeated for this artifact. Original-cadence inconclusive cases and cross-host performance remain unproven.

## Reproduce

Activate `/workspace/tooling/bald-env.sh`, keep the prepared corpus, pinned rivals and saved pre-change baseline, then run:

```sh
cargo install --path crates/bald \
  --root /workspace/bench-cloud/cargo-install-root \
  --target-dir /workspace/bald/target --offline --locked --force -j4
python scripts/check-cargo-install-runtime.py
python scripts/check-linux-release-runtime.py \
  --binary /workspace/bench-cloud/cargo-install-root/bin/bald \
  --llvm-library /workspace/tooling/llvm/usr/lib/llvm-22/lib/libLTO.so.22.1 \
  --adapter /workspace/bald/target/release/build/bald-lto-built-d5e9695296f27bf1/out/libbald-lto-22.so
python /workspace/bench-cloud/host-tuning/blocked.py \
  --label cargo-installed-blocked \
  --after /workspace/bench-cloud/cargo-install-root/bin/bald \
  --cases chain-9,chain-61,archive-100-percent --blocks 32 --rounds-per-block 32
```

Adapt all workspace/SDK/reference paths together on another machine. Raw samples, compiler identity, artifact hashes, dirty source patch and source/helper hashes are preserved here. Base revision `95cd1498fc5ec2d32c7002237ecdc61ab57d0d82` is the pre-change revision; this implementation is uncommitted and unpublished. Once included in a published version, ordinary `cargo install bald` uses this package-local policy and installs both binaries in one command. No registry publication or registry install was performed.
