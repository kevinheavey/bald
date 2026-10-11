# ARM ELF scorecard: 27 of 28 comparisons won

Measured on 2026-10-11 on Scaleway STANDARD2-A32C-128G in Amsterdam: 32
Neoverse-N1 vCPUs, one NUMA node, 128 GB advertised RAM, Ubuntu 24.04,
Linux 6.8.0-142-generic, 4 KiB kernel pages, ext4 outputs. The VM exposes
no CPU frequency governor controls. This is a VM result, with host controls
and steal-time counters retained in the JSON.

The complete canonical 14-workload scorecard ran with all linkers fixed at
four threads, plain release builds and PGO disabled. Bald won all 14 Mold
comparisons and 13 of 14 Wild comparisons after Holm adjustment at 5%.
The one loss was the Mold self-link with GC (`w8-gc`): Wild/Bald 0.972
[0.964, 0.979], so Bald took about 2.9% longer.

| Population | Workloads | Wild/Bald geomean [95% CI] | Mold/Bald geomean [95% CI] |
|---|---:|---:|---:|
| trained | 6 | 1.226 [1.216, 1.238] | 1.154 [1.145, 1.164] |
| held-out | 8 | 1.338 [1.326, 1.350] | 1.271 [1.264, 1.278] |

Ratios above one favor Bald. Intervals describe paired run noise for these
fixed workloads, not uncertainty over every possible program. ARM fixtures
are compiled natively, so their input bytes differ from the x86 runs.
Individual comparisons use Student-t intervals on paired log ratios;
population aggregates use a within-workload paired bootstrap. The JSON's
generic confidence-interval provenance label retains an older description.

| Workload | Bald median ms | Wild median ms | Mold median ms | Wild/Bald | Mold/Bald |
|---|---:|---:|---:|---:|---:|
| musl | 6.34 | 8.04 | 7.69 | 1.289 | 1.216 |
| w1 | 16.37 | 26.96 | 19.24 | 1.641 | 1.187 |
| w5 | 14.91 | 19.49 | 17.60 | 1.315 | 1.185 |
| w6-nogc | 114.34 | 117.48 | 117.47 | 1.027 | 1.041 |
| w8-gc | 121.07 | 117.44 | 133.91 | 0.972 | 1.118 |
| w10-rust-dbg | 104.29 | 127.26 | 123.78 | 1.225 | 1.185 |
| w7-fsections | 16.32 | 20.39 | 20.17 | 1.241 | 1.234 |
| cxx-release | 11.13 | 14.13 | 12.09 | 1.269 | 1.097 |
| rust-release | 54.57 | 70.63 | 69.23 | 1.281 | 1.267 |
| shared-dso | 8.58 | 10.98 | 9.46 | 1.297 | 1.105 |
| custom-sections | 16.86 | 36.78 | 31.93 | 2.181 | 1.887 |
| archive-01 | 6.12 | 7.57 | 7.34 | 1.231 | 1.197 |
| archive-25 | 7.06 | 8.63 | 8.88 | 1.197 | 1.252 |
| archive-100 | 8.83 | 10.78 | 11.27 | 1.222 | 1.275 |

The report also includes native-default policy and matched 1/4/32-thread
scaling for five representative workloads. Bigger pools are not universally
faster: the C++ release and archive workloads prefer small pools on this VM.

Run command:

```sh
uv run --script scripts/bench-scorecard.py
```

All outputs were behaviorally verified. Inputs were warm, each timed output
was fresh, Bald's reuse cache was disabled, arm order was balanced, and the
harness rejected compiler interference and waited for quiet CPUs. CPU use
includes descendants through teardown. Memory uses the explicitly labelled
sampled aggregate RSS fallback; cgroup peak reset was unavailable on this
kernel. The high initial load average is residual from untimed preparation,
and per-sample quiet-host checks still applied.

Before measurement, this run exposed and fixed a real ARM runtime bug:
terminal RELRO was rounded to 64 KiB while its writable LOAD could map only
its first 4 KiB page. Loading the scorecard DSO failed with “cannot apply
additional memory protection after relocation”. The fix maps terminal RELRO
padding in memory, without adding file contents. The regression fails on the
original binary and passes after the fix, including `dlopen` and a call to
an exported function. Clippy passed for the changed crate; formatting,
wildcard-import and crate-size checks passed. The harness accounting tests
also passed on ARM.

The other source changes replace x86 startup syscalls with AArch64 syscall
93 where needed and select the native musl library directory. Fixture exit
codes remain the same. The native GNU linker warned that the existing
`-z pack-relative-relocs` release-build flag was ignored on this host; the
standard build recipe was retained.

Source and binary provenance:

- Bald: `d2c04a22c30f0acc8a5ee0db42cdbbdd87be0388+dirty` plus [source.patch](source.patch); SHA-256 `2dc11b39e32a98fb17a828b7050e8907a83952e64efa838b3d9a56e18fa25b7c`.
- Wild: `6a9928141efe12ecc2a647e44c36913d5903e777`; SHA-256 `92b9aaa6566c4ac8bb35ac82bfe85ed6ac94859f82073cd21ac0bc43c92110f3`.
- Mold: `9fcf4a97d957a44e41f9881dd182dc1c59904ea9`; SHA-256 `9916e999039506346e1c9d50d01c96dbd5927678f83c94714bb2caf023b4b989`.
- Actual Bald worktree fingerprint: `4e3036c6f4cb740d97ccc6e2878b2ef3e4876fb47668969260bcd798a8681cf0`.

The fingerprint also includes two fixed Cargo cache metadata files from the
separate test target directory. They are preserved in
[bald-arm-source-aux.tar.gz](bald-arm-source-aux.tar.gz) so the exact hashed
worktree can be reconstructed with the patch. This reconstruction was checked
and produced the identical fingerprint. Generated test binaries were ignored
and were not hashed.

Raw evidence: [scorecard JSON](bald-arm-scorecard.json.gz),
[full console log](bald-arm-scorecard.log.gz), and
[CPU inventory](bald-arm-cpu.json). The
[validation archive](bald-arm-validation.tar.gz) preserves the failing and
passing regression logs, Clippy output, build log and execution scripts.
Large native ARM C++ results are recorded
separately in [the C++ record](../large-cpp-2026-10-11-scaleway-arm/README.md).
