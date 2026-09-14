# Wasm provider/layout optimized result

Bald at `7ffe6bee` wins **50/54 comparable Wild rows** and **56/56 LLD rows** in the established primary matrix. The instruction guard passes, and independent 16-sample comparisons confirm the new pulldown and archive-dense wins. Four large archive-tail/ripgrep rows remain; work continues.

Optimized binary SHA-256: `dae2509a0ea2ee09d1a3e2e62acccfb3dc892f7fcc4d185f8dea1cc30a687946`. Before: `2bb35747`, SHA-256 `875694a3d4b259aa9800586862f58f0ab5534115cf58b45a88134b57d8639840`. The maximum after/before instruction ratio is **1.0107006340**. Twenty-five of 56 paired elapsed rows improve. Several one-worker rows regress against Bald's before arm while retaining their Wild wins; for example, ripgrep rises from 43.194 to 45.170 ms versus Wild's 48.621 ms.

| Outstanding case | Workers | Bald ms | Wild ms |
|---|---:|---:|---:|
| large-code-archive-tail | 8 | 32.718 | 31.456 |
| rust-ripgrep | 8 | 31.004 | 27.298 |
| large-code-archive-tail | Auto | 32.518 | 30.565 |
| rust-ripgrep | Auto | 31.763 | 25.874 |

Pulldown eight-worker time is a narrow primary win, 11.136 versus 11.168 ms. Its independent confirmation is **11.484 versus 11.602 ms**. Archive-dense improves from 10.564 to 9.622 ms in the paired primary, versus Wild's 9.941; confirmation is **9.514 versus 11.411 ms**. These confirmations are independent measurements, not additional samples pooled into the primary medians.

The source combines fixed canonical CODE headers, one storage-class/name sort, and earlier reservation of archive provider names. The [preceding checkpoint](wild-layout-and-provider.md) records their isolated trials and rejected alternatives. The combined source passes **84 unit tests**. Its optimized binary passes the **185-test integration suite (9 skips), 46 GC tests at each memory width, and 2,694 malformed-input comparisons**. Every measured Bald before/after output hash matches; runtime preflight, counters, sample counts, medians and RSS checks pass.

Wild remains `bfc64fd6da2812351e9b4047613cb2dbadcfa936`, using experimental Wasm and `--no-fork`; LLD is version 22. Wild does not support the two large-code-archive rows. Reld at `92436c0a983b0828de445ddc86945cf35c90831f` rejects the Wasm flavor. The benchmark runner, fixed PGO corpus, held-out acceptance inputs and measurement contract remain unchanged. The build retains 29,743 unchanged profile records and 18,121 fresh records. No global profile is promoted.

[Audit](wild-provider-layout-pgo-audit.json) and [records archive](wild-provider-layout-pgo-records.tar.gz) contain **5 benchmark records and 58 measured rows**, including the two confirmations. Primary rows use eight elapsed/instruction samples, confirmations sixteen, and all use two RSS samples. Timing is isolated from builds, correctness, profiling and compression, pinned to CPUs 24–31 with the performance governor. Archive readback passes every integrity check and finds no instruction-guard failures.

Archive size: **3,675,969 bytes**. SHA-256: `5673dcbcec0fc4d6607b24964025d770eba2c167267846e7d922eef5bb24a16f`.

The later source-span initialization trial is excluded from this archive. Its ordinary screen passed correctness and the guard but regressed large-workload time; it is not retained.
