# Reld capability check for the large WebAssembly workloads

Reld cannot currently link these inputs. The current upstream HEAD on
2026-09-13 is `92436c0a983b0828de445ddc86945cf35c90831f`, matching the local
source checkout. A fresh locked release build rejects all five large-code
fixtures and ripgrep with:

```
reld: error: Unknown flavor 'wasm'. Valid flavors: gnu, darwin, link
```

The [pinned option parser](https://github.com/zackees/reld/blob/92436c0a983b0828de445ddc86945cf35c90831f/crates/reld-core/src/args.rs#L274)
only recognizes GNU/ELF, Darwin/Mach-O and Windows/COFF modes. The probes use
the existing Wild WebAssembly arguments with `--engine=reld` and `--no-fork`
to require Reld's native engine. The failure occurs before any linking, so
there is no throughput number to compare and no speed win to count.

[Raw probes](reld-wasm-probes.json) retain the source revision, executable
SHA-256, complete commands, exit codes and diagnostics. These are the same
five large fixtures and ripgrep inputs used in the
[large-workload Wild comparison](wild-large-workloads.md). This finding is
specific to WebAssembly; it makes no claim about Reld's supported native
formats or incremental linking.
