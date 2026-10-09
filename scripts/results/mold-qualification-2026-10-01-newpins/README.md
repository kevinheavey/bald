# Mold README suite against current Mold: 80 of 80 completed cases won

Bald at `d6784e65` (its sources match `3730cc28`, whose profile `a26615f7...`
this build uses; sha256 `7c56e30b...`) against a PGO build of upstream Mold
`b7d67b02` (sha256 `e70d0648...`), on the 21 workloads of Mold's README
benchmark, fresh and reused outputs, with and without fork. The runner, corpus
and reference linker are those of the
[earlier run today](../mold-qualification-2026-10-01-final/README.md).

**This is not a full qualification.** Mold refuses to link `chrome-debug-arm64`,
so that workload's four cases have no result and the report is
`complete: false` (`--require-wins` fails). Bald won all 80 cases that ran, and
every one of their paired 95% intervals clears parity.

- Geometric mean Mold/Bald over the 80 cases: 1.491. The same 80 cases were
  1.476 in the earlier run today (all 84: 1.467), so Mold is about 1% slower
  relative to Bald here.
- Lowest interval bounds: firefox-release fresh no-fork 1.090 [1.029, 1.175],
  chrome-release-x86_64 reused no-fork 1.071 [1.032, 1.091],
  chrome-release-x86_64 reused fork 1.090 [1.053, 1.126] and firefox-release
  fresh fork 1.092 [1.061, 1.155]. The Chrome and Firefox release rows remain the
  narrowest.

[All cases](cells.md), with the previous run's ratio beside each. The
[report](qualification.json) keeps every sample, round order and host control;
its resolved-input listing is reduced to per-arm file counts, and it contains
one partial `chrome-debug-arm64` cell from the failed link.

## Why chrome-debug-arm64 has no Mold result

Mold `9b916214` ("Report branches to section offsets that need thunks") turned a
silent wrong-code case into an error:

```
mold: error: .../absl/base/malloc_internal/low_level_alloc.o:(malloc_hook): relocation
R_AARCH64_CALL26 against .text needs a range extension thunk, which can't jump to an
offset from a section; recompile with -ffunction-sections
```

The input is valid. Its custom `malloc_hook` section calls a static function in
`.text` through `R_AARCH64_CALL26 .text+0xBDC`, which assemblers emit as a
section symbol plus an offset. In this link the two sections end up about 800
MiB apart, beyond a direct branch's 128 MiB reach, so the call needs a thunk
that targets an offset in a section, which Mold's thunks cannot do.

Where the call at `LowLevelAlloc::AllocWithArena`+0x94 goes in each linker's
output (callee `DoAllocWithArena`):

| Linker | Result |
|---|---|
| Bald | `bl` to a thunk that resolves to `DoAllocWithArena`: correct |
| `ld.lld` (rustup `gcc-ld`) | `bl` to a thunk that resolves to `DoAllocWithArena`: correct |
| Mold `a9c709b8` | a direct `bl` to `__stop_malloc_hook+0xbac`, nowhere near `DoAllocWithArena`: wrong code, no diagnostic |
| Mold `b7d67b02` | refuses to link |

So every earlier Mold README run, including 09-30 and the two runs earlier today,
timed Bald against Mold output with one wrong branch in this workload. The
runner's ELF identity and export checks do not catch it. It is one call, so the
timing effect should be small, but those four comparisons were not like for like.
The earlier entries stay in this repository as history.

The 1-minute load average was 1.9 when the run started. One session, with
`--reference` set to rustup's `gcc-ld/ld.lld`.
