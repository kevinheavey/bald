# Comparing sections in one thread

[Stream 116](lean-linker-roadmap.md#stream-116-a-faster-lean-checker) left a parallel comparison in the native checker.
At `90b0966237`, `LinkReferenceCompare --each` planned once and checked files in order.
Inside each x86-64 comparison, [follow](../verification/SystemLinkCompare.lean) took up to 8192 pending references
and split the newly reached sections into groups of 128. The compiler used
[`separately_tasks`](../verification/CoreLinkTasks.lean) to replace a sequential map.
The generated C called `separatelyTasks` for the groups. Two or more groups shared the plan and the output across tasks.

Now one thread compares the whole round, then follows its references in the same order.
Interleaving those steps could report a bad reference before a later section's bad bytes.
A file also needs only one count of dynamic symbols for the row index, names and exports,
and only a file with moved functions needs the index from section to position in the report.
Reading archive members can still run in parallel. The non-x86 path, capture handling and debug checker are separate.

## Measurements

Native Lean 4.36.0, `scripts/compile-lean.py --deps --opt 1`, Linux x86-64, AMD EPYC 9V74, four CPUs of quota.
Each cell is the median of five runs before → after, alternating which build ran first.
CPU includes user and system time. A batch is five reads of the same good output under one plan.
Both modes include startup, reading and planning. Nothing timed ran under a profiler.

| Link | CPUs | Mode | Wall s | CPU s | Peak RSS KiB |
| --- | ---: | --- | ---: | ---: | ---: |
| ripgrep | 1 | single | 4.761 → 4.691 | 4.721 → 4.621 | 215264 → 215152 |
| ripgrep | 1 | batch | 12.692 → 11.020 | 12.532 → 10.855 | 215460 → 217292 |
| ripgrep | 4 | single | 5.275 → 4.985 | 9.493 → 6.383 | 257184 → 252788 |
| ripgrep | 4 | batch | 10.933 → 12.104 | 22.720 → 13.269 | 247416 → 243464 |
| wide | 1 | single | 0.309 → 0.305 | 0.308 → 0.304 | 57096 → 57056 |
| wide | 1 | batch | 0.916 → 0.883 | 0.899 → 0.841 | 59920 → 59080 |
| wide | 4 | single | 0.304 → 0.264 | 0.333 → 0.255 | 59252 → 56928 |
| wide | 4 | batch | 0.929 → 0.812 | 1.170 → 0.811 | 63956 → 58908 |

On four CPUs the ripgrep batch cost 42% less CPU but took 11% longer. For concurrent independent jobs
the CPU saving matters. Wall times varied on this shared host, and the small single-file changes may be noise.
These runs do not establish a speedup on the large Mold links or reproduce a factor of three for the whole command.

Separate 1 ms SIGPROF samples of the four-CPU ripgrep batch put Lean allocation and reference counting
among the hottest functions. Of 5554 baseline samples, 518 were in `lean_alloc_small_object_core`,
343 in `lean_dec_ref_cold` and 84 in `lean_mark_mt`. The new build had 3183 samples, 273 in the allocator
and 188 in the decrement function. Sampling includes planning and misses inlined operations as separate symbols.
The CPU cost is consistent with sharing overhead. The first experiment changing only the traversal
also reduced the four-CPU batch from 24.07 to 13.25 CPU seconds (11.74 to 11.84 wall seconds, three runs).

## Names in hash tables

The Clang release workload has 3.3 million references and 63,005 dynamic symbols. Before this change, planning took about 39 s and the
comparison 39 s (LLD 18, four CPUs). Two steps took far longer than their work needs:

- `tables` sorted the exported names by hash and computed both hashes in every comparison (12 s). Lean also compiled `% 2^32`
  to a conversion of the string `"4294967296"` for each character. Avoid literals of 2^32 and above in inner loops, or compute with `UInt32`.
- `Table.valid` found each name by its position in a list (6 s), which takes time that grows with the square of their number.

[`gnuHash_words`, `sysvHash_words`, `Table.valid_array`](../verification/DynHash.lean) and [`bucketed_once`](../verification/SystemLinkTables.lean)
now give the compiler faster code and prove that it computes the same. The definitions that other proofs read are unchanged.
The check fell from 83 s to between 62 and 70 s (one run before, two after), and from 99 to 74 s of CPU time. Links with few exports gain less.

The rest of the comparison is spread over many functions.

## A table copied for each loaded file

With libraries in LLD's mode, [`Lazy.arrive`](../verification/SystemLinkLazy.lean) counted the files, loaded one and then used the count. The compiler
moved the count behind the load. The old state was then still in use, so each load copied the table of all names. `State.count` returns the state together with
the number, which keeps the order, as `split` and `release` do for other fields. Look for `lean_copy_expand_array` in a profile to find such copies.

On the same link, opening the inputs fell from 7.1 to 4.3 s (two runs each, alternating). Reading them takes 2.6 s of that.

## Sections of dynamic symbols in the Lean linker

The Lean linker took 195 to 214 s for the same link. For each dynamic symbol, [the writer](../verification/SystemLinkWrite.lean) searched all sections
for the one with its definition. `symbols_once` proves that one hash map for all symbols gives the same table. The link now takes 107 s and
gives the same bytes.

A first version used [`LinkFirst.owners`](../verification/LinkFirst.lean) and was much slower than the search. Its index is a function, so the compiler
can move the construction of the table into each call. Keep a table that is used many times in a value with data, such as a `HashMap`.

## Repeating the comparison

Build each revision in its own directory with `scripts/build-link-checkers.sh DIRECTORY`.
Give [the benchmark](../verification/benchmark_link_compare.py) the two executables, an output and any damaged copies,
then the arguments used to link. It sets affinity and `LEAN_NUM_THREADS` together, reads each child's usage with
`wait4`, and requires identical status, stdout and stderr across builds and core counts.
It checks each damaged copy alone (status 1) and between good files with `--each` (status 0, ordered refusals).

The release ripgrep link used LLD 22 and the saved Cloud inputs in `bench-cloud/captures-release/7`.
The checker reported 5477 dynamic and 97202 local references, 22415 sections, 8728 frames and 94 of 94 TLS accesses.
Changing bit zero of the first instruction of either `_start` or `main` gave the same object, section and
`changed caller instructions` diagnostic. The following commands use absolute checker paths in
`before` and `after`. Run them from the checkout on that machine.

```sh
export OUT=/workspace/rg
inputs=/workspace/bench-cloud/captures-release/7
"$inputs/run-with" ld.lld
python3 - <<'PYTHON'
from pathlib import Path
for name, pos in [("start", 0x20c7a0), ("main", 0x269e00)]:
    data = bytearray(Path("/workspace/rg").read_bytes())
    data[pos] ^= 1
    Path("/workspace/rg-" + name).write_bytes(data)
PYTHON
"$inputs/run-with" python3 verification/benchmark_link_compare.py --runs 5 \
  "$before" "$after" "$OUT" "$OUT-start" "$OUT-main" -- --flavor=ld.lld --
```

The offsets above apply only to that exact LLD output. The wide link can be generated without those inputs. It exercises several rounds and many former task boundaries.

```sh
python3 - <<'PY' | as -o wide.o
print(".text\\n.global _start\\n_start:")
for i in range(16384):
    print(f"call f{i}")
print("mov $60,%eax\\nxor %edi,%edi\\nsyscall")
for i in range(16384):
    print(f'.section .text.f{i},"ax"\\nf{i}:\\nmov ${i},%eax\\nret')
PY
ld -static --gc-sections wide.o -o wide
python3 verification/benchmark_link_compare.py --runs 5 "$before" "$after" wide -- -static --gc-sections wide.o
```

Flipping the low byte of the immediate in `f733` named that section. Flipping it in both `f733` and `f9999`
named `f9999` first, and in both `f0` and `f1` named `f1` first, in both builds.
