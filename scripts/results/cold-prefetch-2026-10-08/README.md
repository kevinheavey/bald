# Input readahead for large cold links (2026-10-08)

`7d83323d` starts `bald-input-prefetch` for links with at least 1024
command-line inputs. One thread probes each input, with thin-archive members
after their archive, using an `RWF_NOWAIT` read of its first bytes. A miss
widens it to 32 threads that only issue `POSIX_FADV_WILLNEED`. 64 hits
without a miss stop it, and it stops when expansion ends.

Devbox (EPYC 9454P, Linux 6.8, two NVMe drives in RAID 1, ext4). Both arms are
plain release builds of the same base, with and without the change.

## Why

With inputs evicted, Chrome release x86-64 spent 332-341 ms in `expand-work`
against 113 ms warm. Other phases barely moved. It reads 45,308 files
(2.2 GiB, 44,206 of them below the 256 KiB read cutoff), each a synchronous
read on one of the expansion workers. Reading the same files with 96 plain
threads takes 217 ms (10.9 GB/s), and 32 threads take 276 ms. An external
`WILLNEED` prefetcher started beside the link cut it from 865-886 to
740-777 ms.

## Cold inputs

`scripts/bench-cold-inputs.py`, six rounds, fresh ext4 output, default fork
mode, with Mold 3.0.0 (`8de38c35`) beside them ([report](cold.json)):

| Workload | Old | New | New/old | Mold/old |
|---|---:|---:|---:|---:|
| Chrome release x86-64 | 0.891 s | 0.752 s | 0.844 [0.811, 0.878] | 1.169 |
| Chrome release arm64 | 0.985 s | 0.855 s | 0.864 [0.846, 0.882] | 1.174 |
| Firefox release | 0.308 s | 0.276 s | 0.909 [0.863, 0.958] | 1.503 |
| Blender release | 0.243 s | 0.232 s | 0.945 [0.898, 0.995] | 1.625 |
| ClickHouse release | 0.812 s | 0.803 s | 0.984 [0.950, 1.019] | 1.621 |
| PyTorch release | 0.298 s | 0.291 s | 0.981 [0.955, 1.008] | 1.396 |
| Clang release | 0.157 s | 0.160 s | 1.004 [0.984, 1.026] | 1.836 |
| Clang debug | 2.401 s | 2.411 s | 1.009 [0.967, 1.052] | 1.470 |
| Chrome debug x86-64 | 3.182 s | 3.193 s | 1.008 [0.984, 1.032] | 1.343 |
| Godot debug | 0.897 s | 0.923 s | 1.018 [0.989, 1.048] | 1.289 |
| Geometric mean | | | 0.955 [0.947, 0.962] | 1.429 |

Debug links are not helped. Their inputs are few, large mapped files that
expansion already reads at close to the drives' rate (Godot debug: 4.4 GB in
about 0.5 s against a 0.57 s floor). Their cold cost is reading that cannot
overlap later phases. Cold inputs there are also CPU-bound in the kernel:
Godot's expansion workers spend 47% of cycles on the input file's page-cache
lock while readahead adds 4 KiB folios.

A first version read every input's magic with a blocking read before probing.
That paged in the start of each cold file, so the probe saw it cached and
stopped after 64 inputs, and the gain disappeared (Chrome release 1.006).

## Warm inputs

`scripts/bench-large-cpp.py` with the old build as the rival, on Chrome
release x86-64, Chrome debug x86-64, Firefox release and Clang release:
all 16 cells were inconclusive or favoured the new build (old/new 0.98-1.06),
and the A/A controls were 0.98-1.02 ([report](warm.json.gz)).

## Is io_uring worth it next?

Not on devbox. With readahead in place (`7d83323d`), cold Chrome release x86-64
spends 221-224 ms in `expand-work` (warm 111 ms). Reading the same 2.2 GiB
with 96 plain threads and nothing else takes 217 ms, so expansion runs at the
drives' rate and its CPU work fits under the reads. The extra CPU is the
kernel adding pages to the page cache: 48% of the window's cycles are spinning.
15% of them are readahead into mapped inputs (`__filemap_add_folio`), 10%
the readahead's LRU additions (`folio_lruvec_lock_irqsave`), and 16% the
output's early preparation dirtying pages beside expansion, as it does warm.
Buffered `io_uring` reads insert the same pages under the same locks. `O_DIRECT`
would skip them but leave the inputs uncached, making the next link cold too.
The rest of the cold cost is about 20-40 ms spread over resolve and layout.
