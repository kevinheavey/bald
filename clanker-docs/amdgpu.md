# AMDGPU device linking

## Running a device link

Bald reads AMDGCN ELF64 objects directly. For LLVM bitcode, use a build with
LTO and a matching LLVMgold plugin with the AMDGPU backend. See the
[compatibility reference](compatibility.md#amdgpu-elf) for ABI and option
handling. This test assembles device objects and checks the linked bytes,
including kernel entry addresses, without an installed GPU.

```sh
cargo test --profile ci-test -p bald --test elf_arch_backends -- amdgpu --nocapture
```

The assembly cases require `llvm-mc` with AMDGCN. The archive case also
needs `llvm-ar` and the bitcode cases need AMDGCN-enabled Clang and its
LLVMgold plugin. Check the output for skips.

Clang 23 can exercise the whole device compilation and bundling path
without the HIP headers or device libraries. The following example uses
a private tool directory and produces a bundle containing two images.

```sh
cargo build --release -p bald-elf
work=$(mktemp -d)
mkdir "$work/bin"
ln -s "$PWD/target/release/bald-elf" "$work/bin/lld"
ln -s "$PWD/target/release/bald-elf" "$work/bin/ld.lld"
cat > "$work/kernel.hip" <<'HIP'
extern "C" __attribute__((global)) void twice(int *values) {
    unsigned local = __builtin_amdgcn_workitem_id_x();
    values[local] *= 2;
}
HIP
clang++ -v -B"$work/bin/" -x hip -nogpuinc -nogpulib -O2 \
  --offload-arch=gfx90a --offload-arch=gfx1100 --cuda-device-only \
  "$work/kernel.hip" -o "$work/example.hipfb"
clang-offload-bundler --list -type=o -input="$work/example.hipfb"
```

Check the linker path in Clang's verbose output. Repeat with
`-foffload-lto=full` or `-foffload-lto=thin` for LLVM bitcode.
Use a bundler matching the compiler. Some Clang distributions ship
without LLVMgold, so `clang -print-file-name=LLVMgold.so` can find
an older system plugin. Set `BALD_LLVM_PLUGIN` to the absolute path
of a matching plugin in that case. Its shared libraries must also be
on the loader's search path.

When comparing two compiler invocations, give both the same `-cuid`
value for that source. Clang otherwise derives the compilation unit ID
from the command line, so changing the linker path can change an export.

### Linking a HIP application

With the HIP SDK installed, Clang 23's new offload driver calls
`clang-linker-wrapper`. The wrapper runs another Clang for each target,
which can pick up the system `ld.lld` even with `--ld-path` on the host
command. Pass the private directory to the nested compiler too.

The [smoke test](../scripts/amdgpu/smoke.hip) writes a device variable,
launches a kernel and checks 1,027 results across nine workgroups.
Use the GPU target IDs of the test machine.

```sh
clang++ --offload-new-driver --offload-arch=gfx90a --offload-arch=gfx1100 \
  -Xoffload-compiler=amdgcn-amd-amdhsa "-B$work/bin/" \
  --ld-path="$PWD/target/release/bald-elf" -O2 scripts/amdgpu/smoke.hip -o "$work/smoke"
"$work/smoke"
```

Exit 77 means no GPU was visible. On the campaign machine the test
reached that skip in both Bald and LLD builds. The offline checks
below also covered the two images embedded in each build.

For `--no-offload-new-driver`, omit `-Xoffload-compiler=amdgcn-amd-amdhsa`
and keep `-B`. On Linux, `strace -f -e execve` shows which linkers ran
inside the wrapper. Both driver paths were tested with Gentoo's HIP
headers and device libraries. Tests included a shared library and a
two-file `-fgpu-rdc` link with a cross-file function call, a device
variable and a shared array. They checked each host pointer into
`.hip_fatbin` and unpacked and compared both images with LLD.

## Gentoo replay on 20 December 2026

The [Gentoo linker corpus](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus)
v6 contained 97,130 invocations with `machine=amdgpu` across twelve packages.
The input magic separated native objects from bitcode, including bitcode
files ending in `.o`. Replays used the captured command lines with input
and output paths remapped into scratch directories, including paths in
response files. Gentoo's LLD 23.1.6 reproduced every recorded output
SHA-256. Bald used Gentoo's LLVMgold 23.1.6 for bitcode. Caching was off.
The original campaign's isolated replay tool bundles the linker's startup
dependencies. LLVMgold loads later, so a replay sandbox also needs
`LLVMgold.so`, its shared libraries and a plugin path visible inside the
sandbox. `BALD_LLVM_PLUGIN` can name that path explicitly.

For a second check, the campaign's
[replay tool](https://github.com/kevinheavey/bald/blob/6763c2ffde913026efa378e1afc88a6f5afc778d/scripts/gentoo-corpus/replay.py)
ran all 97,130 original records with that plugin in the sandbox and
Bald `524db20f17` named `ld.lld`. Every output SHA-256 and diagnostic
matched the direct Bald run. Ten cases, including large RCCL and
rocBLAS links, also reproduced their bytes and diagnostics with one,
two, four, eight and sixteen workers, with and without `--no-fork`.

| Inputs | Successful links | Kernel descriptors | Dynamic relocations |
| --- | ---: | ---: | ---: |
| Native ELF | 84,407 | 178,994 | 19,566 |
| LLVM bitcode | 12,723 | 515,083 | 585 |

The checks compared ELF identification and flags, exported symbols and
their offsets, AMDGPU notes, loader relocations, 64-byte kernel descriptors
and the entry points they address. The AMD Code Object Manager reported
the same ISA and kernel results for both linkers. There were 1,697 native
outputs without a kernel metadata list in either linker.

The ROCr 10.1.0 loader from the campaign's source archive loaded and froze
all 97,130 images from each linker. Its `Context` used aligned host memory
for segment allocation and accepted each ISA. After loading, all 694,077
exported kernel descriptors resolved as kernels at their relocated
addresses and pointed into executable sections. All 20,151 loader
relocations produced the expected values in memory. The machine had no
GPU to test ISA compatibility or run the kernels. The checks passed both
with the loader's default symbol table and with `LOADER_USE_DYNSYM=1`.
For the default mode, keep `.symtab` when stripping a device image.

In 12 native RCCL images, 75,942 instruction fields differed because the
linkers placed strings and constants differently. The check decoded the
relocated fields against the input relocations and verified the pointed-to
bytes in both images. In 632 bitcode images, 11,382 instruction fields
differed. Decoding the PC-relative address pairs recovered the same target
offsets or string contents. The other instruction bytes matched.

Gentoo's Clang offload bundler compressed and unpacked all 499 grouped
rocBLAS code objects containing 96,372 kernels. The reference bundles
matched the recorded packages byte for byte. Bald's bundles took
131,025,689 bytes versus 130,487,803 with LLD. Each unpacked device image
matched its input and passed the ROCr checks. Rebuilding roctracer's
OpenCL copy kernel from source for 15 targets also reproduced the
corresponding device links.

### Embedding device images into the host

The same twelve packages supplied 252 x86-64 links. All linked with
Bald. Twelve host outputs contained 429 HIP bundles. Their original
device inputs were identified by matching the SHA-256 of each embedded
image to a reference device link. The test reproduced each original
bundle byte for byte with Gentoo's Clang bundler before using the same
targets, alignment and compression with Bald's device images.

The test replaced `.hip_fatbin` in scratch copies of those input objects
and repeated the host links with GNU ld, LLD, Bald as `ld.bfd` and Bald
as `ld.lld`. All four agreed on every byte in the new `.hip_fatbin`
sections and all 429 pointers into them, after accounting for the load
address.
AMD's Code Object Manager located all 6,082 images in the unpacked
bundles at their expected offsets and sizes. These images contained
514,930 kernel descriptors. The combined section size went from
852,671,256 bytes with LLD device links to 852,627,450 with Bald.

### Gentoo packages missing from v6

The original rocSPARSE, hipFFT and hipRAND builds recorded zero links.
The compiler can invoke a versioned LLVM binary directly. A collector
that only replaces the linker found on `PATH` can miss the whole build.
The December 2026 recapture included the real versioned linker.

| ROCm 10.1.0 package | Link commands | Device links | Device images installed in host libraries |
|---|---:|---:|---:|
| rocSPARSE | 9,325 | 9,291 | 5,100 |
| hipFFT | 45 | 17 | 0 |
| hipRAND | 26 | 17 | 0 |

With Bald `8323f3bda0`, all 9,393 successful commands linked and the three
negative probes still failed. The rocSPARSE images contained 302,895 kernel
descriptors. The comparison decoded 131,233 instruction fields affected by
data placement. In particular, 15 images mix strings and binary descriptors
in one section. Checking the original low and high relocations confirmed
that both linkers addressed the same strings.

The 340 bundles in a separate Bald build of rocSPARSE contained exactly the
5,100 expected images by SHA-256. The device links in hipFFT and hipRAND
were configuration probes. Compare such probes against their own captured
inputs because CMake's temporary names can enter the bitcode.

HIPRT also calls `lld -flavor gnu` through the generic driver. With the
classic Clang offload driver selected for its relocatable device code,
three bundles exposed another 60 links and 1,900 kernel descriptors.
AMD's Code Object Manager and the ROCr host harness accepted both sets of
images. GPU execution remains untested on this host.

## Performance

Measurements used an EPYC 9454P on Linux and a stripped release
`bald-elf`. Each timed invocation started a fresh process with a warm
filesystem cache, automatic thread settings, no previous output and
`BALD_CACHE=0`. These are median milliseconds to linker return in
interleaved runs. Inputs and outputs were on tmpfs for the individual
cases below. The reference linker and LLVMgold came from the same
Gentoo LLVM installation.

| Case ID | Workload | Runs per linker | Bald | LLD |
| --- | --- | ---: | ---: | ---: |
| `a248557a69f08a12e9173fba` | rocBLAS, one object | 77 | 3.17 | 15.01 |
| `e675588b1c0f364f15a0caae` | rocBLAS, 164 objects | 31 | 12.89 | 30.31 |
| `ffe10a5ea19129b9877c922a` | rocBLAS, 2,294 objects | 21 | 52.39 | 152.64 |
| `314c7f032446da704d30cc79` | RCCL, 1,261 objects | 21 | 49.58 | 100.50 |
| `e4e480f61b2d6ce4618e9a4c` | rocBLAS, bitcode | 37 | 33.54 | 35.34 |
| `decc5a598d479bac61aa22b5` | rocFFT, 24 bitcode inputs | 21 | 47.68 | 47.21 |
| `c42bf7d80f3884c9921340e6` | RCCL, bitcode | 9 | 1,100.58 | 1,101.11 |
| `8ddb1c710fd3e401e8007ac8` | rocSOLVER, bitcode | 5 | 12,679.51 | 12,750.63 |

A random sample of 750 single-object links on ext4 took 3.14 ms with
Bald and 14.89 ms with Gentoo's LLD. Linker packaging matters for such
short processes. For a 93 kB rocBLAS object the LLVM.org 23.1.3 build of
LLD took 8.02 ms, Gentoo's took 15.09 ms and Bald took 3.13 ms.
The expensive bitcode links spend most of their time compiling in LLVM.
The measurements above cover device link invocations only. Total build
time also depends on compilation, packaging and build concurrency.

### Unchanged bitcode links

LLVM's AMDGPU early inlining, function call, internalization and kernel
argument preload switches only control compilation. Bald includes each
setting in the command hash and can reuse the output while the command,
inputs, plugin and toolchain stay unchanged. An unrecognized plugin
option still prevents reuse.

Repeating every link with an explicit cache gave identical output bytes
for all 97,130 cases. On the first repeat, 97,129 used the cache and one
native link rebuilt when its output timestamps changed. A separate rerun
of that case hit the cache on all 50 attempts. In 192 RCCL and 60
rocSOLVER links LLVM warned that it could not unroll a loop. The worker
returns those warnings to the linker so cache hits repeat them and
`--no-warnings` and `--fatal-warnings` apply.

The rocSOLVER case above used `-amdgpu-early-inline-all=true` and
`-amdgpu-function-calls=false`. With the same paths and the default
cache policy, four consecutive invocations of `bald` took 13.08 s,
13.69 s, 3.31 ms and 2.50 ms. The second link wrote the cache. With
reuse disabled for these options, the third invocation took 12.69 s.
The RCCL bitcode case went from 1.13 s to 2.75 ms on the third link.
Varying `--amdgpu-kernarg-preload-count` and the optimization level
forced fresh compilation. Each result matched a cache-disabled link.
These are repeat links of the same output. A compiler driver that
creates new temporary files for every invocation may see no reuse.

## Many small images

A single native kernel under 1 MiB defaults to one worker. Explicit
thread limits still apply. For images up to 512 KiB, the writer handles
page preparation and unmapping inline. In batches of 1,100 kernels at
ten concurrent links this saved about 4% on both ext4 and tmpfs.

Tensile wrote 82,174 single-object outputs into one directory. A full
directory scan after every link would make cleanup quadratic. In an
ext4 reproduction with that many entries, including the teardown child
in the CPU accounting gave 49.9 ms per link before the changes and
3.8 ms afterwards. The parent returned in about 3 ms in both cases.

With eight concurrent jobs in a directory of 82,145 object names,
`bald` linked 2,285 images per second, `bald-elf` 2,422 and Gentoo's LLD
544. This test shuffled 1,500 kernels, pinned the jobs to eight physical
cores including their SMT siblings and waited for teardown. These are
medians of seven runs on ext4 after one warmup, with caching disabled.

On Unix, the device link's opportunistic search for stale files from
other killed processes examines at most 128 directory entries per
output. An old temporary file beyond that limit can remain. Cleanup
of the current link's files and rollback use their exact names and do
not depend on this search.
