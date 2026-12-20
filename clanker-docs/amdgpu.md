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
needs `llvm-ar` and the bitcode case needs `llvm-as` and LLVMgold. Check
the output for skips.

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
When comparing two compiler invocations, give both the same `-cuid`
value for that source. Clang otherwise derives the compilation unit ID
from the command line, so changing the linker path can change an export.

## Gentoo replay on 20 December 2026

The [Gentoo linker corpus](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus)
v6 contained 97,130 invocations with `machine=amdgpu` across twelve packages.
The input magic separated native objects from bitcode, including bitcode
files ending in `.o`. Replays used the captured command lines with input
and output paths remapped into scratch directories, including paths in
response files. Gentoo's LLD 23.1.6 reproduced every recorded output
SHA-256. Bald used Gentoo's LLVMgold 23.1.6 for bitcode. Caching was off.

| Inputs | Successful links | Kernel descriptors | Dynamic relocations |
| --- | ---: | ---: | ---: |
| Native ELF | 84,407 | 178,994 | 19,566 |
| LLVM bitcode | 12,723 | 515,083 | 585 |

The checks compared ELF identification and flags, exported symbols and
their offsets, AMDGPU notes, loader relocations, 64-byte kernel descriptors
and the entry points they address. The AMD Code Object Manager reported
the same ISA and kernel results for both linkers. There were 1,697 native
outputs without a kernel metadata list in either linker. The machine had
no GPU available to run the kernels.

In 12 native RCCL images, 75,942 instruction fields differed because the
linkers placed strings and constants differently. The check decoded the
relocated fields against the input relocations and verified the pointed-to
bytes in both images. In 632 bitcode images, 11,382 instruction fields
differed. Decoding the PC-relative address pairs recovered the same target
offsets or string contents. The other instruction bytes matched.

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

On Unix, the device link's opportunistic search for stale files from
other killed processes examines at most 128 directory entries per
output. An old temporary file beyond that limit can remain. Cleanup
of the current link's files and rollback use their exact names and do
not depend on this search.
