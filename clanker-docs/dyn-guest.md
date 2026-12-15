# Live relocation on eight additional architectures

[The guest driver](../verification/dyn_guest.py) extends the
[portable loader comparison](dyn-portable.md) to the eight Bald targets
outside the Debian glibc matrix. It runs machine code on all eight.

| Bald target | Execution environment | Result transport |
| --- | --- | --- |
| Aarch64Be | qemu-aarch64_be | Linux write |
| ArmBe | qemu-armeb, BE8 | Linux write |
| Ppc64Be | qemu-ppc64, big-endian ELFv2 | Linux write |
| Sh4Be | qemu-sh4eb | Linux write |
| Riscv32 | qemu-riscv32 | Linux write |
| LoongArch32 | qemu-system-loongarch64, virt board, LA132 core | UART |
| Riscv32Be | Spike, RV32IM with big-endian data | HTIF |
| Riscv64Be | Spike, RV64IM with big-endian data | HTIF |

Bald links five versioned shared objects for each target and hash style.
Each static observer embeds four files unchanged. Bald also links the
observer. A [freestanding loader](../verification/dyn_guest_loader.c)
copies PT_LOAD segments into separate zeroed guest buffers, reads
PT_DYNAMIC, builds the breadth-first scope from DT_NEEDED and DT_SONAME,
looks up versioned symbols through the SysV or GNU hash chains, and
applies the absolute REL or RELA relocations in guest memory.
The observer reports the four actual load biases, the addresses and
contents of the root slots, both versions in both providers and the leaf.
The two roots reverse provider order. The files exercise SysV, GNU and
dual hash tables, for 48 executions and 768 observed words in total.

[The Lean comparator](../verification/DynPortableLive.lean) reads each
file again, calls the same proved group loader used for the glibc tests
at the four reported biases, and checks every observation. Missing targets,
bad reports and unsuccessful simulator runs fail the guest check.

This is differential execution evidence. The freestanding loader accepts
trusted test fixtures only and assumes their bounds, layout and relocation
classes. It uses the production probe for the expected machine number and
absolute opcode. It exercises a small part of the ELF ABI and has no
operating system loader, memory protection or general dlopen interface.
The C code, guest instruction execution and simulators are outside the
Lean proofs. The first five rows use QEMU's Linux syscall emulation.
The final three run bare metal. None of these eight runs uses glibc.

## Reproduce

On Debian 13 amd64 use the [portable test setup](dyn-portable.md) with
LLVM 22 and add the following packages. Installing through apt pulls in
the shared libraries automatically.

```sh
apt-get install qemu-user qemu-system-misc device-tree-compiler \
  gcc-14-sh4-linux-gnu gcc-14-riscv64-linux-gnu \
  binutils-sh4-linux-gnu binutils-riscv64-linux-gnu \
  build-essential clang git
```

Set `BALD_GUEST_SYSROOTS` to the directory containing `bin/qemu-*`,
`bin/*-linux-gnu-gcc-14` and `bin/spike`. For system installations this
is `/usr`. An extracted package tree works too. For the latter, use
`dpkg-deb -x` under one common directory and point the variable at its
`usr` subdirectory. The test used QEMU 10.0.13, GCC 14.2 and binutils 2.44.
For a minimal extracted tree include the two corresponding `cpp-14-*`
packages and any missing host libraries. These included `libfdt1`,
`libcapstone5`, `libpmem1`, `libslirp0`, `libvdeplug2t64`, `libaio1t64`,
`liburing2`, `libdaxctl1`, `libndctl6`, `libisl23` and `libmpc3`.

Build Spike with dual endianness. Its normal default build lacks this mode.
The following build selects the required base, multiply and privileged
instructions and the overlapping decodes required by Spike. A full
`make -j2 spike` also includes these instructions.

```sh
export PATH="$BALD_GUEST_SYSROOTS/bin:$PATH"
export LD_LIBRARY_PATH="$BALD_GUEST_SYSROOTS/lib/x86_64-linux-gnu${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
git clone https://github.com/riscv-software-src/riscv-isa-sim.git
(
  cd riscv-isa-sim
  git checkout 129eaa195093de986dda812ba283f923f6883062
  git submodule update --init
  mkdir build
  cd build
  CC=gcc CXX=clang++ ../configure --prefix="$BALD_GUEST_SYSROOTS" \
    --enable-dual-endian --without-boost --without-boost-asio \
    --without-boost-regex CFLAGS='-O0 -g0' CXXFLAGS='-O0 -g0'
  extra=$(sed -E -n 's/^DECLARE_OVERLAP[^(]+\(([^,]+),.*/\1/p' \
    ../riscv/overlap_list.h | sort -u | tr '\n' ' ')
  make -j2 'riscv_insn_list=$(riscv_insn_ext_i) $(riscv_insn_ext_m) $(riscv_insn_priv) '"$extra" spike
  install -m755 spike "$BALD_GUEST_SYSROOTS/bin/spike"
)
```

With the compiled Lean modules on `LEAN_PATH` and `CLANG` pointing to
the host LLVM 22 Clang executable, run from the repository root.

```sh
python3 verification/dyn_guest.py --linker target/debug/bald-elf \
  --sysroots "$BALD_GUEST_SYSROOTS" --clang "$CLANG"
```

The guest comparison can run independently of `BALD_PORTABLE_SYSROOTS`.
Set both variables to run both live comparisons in the dynamic check.

## Five additional glibc startup loaders

[The startup test](../verification/dyn_guest_rtld.py) links a fresh
observer against each root via DT_NEEDED. The five QEMU Linux guests
above start real cross-built glibc 2.41 interpreters. Each interpreter
loads and relocates the whole diamond before entering the observer.
After startup the observer follows DT_DEBUG into the live link map.
It reads the object load biases, dynamic tables and already relocated
memory. It uses the same hash and version queries as the freestanding
observer but has no mapping or relocation code in this mode. Lean checks
all 16 words per graph for 30 more executions. The RV32 guests include
an empty double-float ABI object so the DSOs match glibc's ILP32D ABI.

These tests cover startup relocation. They do not require a guest
libc.so or exercise dlopen. Together with the 13 dlopen targets, this
gives live glibc comparisons on 18 Bald targets. The other three use
only the bare-metal comparison above. In glibc 2.41,
`sysdeps/loongarch/preconfigure` explicitly rejects ILP32 and
`sysdeps/riscv/bits/endianness.h` fixes the byte order to little endian.

### Build glibc interpreters

On Debian 13 amd64, add these packages to the guest setup.

```sh
apt-get install gawk bison flex gcc-14-source binutils-source \
  gcc-riscv64-unknown-elf gcc-14-aarch64-linux-gnu \
  gcc-14-arm-linux-gnueabi gcc-14-powerpc64-linux-gnu \
  linux-libc-dev-arm64-cross linux-libc-dev-armel-cross \
  linux-libc-dev-ppc64-cross linux-libc-dev-riscv64-cross \
  linux-libc-dev-sh4-cross
```

Run the [build script](../verification/dyn_guest_build_rtld.sh) in a
fresh working directory without spaces. It builds a big-endian SH linker
because Debian's SH linker only has little-endian emulations. For the
five loaders it uses glibc's rtld compilation and link rules. It supplies
the list of required libc modules directly to avoid building the whole
of libc. The Arm and SH builds use GCC's ABI assembly stubs and small
unsigned arithmetic helpers from the script in place of the unavailable
big-endian libgcc archives. The RISC-V build uses the embedded toolchain's
ILP32D archive. The glibc sources remain unchanged.

```sh
repo=$PWD
work=$(mktemp -d)
(
  set -e
  cd "$work"
  tar xf /usr/src/binutils/binutils-2.44.tar.xz
  tar xf /usr/src/gcc-14/gcc-14.2.0-dfsg.tar.xz \
    gcc-14.2.0/libgcc/config/arm gcc-14.2.0/libgcc/config/sh
  curl -fsSLO https://deb.debian.org/debian/pool/main/g/glibc/glibc_2.41.orig.tar.xz
  echo 'f24aa441021121a79266f0d75242706cab8843a47901fefe74527491807f1998  glibc_2.41.orig.tar.xz' | sha256sum -c -
  tar xf glibc_2.41.orig.tar.xz
  bash "$repo/verification/dyn_guest_build_rtld.sh" >build.log 2>&1
)
export BALD_GUEST_RTLD="$work/loaders"
python3 verification/dyn_guest_rtld.py --linker target/debug/bald-elf \
    --sysroots "$BALD_GUEST_SYSROOTS" --clang "$CLANG" --rtld "$BALD_GUEST_RTLD"
```

For relocated Debian packages put their bin directories on PATH, add
their host library directories to LD_LIBRARY_PATH and set
`BISON_PKGDATADIR` to the extracted `usr/share/bison`. Set
`BALD_GUEST_HEADERS` to the extracted `usr` containing the triples and
`RV32_LIBGCC` to the absolute path to
`usr/lib/gcc/riscv64-unknown-elf/14.2.0/rv32imafdc/ilp32d/libgcc.a`.
The build uses two jobs by default and accepts a `JOBS` override.
Setting `BALD_GUEST_RTLD` together with `BALD_GUEST_SYSROOTS` enables
the extra glibc comparison in the dynamic check.

## Executed mixed groups on five bare-metal configurations

Both RISC-V widths run in both byte orders on Spike. This adds
actual TLSDESC calls on little-endian RV32 and RV64, whose glibc 2.41
loaders lack that relocation. These targets also participate in the
[glibc mixed comparison](dyn-parity.md). The fifth configuration runs
LoongArch32 on a QEMU LA132 CPU.

[The mixed driver](../verification/dyn_guest_mixed.py) assembles
[real guest functions](../verification/dyn_guest_mixed.S) and links a
versioned ET_EXEC and provider.so pair with Bald. The static bootstrap
embeds both files unchanged. A separate
[guest loader](../verification/dyn_guest_mixed.c) reads their program
headers, copies live segments into RAM, and performs the relocations.
It assumes one known provider, one TLS module and a single PLT slot.

The program executes the following steps on the LA132 or Spike.

1. The provider's data and PT_TLS pointers bind to the executable's
   COPY reservation. The loader invokes the private IRELATIVE resolver,
   performs the COPY and installs the relocated TLS image with zero fill.
2. The guest sets the hardware thread pointer. Provider instructions
   compute a dynamic TLS pair and call through the TLS descriptor. The
   loader uses the module ID and biased offset to access the same TLS
   variable. The executable's preinit function reads that variable
   through initial-exec TLS. The provider constructor adds seven.
3. The executable runs twice through Bald's PLT and the public IFUNC
   returns the provider hook. Lazy binding writes the slot on the first
   call. Eager binding writes it before preinit. Uncached binding keeps
   the trampoline and runs the IFUNC twice. The loader records the slot
   and resolver count before and after both calls.
4. The provider destructor adds seven again. The payload, pointers,
   addresses of the callbacks and the chain of function return values
   are read back alongside the slot observations.

[DynGuestMixed.lean](../verification/DynGuestMixed.lean) supplies the
observed DSO bias, TP, TLS block base and descriptor entry to the
mixed group model. It obtains the expected resolver answer from the
versioned hook symbol, replays both calls, and checks the other 36 words
against the model and the callback arithmetic. Three hash styles and
three binding policies give 45 runs and 1,620 checked words. The tests
exercise the machine instructions and the model together. They do not
prove the assembly, the C bootstrap or the simulator implementations.

```sh
python3 verification/dyn_guest_mixed.py --linker target/debug/bald-elf \
  --sysroots "$BALD_GUEST_SYSROOTS" --clang "$CLANG"
```

The script uses the same setup as the eight-target freestanding suite.
The mixed RISC-V observer also uses the Zifencei extension to synchronize
instruction fetch after mapping the executable and DSO.
