#!/usr/bin/env bash
# Run from a fresh directory with glibc-2.41, gcc-14.2.0 and binutils-2.44.
# See clanker-docs/dyn-guest.md for source versions and prerequisites.
set -euo pipefail

root=$PWD
headers=${BALD_GUEST_HEADERS:-/usr}
jobs=${JOBS:-2}
mkdir -p loaders

# Debian's sh4-linux-gnu ld offers only little-endian emulations.
(
    mkdir -p sh-ld
    cd sh-ld
    ../binutils-2.44/configure --target=sh4eb-linux-gnu --disable-gprofng \
        --disable-werror --disable-nls --disable-gdb --disable-gas --disable-gprof \
        --disable-binutils --without-zstd CFLAGS='-O0 -g0'
    make -j"$jobs" all-ld MAKEINFO=true
    cp ld/ld-new ld/ld
    cp ld/ld ../loaders/sh4eb-ld
)

# Debian ships the ARM and SH compiler helper archives in little endian.
# Build the matching ABI stubs from GCC and supply the unsigned arithmetic
# helpers they need. These are linked only into the two guest interpreters.
build_helpers() {
    local mach=$1
    shift
    "${cc[@]}" -fPIC -O2 "$@" -c "$root/gcc-14.2.0/libgcc/config/$mach/lib1funcs.S" -o abi.o
    "${cc[@]}" -fPIC -O2 -ffreestanding -x c -c -o arithmetic.o - <<'END'
typedef unsigned long long U;
U __udivmoddi4(U n, U d, U *rem) {
    U q = 0, r = 0;
    for (unsigned i = 0; i < 64; ++i) {
        r = (r << 1) | (n >> 63);
        n <<= 1;
        q <<= 1;
        if (r >= d) {
            r -= d;
            q |= 1;
        }
    }
    if (rem) *rem = r;
    return q;
}
U __udivdi3(U n, U d) { return __udivmoddi4(n,d,0); }
U __umoddi3(U n, U d) { U r; __udivmoddi4(n,d,&r); return r; }
int __clzsi2(unsigned x) {
    int n = 0;
    while (n < 32 && !(x >> 31)) { x <<= 1; n++; }
    return n;
}
END
    "$AR" rcs libgcc.a abi.o arithmetic.o
}

build_rtld() (
    local target=$1 triple=$2 host=$3
    shift 3
    mkdir -p "build-$target"
    cd "build-$target"
    local cc=( "$(command -v "$triple-gcc-14")" "$@" )
    local bin
    bin=$(dirname "${cc[0]}")
    export CXX=false AR="$bin/$triple-ar" LD="$bin/$triple-ld" AS="$bin/$triple-as"
    export OBJCOPY="$bin/$triple-objcopy" RANLIB="$bin/$triple-ranlib" READELF="$bin/$triple-readelf"
    local extra=() sysdep= archio= misc= strings= signal=
    case "$target" in
        ArmBe)
            build_helpers arm -DL_aeabi_uldivmod -DL_dvmd_tls
            extra=("$PWD/rtld-global-offsets.h" "$PWD/tlsdesc.h")
            archio=stat_t64_cp strings=strcpy signal=sigrestorer
            ;;
        Aarch64Be) extra=("$PWD/rtld-global-offsets.h" "$PWD/tlsdesc.h") ;;
        Ppc64Be)
            extra=("$PWD/rtld-global-offsets.h" "$PWD/tcb-offsets.h")
            sysdep=sysdep
            ;;
        Riscv32)
            cp "${RV32_LIBGCC:-$(riscv64-unknown-elf-gcc -march=rv32imafdc -mabi=ilp32d -print-libgcc-file-name)}" libgcc.a
            misc=hwprobe
            ;;
        Sh4Be)
            build_helpers sh -DL_div_table
            export LD="$root/sh-ld/ld/ld"
            extra=("$PWD/tcb-offsets.h")
            sysdep=sysdep archio=stat_t64_cp
            ;;
    esac
    if [[ -f libgcc.a ]]; then cc+=("-L$PWD"); fi
    export CC="${cc[*]}"
    ../glibc-2.41/configure --build=x86_64-linux-gnu --host="$host" \
        --with-headers="$headers/$triple/include" --prefix=/usr --disable-werror \
        --disable-profile --disable-multi-arch --without-selinux CFLAGS=-O2
    make -j"$jobs" -r -C ../glibc-2.41/csu objdir="$PWD" \
        "$PWD/rtld-sizes.h" "$PWD/csu/abi-tag.h" "${extra[@]}"
    make -j"$jobs" -r -C ../glibc-2.41/elf objdir="$PWD" "$PWD/elf/dl-allobjs.os"

    # Normally elf/Makefile discovers this list by trial-linking all of
    # libc_pic.a. Specify its inputs to build only the rtld objects, using
    # glibc's own rtld-Rules, final link and undefined symbol checks.
    awk '{
        printf "rtld-%s +=", $1
        for (i = 2; i <= NF; ++i) printf " %s.os", $i
        print ""
        dirs=dirs " " $1
    } END { print "rtld-subdirs ="dirs }' >elf/librtld.mk <<END
csu $sysdep check_fds errno
io $archio lseek64 close_nocancel fcntl_nocancel fstat64 fstatat64 lstat64 open64_nocancel open_nocancel pread64_nocancel read_nocancel stat64 write_nocancel access lseek openat64
posix _exit environ getpid uname
dirent getdents64 closedir fdopendir readdir64 rewinddir
malloc scratch_buffer_set_array_size
nptl lowlevellock
setjmp __longjmp setjmp
misc atomic_wide_counter mmap64 mmap mprotect munmap $misc setvmaname
gmon profil prof-freq
elf dl-addr-obj dl-find_object
stdlib getenv
string $strings wordcopy strchrnul memchr memcmp memcpy memmove memset stpcpy strchr strcmp strcspn strdup strerrorname_np strlen strncmp strnlen
signal $signal libc_sigaction
time setitimer
stdio-common errname
END
    make -j"$jobs" -r -C ../glibc-2.41/elf objdir="$PWD" \
        -o "$PWD/elf/librtld.mk" "$PWD/elf/ld.so"
    cp elf/ld.so "$root/loaders/$target.so"
)

build_rtld Aarch64Be aarch64-linux-gnu aarch64_be-linux-gnu -mbig-endian -mno-outline-atomics
build_rtld ArmBe arm-linux-gnueabi armeb-linux-gnueabi -mbig-endian -march=armv7ve
build_rtld Ppc64Be powerpc64-linux-gnu powerpc64-linux-gnu -mabi=elfv2
build_rtld Riscv32 riscv64-linux-gnu riscv32-linux-gnu -march=rv32gc -mabi=ilp32d
build_rtld Sh4Be sh4-linux-gnu sh4eb-linux-gnu -mb "-B$root/sh-ld/ld"
