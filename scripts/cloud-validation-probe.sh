#!/usr/bin/env bash
# Prove the relocated toolchains can actually link and run a program.
set -euo pipefail
probe=$(mktemp -d /workspace/tooling/.probe.XXXXXXXX)
trap 'rm -r -- "$probe"' EXIT
cd "$probe"
printf 'int main(void) { return 0; }\n' > main.c
cmake --version
ninja --version
ld.gold --version
musl-gcc -static main.c -o native
./native
g++ -m32 main.c -o i386
"$BALD_TEST_I386_RUNNER" ./i386
for pair in aarch64:aarch64-linux-gnu riscv64:riscv64-linux-gnu arm:arm-linux-gnueabihf ppc64le:powerpc64le-linux-gnu; do
    arch=${pair%:*}
    triple=${pair#*:}
    "$triple-g++" main.c -o "$arch"
    "qemu-$arch-static" -L "/usr/$triple" "./$arch"
done
"$BALD_REFERENCE_MINGW_LD" -m i386pe --verbose >/dev/null
i686-w64-mingw32-gcc main.c -o win32.exe
printf '#include <windows.h>\nint main(void) { GetSystemMetrics(0); return 0; }\n' > win.c
x86_64-w64-mingw32-gcc win.c -o win64.exe -luser32
export WINEPREFIX=$probe/prefix WINEDEBUG=-all
timeout 60 wine ./win64.exe
timeout 30 wine ./win64.exe
timeout 30 wineserver -w
echo "Checked static musl, i386, ARM, AArch64, RISC-V, PPC64LE and Win64. PE32 link only."
