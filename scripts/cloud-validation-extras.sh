#!/usr/bin/env bash
# One-time, unprivileged Debian trixie snapshot preparation. Keep this off the
# startup path: Debian may retire files even when the snapshot is still valid.
# SHA-256 pins from signed Debian trixie amd64 indexes (2026-09-12,
# 2026-11-21 for glibc). Never add a repository or install as root.
set -euo pipefail
cd "$(dirname "$0")"
manifest=$PWD/cloud-validation.sha256
tooling=/workspace/tooling
cache=$tooling/validation-archives
mkdir -p "$cache"
key=$(sha256sum "$manifest" cloud-validation-extras.sh | sha256sum | cut -c1-16)
root=$tooling/validation-$key
if [[ ! -e $root/.complete ]]; then
    # Never update the active installation in place.
    stage=$(mktemp -d "$tooling/.validation.XXXXXXXX")
    trap 'if [[ -d $stage ]]; then rm -r -- "$stage"; fi' EXIT
    export cache
    xargs -n2 -P4 bash -ec '
        file=$cache/${2##*/}
        if echo "$1  $file" | sha256sum --quiet -c - 2>/dev/null; then exit; fi
        curl -fsSL --proto =https --retry 2 --max-time 180 "https://deb.debian.org/debian/$2" -o "$file.part"
        echo "$1  $file.part" | sha256sum --quiet -c -
        mv "$file.part" "$file"
    ' fetch < "$manifest"
    while read -r digest path; do
        dpkg-deb -x "$cache/${path##*/}" "$stage"
    done < "$manifest"
    cd "$stage/usr"
    # Debian alternatives and Debian's absolute paths are absent outside /usr.
    for arch in x86_64 i686; do
        for tool in gcc g++ gcc-ar gcc-ranlib gcc-nm; do
            ln -s "$arch-w64-mingw32-$tool-posix" "bin/$arch-w64-mingw32-$tool"
        done
    done
    # The x64 ld also supports -m i386pe but Debian splits its scripts.
    cp i686-w64-mingw32/lib/ldscripts/i386pe.x* x86_64-w64-mingw32/lib/ldscripts/
    mkdir -p multilib
    for pair in aarch64:aarch64-linux-gnu riscv64:riscv64-linux-gnu arm:arm-linux-gnueabihf ppc64le:powerpc64le-linux-gnu; do
        arch=${pair%:*}
        triple=${pair#*:}
        # Some tests invoke the static name or pass the distro sysroot directly.
        cat > "multilib/qemu-$arch" <<'QEMU'
#!/bin/bash
arch=${0##*/qemu-}
arch=${arch%-static}
usr=/workspace/tooling/validation/usr
case "$arch" in
    arm) triple=arm-linux-gnueabihf ;;
    ppc64le) triple=powerpc64le-linux-gnu ;;
    *) triple=$arch-linux-gnu ;;
esac
distro=/usr/$triple
if [[ ! -d $distro ]]; then
    if [[ ${QEMU_LD_PREFIX:-$distro} == "$distro" ]]; then
        export QEMU_LD_PREFIX=$usr/$triple
    fi
    if [[ $1 == -L && $2 == "$distro" ]]; then
        shift 2
        set -- -L "$usr/$triple" "$@"
    fi
fi
exec "$usr/bin/qemu-$arch" "$@"
QEMU
        chmod +x "multilib/qemu-$arch"
        ln -s "qemu-$arch" "multilib/qemu-$arch-static"
        for tool in gcc g++; do
            printf '#!/bin/sh\nexec "%s/usr/bin/%s-%s-14" --sysroot="%s" "$@"\n' \
                "$root" "$triple" "$tool" "$root" > "bin/$triple-$tool"
            chmod +x "bin/$triple-$tool"
        done
    done
    sed -i "s|/usr/|$root/usr/|g; s|/lib/ld-musl-x86_64.so.1|$root/usr/lib/x86_64-linux-musl/libc.so|" \
        lib/x86_64-linux-musl/musl-gcc.specs bin/x86_64-linux-musl-gcc
    # The kernel rejects i386 ELF. Use the test harness's ENOEXEC runner.
    sed -i -E "s| /(usr/)?lib32/| $root/usr/lib32/|g; s| /lib/ld-linux.so.2| $root/usr/lib32/ld-linux.so.2|" lib32/libc.so
    cat > multilib/qemu-i386 <<'QEMU'
#!/bin/sh
usr=/workspace/tooling/validation/usr
exec "$usr/bin/qemu-i386" -E "LD_LIBRARY_PATH=${LD_LIBRARY_PATH:+$LD_LIBRARY_PATH:}$usr/lib32" "$@"
QEMU
    chmod +x multilib/qemu-i386
    ln -s qemu-i386 multilib/qemu-i386-static
    for tool in gcc g++ cc c++; do
        cat > "multilib/$tool" <<'WRAPPER'
#!/bin/sh
for arg do
    if [ "$arg" = -m32 ]; then
        usr=/workspace/tooling/validation/usr
        set -- -B"$usr/lib/gcc/x86_64-linux-gnu/14/32/" -B"$usr/lib32/" \
            -isystem "$usr/include/x86_64-linux-gnu/c++/14/32" \
            -isystem "$usr/include/x86_64-linux-gnu" -isystem /usr/include/x86_64-linux-gnu \
            -Wl,--dynamic-linker,"$usr/lib32/ld-linux.so.2" "$@"
        break
    fi
done
exec "/usr/bin/${0##*/}" "$@"
WRAPPER
        chmod +x "multilib/$tool"
    done
    # Use the real loader path so Wine can find its own server on re-exec.
    sed -i "s|=/usr/lib/wine/|=$root/usr/lib/wine/|" lib/wine/wineserver
    mkdir -p share/wine/wine
    ln -s ../nls share/wine/wine/nls
    cp x86_64-w64-mingw32/lib/zlib1.dll lib/x86_64-linux-gnu/wine/x86_64-windows/
    printf '#!/bin/sh\nexec "%s/usr/lib/wine/wine64" "$@"\n' "$root" > bin/wine
    chmod +x bin/wine
    ln -s wine bin/wine64
    ln -s ../lib/wine/wineserver bin/wineserver
    touch "$stage/.complete"
    mv -T "$stage" "$root"
fi
ln -sfnT "$root" "$tooling/validation"
echo "Prepared $root"
