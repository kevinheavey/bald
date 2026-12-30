#!/bin/bash
# Only run inside the disposable guest.
set -euo pipefail
[[ -f /.dockerenv && -f /seed/packages ]]
cd /
chmod -R a+rX /var/db/repos/gentoo /seed
bash /seed/configure.sh
echo 'fde108f718d71b7e472a8bb78a5d0053cbd8c049c03cc3b82d734c747f48ffbf  /usr/x86_64-pc-linux-gnu/binutils-bin/2.47/ld.bfd' | sha256sum -c -
cpv=$(cat /seed/packages)

# Merge only these local artifacts. Let Portage populate the installed database.
shopt -s nullglob
atoms=()
for file in /seed/binpkgs/*/*.gpkg.tar; do
    dep=${file#/seed/binpkgs/}
    dep=${dep%.gpkg.tar}
    prefix=$(tar tf "$file" | sed -n '1s@/gpkg-1$@@p')
    test -n "$prefix"
    dir=/var/cache/binpkgs/${dep%%-[0-9]*}
    mkdir -p "$dir"
    cp "$file" "$dir/$prefix.gpkg.tar"
    atoms+=("=$dep")
done
if (( ${#atoms[@]} )); then
    emaint binhost --fix
    emerge --binpkg-changed-deps=n --binpkg-respect-use=n --oneshot --nodeps --usepkgonly "${atoms[@]}"
fi
mode=$1
case "$cpv" in
    app-misc/splitvt-1.6.6_p7|games-mud/tf-5.0_beta8_p8-r1)
        if [[ $mode != baseline ]]; then
            echo 'CPPFLAGS="-std=gnu17"' >> /etc/portage/make.conf
        fi ;;
esac
if [[ $cpv == app-misc/splitvt-1.6.6_p7 && $mode == retry ]]; then
    # config.c probes this absolute path. glibc 2.43 no longer provides it.
    test ! -e /usr/include/termio.h
    cat > /usr/include/termio.h <<'HEADER'
#include <sys/ioctl.h>
/* Keep libc's winsize. Use Linux's actual TCGETA/TCSETAW struct termio. */
#define winsize splitvt_kernel_winsize
#include <asm/termios.h>
#undef winsize
HEADER
fi
# Scope build workarounds to the one translation unit that needs each.
case "$mode/$cpv" in
    retry/games-mud/tf-5.0_beta8_p8-r1)
        # Keep the legacy conString * assignment visible as a warning.
        echo 'socket.o: CPPFLAGS += -Wno-error=incompatible-pointer-types' > /seed/flags.mk ;;
    retry/media-gfx/gphotofs-1.0)
        echo 'gphotofs-gphotofs.o: AM_CPPFLAGS += -include locale.h' > /seed/flags.mk ;;
esac
if [[ -f /seed/flags.mk ]]; then
    cat >> /etc/portage/bashrc <<'HOOK'
if [[ ${EBUILD_PHASE:-} == compile ]]; then
    export MAKEFILES=/seed/flags.mk
fi
HOOK
fi
bash /seed/capture.sh "$cpv"
cd /var/cache/distfiles
for path in /seed/distfiles/*; do
    sha256sum -- "${path##*/}"
done > /corpus/distfiles.sha256
