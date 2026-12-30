#!/bin/bash
# Inside a new offline guest only.
set -euo pipefail
[[ $0 == /seed/guest.sh && -f /seed/packages && -d /gentoo ]]
cd /
mkdir -p /var/db/repos
mv /gentoo /var/db/repos/gentoo
chmod -R a+rX /var/db/repos/gentoo /seed
bash /seed/configure.sh
cpv=$(cat /seed/packages)
mkdir -p /etc/portage/package.use
cp /seed/package.use /etc/portage/package.use/arcade
atoms=()
for file in /seed/binpkgs/*/*.gpkg.tar; do
    name=${file#/seed/binpkgs/}
    name=${name%.gpkg.tar}
    prefix=$(tar tf "$file" | sed -n '1s@/gpkg-1$@@p')
    test -n "$prefix"
    dir=/var/cache/binpkgs/${name%%-[0-9]*}
    mkdir -p "$dir"
    cp "$file" "$dir/$prefix.gpkg.tar"
    atoms+=("=$name")
done
emaint binhost --fix
emerge --binpkg-changed-deps=n --binpkg-respect-use=n --oneshot --nodeps \
    --usepkgonly --jobs=3 "${atoms[@]}"

# Header-only dependencies absent from the binary index.
if [[ -f /seed/xorgproto-2025.1.tar.xz ]]; then
    tar -xJf /seed/xorgproto-2025.1.tar.xz -C /usr/include --strip-components=2 xorgproto-2025.1/include/X11
fi
if [[ -f /seed/vulkan-headers-1.4.363.0.tar.gz ]]; then
    tar -xzf /seed/vulkan-headers-1.4.363.0.tar.gz -C /usr/include --strip-components=2 \
        Vulkan-Headers-vulkan-sdk-1.4.363.0/include/{vulkan,vk_video}
fi
# Adjust only the named target's unpacked build files, before src_prepare.
cat >> /etc/portage/bashrc <<'SH'
case ${CATEGORY:-}/${PF:-} in
    games-action/gltron-0.70-r3)
        # Gentoo patches configure, but eautoreconf regenerates it from configure.in.
        pre_src_prepare() {
            sed -i -e 's/^CFLAGS="-DSEPARATOR=/CFLAGS="$CFLAGS -DSEPARATOR=/' \
                -e '/^if test "x\$enable_optimize"/,/^fi$/d' configure.in || die
            sed -i 's/^CFLAGS=/AM_CFLAGS=/' lua/src/lib/Makefile.am || die
        }
        pre_src_compile() {
            # Automake's ar and ranlib otherwise stamp every link input with the build time.
            export MAKEFLAGS="${MAKEFLAGS:-} ARFLAGS=crD RANLIB=$(tc-getRANLIB)\ -D"
        } ;;
    games-puzzle/gnurobbo-0.68)
        # With SDL_ttf the pixmap implementation is empty. Retain its macro DWARF.
        pre_src_prepare() {
            printf '\nfont.o: CFLAGS += -g3 -g\n' >> Makefile || die
        } ;;
    games-puzzle/numptyphysics-0.3.8)
        # The ebuild fixes Box2D. The other bundled archive still appends -O2.
        pre_src_prepare() {
            sed -i -e '/^CFLAGS += -g -O2$/d' -e 's/$(AR) rcs /$(AR) rcsD /' \
                external/glaserl/makefile || die
            sed -i -e 's/$(AR) cr /$(AR) crD /' -e 's/$(RANLIB) /$(RANLIB) -D /' \
                external/Box2D/Source/Makefile || die
        } ;;
esac
SH
bash /seed/capture.sh "$cpv"
(cd /var/cache/distfiles && sha256sum -- *) > /corpus/distfiles.sha256
python3 -B /seed/relink.py > /corpus/replay.sha256
