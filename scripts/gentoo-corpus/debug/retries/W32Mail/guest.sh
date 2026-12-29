#!/bin/bash
set -euo pipefail
cd /
chmod -R a+rX /var/db/repos/gentoo /seed
bash /seed/configure.sh
cpv=$(cat /seed/packages)
shopt -s nullglob
deps=(/seed/binpkgs/*/*.gpkg.tar)
if (( ${#deps[@]} )); then
    atoms=()
    for file in "${deps[@]}"; do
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
    grep "^CPV:" /var/cache/binpkgs/Packages
    emerge --binpkg-changed-deps=n --binpkg-respect-use=n --oneshot --nodeps --usepkgonly "${atoms[@]}"
fi
# The pilot compile helper exits before installing its bashrc fragment.
cat >> /etc/portage/bashrc <<'EOF'
if [[ ${EBUILD_PHASE:-} == compile ]]; then
    printf '%s\n' "$A" > /corpus/archives
fi
EOF
case "$cpv" in
    mail-filter/gld-1.7-r4)
        patchdir=/etc/portage/patches/mail-filter/gld-1.7-r4
        mkdir -p "$patchdir"
        cat > "$patchdir/socklen.patch" <<'EOF'
--- a/sockets.c
+++ b/sockets.c
@@ -637 +637 @@
-size_t foo=sizeof(struct sockaddr_in);
+socklen_t foo=sizeof(struct sockaddr_in);
@@ -725 +725 @@
-size_t foo=sizeof(serv.sin);
+socklen_t foo=sizeof(serv.sin);
EOF
        ;;
    mail-filter/exim-geoip-0.1-r1)
        patchdir=/etc/portage/patches/mail-filter/exim-geoip-0.1-r1
        mkdir -p "$patchdir"
        cat > "$patchdir/log-write.patch" <<'EOF'
--- a/exim-geoipv6-dlfunc.c
+++ b/exim-geoipv6-dlfunc.c
@@ -76 +76 @@
-			log_write(0, LOG_MAIN, US"geoipv6: Failed to open"
+			log_write(LOG_MAIN, "geoipv6: Failed to open"
@@ -90 +90 @@
-			log_write(0, LOG_MAIN, US"geoipv6: Failed to open"
+			log_write(LOG_MAIN, "geoipv6: Failed to open"
EOF
        (
            cd /tmp
            tar xf /seed/exim.tar.xz
            cd exim-4.100.2
            sed 's/^EXIM_USER=$/EXIM_USER=nobody/' src/EDITME > Local/Makefile
            cat >> Local/Makefile <<'EOF'
USE_OPENSSL=yes
TLS_LIBS=-lssl -lcrypto
EXPAND_DLFUNC=yes
HAVE_LOCAL_SCAN=yes
EOF
            make makefile
            make -C build-* config.h
            mkdir -p /usr/include/exim
            cp build-*/config.h src/{mytypes,store,local_scan}.h /usr/include/exim/
        ) ;;
    mail-filter/mapson-3.3.1)
        patchdir=/etc/portage/patches/mail-filter/mapson-3.3.1
        mkdir -p "$patchdir"
        cat > "$patchdir/prototype.patch" <<'EOF'
--- a/hashcash/sha1.h
+++ b/hashcash/sha1.h
@@ -59 +59,3 @@
 void SHA1_Init_With_IV( SHA1_ctx*, const byte[ SHA1_DIGEST_BYTES ] );
+void SHA1_Transform( word32[ SHA1_DIGEST_WORDS ],
+                     const byte[ SHA1_INPUT_BYTES ] );
EOF
        mkdir -p /var/mail
        echo 'export ac_cv_path_mta=/usr/sbin/sendmail' >> /etc/portage/bashrc ;;
    net-mail/asmail-2.1-r4)
        tar xf /seed/proto -C /usr/include --strip-components=2 xorgproto-2025.1/include/X11
        # configure removes literal -g. Restore the complete compile flags.
        cat >> /etc/portage/bashrc <<'EOF'
if [[ ${EBUILD_PHASE:-} == compile ]]; then
    export MAKEFLAGS='CCFLAGS=-D_REENTRANT\ -O0\ -g\ -pipe'
fi
EOF
        ;;
esac
bash /seed/capture.sh "$cpv"
