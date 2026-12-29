#!/bin/bash
set -euo pipefail
cd /
tree=/var/db/repos/gentoo
if [[ $1 == setup ]]; then
    mkdir -p "$tree"
    tar xzf /tree.tgz --strip-components=1 -C "$tree"
    chmod -R a+rX "$tree" /seed
    echo 'fde108f718d71b7e472a8bb78a5d0053cbd8c049c03cc3b82d734c747f48ffbf  /usr/x86_64-pc-linux-gnu/binutils-bin/2.47/ld.bfd' | sha256sum -c -
    bash /seed/configure.sh
    chmod +x /seed/direct.py
    for name in ld ld.bfd x86_64-pc-linux-gnu-ld; do
        ln -s /usr/lib/corpus/ld-capture "/seed/$name"
        for dir in /usr/local/bin /usr/libexec/gcc/x86_64-pc-linux-gnu/16; do
            ln -sf /seed/direct.py "$dir/$name"
        done
    done
    # With TBB disabled this translation unit contains no definitions.
    echo 'spqr_parallel.lo: CXXFLAGS += -g3' > /seed/spqr.mk
    echo 'umfpack_gn_global.lo umf_di_dump.lo umf_dl_dump.lo umf_zi_dump.lo umf_zl_dump.lo: CFLAGS += -g3' > /seed/umf.mk
    cat >> /etc/portage/bashrc <<'EOF'
if [[ ${CATEGORY:-}/${PF:-} == sci-libs/coinor-csdp-6.2.0 && ${EBUILD_PHASE:-} == compile ]]; then
    export MAKEFLAGS='CC=x86_64-pc-linux-gnu-gcc\ -std=gnu17'
fi
if [[ ${CATEGORY:-}/${PF:-} == sci-libs/spqr-2.0.9-r4 && ${EBUILD_PHASE:-} == compile ]]; then
    export MAKEFILES=/seed/spqr.mk
elif [[ ${CATEGORY:-}/${PF:-} == sci-libs/umfpack-5.7.9-r1 && ${EBUILD_PHASE:-} == compile ]]; then
    export MAKEFILES=/seed/umf.mk
fi
EOF
    exit
fi
cpv=$1
if [[ -d /corpus ]]; then mv /corpus "/previous-${cpv#*/}"; fi
grep -Fxq -- "$cpv" /seed/packages
# Match runtime-root.py's image overlay. Delay CHOLMOD until its consumers.
python3 /seed/evidence.py prepare "$cpv" > /tmp/required
while read -r pf; do
    pkg="/seed/bin/$pf.gpkg.tar"
    tar -xOf "$pkg" --wildcards '*/image.tar.*' --exclude='*.sig' > /tmp/image.tar
    tar -xf /tmp/image.tar --strip-components=1 --keep-directory-symlink -C /
done < /tmp/required
if [[ -d /usr/lib64/blas-lapack-aux-wrapper ]]; then
    for lib in blas lapack; do
        ln -sf "blas-lapack-aux-wrapper/lib$lib.so.3" "/usr/lib64/lib$lib.so.3"
    done
fi
ldconfig
# Root's OpenMP probes and Portage's build user must share hash buckets.
sed '/^bash \/seed\/compile.sh /i mkdir -m1777 /corpus/{store,hcache}/{0,1,2,3,4,5,6,7,8,9,a,b,c,d,e,f}{0,1,2,3,4,5,6,7,8,9,a,b,c,d,e,f}' \
    /seed/capture.sh > /tmp/sparse-capture.sh
bash /tmp/sparse-capture.sh "$cpv"
python3 /seed/evidence.py check "$cpv"
