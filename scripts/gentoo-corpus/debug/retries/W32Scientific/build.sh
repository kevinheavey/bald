#!/bin/bash
# Only inside the disposable container.
set -euo pipefail
cd /job
export CATEGORY=${1%/*} PF=${1#*/} A=$2
echo "A=$A"
sha256sum "build/distfiles/$A"
shopt -s nullglob
for pkg in *.gpkg; do
    member=$(tar tf "$pkg" | grep -E '/image.tar.(xz|zst)$')
    case "$member" in
        *.xz) decompress=xz ;;
        *.zst) decompress=zstd ;;
    esac
    tar xOf "$pkg" "$member" | "$decompress" -dc |
        tar xf - --no-same-owner --strip-components=1 --keep-directory-symlink -C /
done
mkdir -p /etc/corpus /corpus/records/links /corpus/store
chmod +x bin/ld
tar xf "build/distfiles/$A" --no-same-owner
export CFLAGS="-O0 -g -pipe" CXXFLAGS="-O0 -g -pipe" FFLAGS="-O0 -g -pipe"
export LDFLAGS="-Wl,-O1 -Wl,--as-needed -Wl,-z,pack-relative-relocs"
case "$PF" in
punc-*)
    tar xf superlu-7.0.1.tar.gz --no-same-owner
    cmake -S superlu-7.0.1 -B slu -DCMAKE_INSTALL_PREFIX=/usr -DCMAKE_INSTALL_LIBDIR=lib64 \
        -Denable_tests=OFF -Denable_examples=OFF -Denable_fortran=OFF -DBUILD_SHARED_LIBS=ON \
        -DTPL_BLAS_LIBRARIES=/usr/lib64/libblas.so
    cmake --build slu -j4 --target install
    ;;
skribilo-*)
    export PKG_CONFIG_PATH=/usr/share/guile-data/3.0/pkgconfig
    export GUILE=guile-3.0 GUILD=guild-3.0 GUILE_AUTO_COMPILE=0 EMACS=no EMACSLOADPATH=/dev/null
    tar xf guile-lib-0.2.7.tar.gz --no-same-owner
    export GUILE_LOAD_PATH=/job/guile-lib-0.2.7/src
    ;;
ghdl-*)
    export PATH=/usr/x86_64-pc-linux-gnu/gcc-bin/15:$PATH
    ;;
esac
gcc --version
echo bfd >/etc/corpus/mode
export EBUILD_PHASE=compile
export CC="gcc -B/job/bin/" CXX="g++ -B/job/bin/"
apply_patch_file() {
    patch -p1 --fuzz=0 < "/job/tree/$CATEGORY/${PF%%-*}/files/$1.patch"
}
case "$PF" in
gcal-4.1-r3)
    cd gcal-4.1
    for fix in glibc228 configure-clang16 fortify fix-ncurses; do
        apply_patch_file "gcal-4.1-$fix"
    done
    autoreconf -fi
    CPPFLAGS=-D_GNU_SOURCE LIBS=-lunistring CFLAGS="$CFLAGS -std=gnu17" \
        ./configure --prefix=/usr --disable-rpath --enable-nls --enable-term --enable-unicode
    make -j3 -C lib
    make -j3 -C src
    targets=(src/{gcal,gcal2txt,tcal,txt2gcal})
    ;;
skribilo-0.10.0-r101)
    cd skribilo-0.10.0
    sed -i 's/for ac_prog in ploticus pl/for ac_prog in ploticus/' configure
    ./configure --prefix=/usr
    make -C src/guile -j2 V=1
    test -s src/guile/skribilo/config.go
    echo 'Guile bytecode only, no native candidate'
    exit 0
    ;;
ghdl-6.0.0)
    cd ghdl-6.0.0
    apply_patch_file ghdl-4.0.0_pre20231218-no-pyunit
    ADA_FLAGS="$CFLAGS" CC=gcc CXX=g++ sh ./configure --disable-werror --libdir=lib64 --prefix=/usr --enable-libghdl --enable-synth
    make V=1 OPT_FLAGS="$CFLAGS" LIB_CFLAGS="$CFLAGS" LDFLAGS="-B/job/bin/ $LDFLAGS" default_paths.ads ghdl_mcode
    targets=(ghdl_mcode)
    ;;
punc-1.5-r1)
    cd punc
    sed 's:punc/slu_ddefs.h:superlu/slu_ddefs.h:g' src/superlu/punc/vsuperlu.h > vsuperlu.h
    sed 's:punc/umfpack.h:umfpack.h:g' src/umfpack/punc/vumfpack.h > vumfpack.h
    rm -r src/{amd,blas,lapack,arpack,superlu,umfpack}
    cp tools/tests/pmg/*.{f,c} src/pmg/
    cp src/pmg/vpmg.h src/vf2c/punc/
    for fix in 1.5-linking 1.4-doc punc-1.5-explicit-main; do apply_patch_file "$fix"; done
    autoreconf -fi
    export FETK_INCLUDE=/usr/include FETK_LIBRARY=/usr/lib64
    export FETK_BLAS_LIBRARY=/usr/lib64 FETK_ARPACK_LIBRARY=/usr/lib64 FETK_UMFPACK_LIBRARY=/usr/lib64
    export FETK_CGCODE_LIBRARY=/usr/lib64 FETK_AMD_LIBRARY=/usr/lib64
    FETK_LAPACK_LIBRARY=$(pkg-config --libs lapack)
    FETK_SUPERLU_LIBRARY=$(pkg-config --libs superlu)
    export FETK_LAPACK_LIBRARY FETK_SUPERLU_LIBRARY
    export LD_LIBRARY_PATH=/usr/lib64/blas-lapack-aux-wrapper
    CFLAGS="$CFLAGS -std=gnu17 -fno-eliminate-unused-debug-symbols -fno-eliminate-unused-debug-types" ./configure --prefix=/usr --libdir=/usr/lib64 \
        --enable-vf2cforce --disable-static --disable-triplet --with-doxygen= --with-dot= --disable-vdebug
    grep -q '^ac_cv_lib_umfpack_umfpack_di_numeric=yes' config.log || {
        grep -C8 'checking for umfpack_di_numeric' config.log
        exit 1
    }
    # Pass the same convenience archive members directly to the final linker.
    make -C src/base -j3
    make -C src/vf2c -j3
    objects=$(make -s -C src/vf2c --no-print-directory --eval='members: ; @echo $(addprefix ../vf2c/,$(libvf2c_la_OBJECTS))' members)
    make -C src/aaa_lib BASE_LIBS=../base/punc_base.lo VF2C_LIBS="$objects"
    targets=(src/aaa_lib/.libs/lib{punc,vf2c}.so)
    # The final DSO can also include optimized system archive members.
    readelf -wi -wN "${targets[1]}" | awk '/DW_AT_producer/ {line=$0} /DW_AT_name/ && line {if (line ~ /-O2/) print line, $0; line=""}'
    objects=(src/base/.libs/punc_base.o src/vf2c/.libs/*.o)
    python3 /job/verify.py "${objects[@]}"
    echo "Verified ${#objects[@]} package objects"
    ;;
reduze-2.4-r1)
    cd reduze-2.4
    apply_patch_file reduze-2.4-cmake
    apply_patch_file reduze-2.2-db
    # libstdc++ 16 invokes set comparators through const references.
    sed -i "/bool operator()(const .*const / s/) {/) const {/" \
        reduze/{int.h,job_analyzediagrams.cpp,job_finddiagramshifts.cpp}
    # Both subprojects append -O2 after CXXFLAGS. Preserve non-DEBUG semantics.
    sed -i -e "s/add_definitions (-O2)/add_definitions (-O0)/" reduze/CMakeLists.txt
    sed -i -e "s/-O2 -Wall/-O0 -Wall/" yaml/CMakeLists.txt
    cmake -S . -B build -DCMAKE_POLICY_VERSION_MINIMUM=3.5 -DCMAKE_DISABLE_FIND_PACKAGE_Git=ON \
        -DCMAKE_CXX_STANDARD=14 -DUSE_HASH_TABLE=ON -DUSE_DATABASE=OFF -DENABLE_EXAMPLES=OFF -DUSE_MPI=OFF
    cmake --build build -j2 --target reduze --verbose
    targets=(build/reduze/reduze)
    ;;
*) exit 2 ;;
esac
if [[ $PF != punc-* ]]; then python3 /job/verify.py "${targets[@]}"; fi
sha256sum "${targets[@]}"
