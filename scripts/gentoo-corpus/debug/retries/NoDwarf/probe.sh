# Run only inside test_nodwarf.py's disposable build container.
set -euo pipefail
cd /tmp
tar xf -
source env.conf
export CFLAGS CXXFLAGS LDFLAGS
read -ra options <<< "$MAKEOPTS"
mkdir work
cd work
tar xf ../build/distfiles/*
cd */
{
    case $PWD in
        */maloc)
            for patch in mpi asneeded doc; do
                patch -p1 < "../../tree/dev-libs/maloc/files/maloc-1.4-$patch.patch"
            done
            echo 'VPUBLIC int Vio_getc(Vio *thee){  ASC *asc; asc = thee->axdr; return asc->buf[asc->pos++];  }' >> src/vsys/vio.c
            autoreconf -fi
            ./configure --with-doxygen= --with-dot= --disable-triplet --disable-static --disable-mpi
            ;;
        */openlibm-*)
            sed -e '/^OLM_LIBS :=/s/^/#/' -e '/install: /s/install-static//' -i Makefile
            export ARCH=amd64
            ;;
        *) CONFIG_SHELL=/bin/bash ./configure ;;
    esac
    make V=1 "${options[@]}" > ../log 2>&1 || { tail -40 ../log; exit 1; }
} >&2
case $PWD in
    */maloc)
        test -s src/aaa_lib/.libs/libmaloc.so
        line=$(grep '^libtool: link: .* -shared ' ../log)
        [[ $line != *whole-archive* ]]
        set -- src/{base,vsys,vsh,psh}/.libs/*.o
        for obj; do [[ " $line " == *" ../${obj#src/} "* ]]; done
        ;;
    */openlibm-*)
        test -s libopenlibm.so
        set -- */*.o
        for obj; do [[ $obj == *.c.o ]]; done
        ;;
    */which-*) test -s which; set -- *.o ;;
    */time-*) test -s src/time; set -- src/time.o src/rusage-kb.o ;;
    */cpuid2cpuflags-*) test -s cpuid2cpuflags; set -- src/*.o ;;
    *) exit 1 ;;
esac
tar cf - "$@"
