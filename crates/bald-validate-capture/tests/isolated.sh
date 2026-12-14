#!/bin/bash
# Opt-in Debian x86-64 smoke test. Pass paths to bald, link_snapshot and bald-validate.
set -euo pipefail
linker=$(realpath "$1")
snapshot=$(realpath "$2")
validator=$(realpath "$3")
root=$(mktemp -d)
trap 'rm -rf "$root"' EXIT
mkdir -p "$root"/{build,saved}
cd "$root/build"
mkdir -p "real sdk/lib" "real sdk/lib extra" "rsp dir" shim
ln -s "real sdk" sdk
ln -s "$linker" bald
cat >shim/ld.bfd <<'EOF'
#!/bin/sh
exec "$snapshot" run "$destination" "$PWD/bald" --flavor "$flavor" "$@" >"$destination.pin"
EOF
chmod +x shim/ld.bfd
ln -s ld.bfd shim/ld.lld
printf '.text\n.globl hello\nhello: ret\n.section .note.GNU-stack,"",@progbits\n' | as -o hello.o
ar crs 'sdk/lib extra/libhello.a' hello.o
echo 'SEARCH_DIR("sdk/lib extra") INCLUDE "inner inc.ld"' >sdk/lib/libscript.a
echo 'GROUP(-lhello)' >'sdk/lib extra/inner inc.ld'
echo '-L=/early -L=/early -L=/lib -lscript' >'compiler inner'
echo '@compiler\ inner --no-incremental' >'rsp dir/outer'
echo 'extern void hello(void); void _start(void) { hello(); }' >'start c.c'
cat >start.rs <<'RS'
#![no_std]
#![no_main]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! { loop {} }
extern "C" { fn hello(); }
#[no_mangle]
pub extern "C" fn _start() { unsafe { hello() } }
RS

export snapshot destination flavor
for compiler in gcc clang rustc; do
    destination="$root/saved/$compiler"
    flavor=ld.bfd
    if [[ $compiler = clang ]]; then flavor=ld.lld; fi
    args=(-B"$PWD/shim/" -fuse-ld="${flavor#ld.}" -static -nostdlib --sysroot="$PWD/sdk" '-Wl,@rsp dir/outer')
    if [[ $compiler = rustc ]]; then
        rustc start.rs -Cpanic=abort -Crelocation-model=static -Clinker=cc -Clink-self-contained=-linker \
            -Clink-arg=-fno-use-linker-plugin "${args[@]/#/-Clink-arg=}" -o 'rust output'
    else
        "$compiler" 'start c.c' "${args[@]}" -o "$compiler output"
    fi
done

cd "$root"
rm -rf build
for compiler in gcc clang rustc; do
    echo "$compiler"
    bwrap --clearenv --ro-bind "$validator" /check --ro-bind "$root/saved/$compiler" /capture \
        --ro-bind /lib64/ld-linux-x86-64.so.2 /lib64/ld-linux-x86-64.so.2 \
        --ro-bind /lib/x86_64-linux-gnu/libc.so.6 /lib/x86_64-linux-gnu/libc.so.6 \
        --ro-bind /lib/x86_64-linux-gnu/libgcc_s.so.1 /lib/x86_64-linux-gnu/libgcc_s.so.1 \
        -- /check --replay-capture /capture "$(cat "saved/$compiler.pin")"
done
