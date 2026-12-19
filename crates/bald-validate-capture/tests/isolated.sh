#!/bin/bash
# Linux x86-64. Pass bald, link_snapshot, bald-validate and optionally a new transfer directory.
set -euo pipefail
linker=$(realpath "$1")
snapshot=$(realpath "$2")
validator=$(realpath "$3")
bundle=
if [[ $# == 4 ]]; then bundle=$(realpath -m "$4"); fi
root=$(mktemp -d)
target=/dev/shm
if [[ $(stat -c %d "$root") == "$(stat -c %d "$target")" ]]; then target=/tmp; fi
transfer=$(mktemp -d "$target/bald-replay.XXXXXX")
trap 'rm -rf "$root" "$transfer"' EXIT
[[ $(stat -c %d "$root") != "$(stat -c %d "$transfer")" ]]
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
echo 'GROUP(-lhello) ASSERT(ADDR(.text) == ALIGN(ADDR(.text), 0x1000), "unexpected text address")' >'sdk/lib extra/inner inc.ld'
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

export snapshot
pids=()
for compiler in gcc clang rustc; do
    (
        export destination="$root/saved/$compiler"
        export flavor=ld.bfd
        if [[ $compiler = clang ]]; then flavor=ld.lld; fi
        args=(-B"$PWD/shim/" -fuse-ld="${flavor#ld.}" -static -nostdlib --sysroot="$PWD/sdk" '-Wl,@rsp dir/outer')
        if [[ $compiler = rustc ]]; then
            rustc start.rs -Cpanic=abort -Crelocation-model=static -Clinker=cc -Clink-self-contained=-linker \
                -Clink-arg=-fno-use-linker-plugin "${args[@]/#/-Clink-arg=}" -o 'rust output'
        else
            "$compiler" 'start c.c' "${args[@]}" -o "$compiler output"
        fi
    ) &
    pids+=($!)
done
rc=0
for pid in "${pids[@]}"; do
    wait "$pid" || rc=$?
done
if [[ $rc != 0 ]]; then exit "$rc"; fi

# Invalid byte spellings must fail before starting the linker.
odd=$'bad-\xff.o'
cp hello.o "$odd"
printf '%s\n' "$odd" > invalid.rsp
printf 'INPUT("%s")\n' "$odd" > invalid.ld
for arg in "$odd" @invalid.rsp invalid.ld; do
    if "$snapshot" run "$root/bad" "$PWD/bald" -static --no-incremental "$arg" -o bad 2>error; then
        exit 1
    fi
    grep -q 'UTF-8' error
    [[ ! -e bad && ! -e "$root/bad" ]]
done

cd "$root"
mv saved/*.pin .
cp -r saved "$transfer/"
rm -rf build saved
if [[ -n $bundle ]]; then
    mkdir "$bundle"
    cp -r "$transfer/saved" "$bundle/"
    cp "$validator" "$bundle/check"
    cp gcc.pin clang.pin rustc.pin "$bundle/"
    exit 0
fi
compilers=(gcc clang rustc)
pids=()
for compiler in "${compilers[@]}"; do
    bwrap --clearenv --ro-bind "$validator" /check --ro-bind "$transfer/saved/$compiler" /capture \
        --ro-bind /lib64/ld-linux-x86-64.so.2 /lib64/ld-linux-x86-64.so.2 \
        --ro-bind /lib/x86_64-linux-gnu/libc.so.6 /lib/x86_64-linux-gnu/libc.so.6 \
        --ro-bind /lib/x86_64-linux-gnu/libgcc_s.so.1 /lib/x86_64-linux-gnu/libgcc_s.so.1 \
        -- /check --replay-capture /capture "$(cat "$compiler.pin")" >"$root/$compiler.replay.log" 2>&1 &
    pids+=($!)
done
rc=0
for i in "${!compilers[@]}"; do
    compiler=${compilers[$i]}
    r=0
    wait "${pids[$i]}" || r=$?
    echo "$compiler"
    cat "$root/$compiler.replay.log"
    if [[ $r != 0 ]]; then rc=$r; fi
done
if [[ $rc != 0 ]]; then exit "$rc"; fi
