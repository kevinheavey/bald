# Sourced by build-one.sh, rebuild-one.sh and test-one.sh once a job's
# dependencies are installed: route the linkers they brought to the shim.

# Another LLVM slot a dependency brought in (Thunderbird's LLVM 22) has its
# own ld.lld, which that slot's clang runs for -fuse-ld=lld; and rustc, when
# an ebuild runs cargo outside cargo.eclass's cargo_env (cargo-c libraries),
# links with its bundled LLD through gcc-ld/ld.lld. Point them at the shim,
# which runs the reference LLD (run-builds.py wrap_linkers covers the base's
# slot).
for lld in /usr/lib/llvm/*/bin/ld.lld /opt/rust-bin-*/lib/rustlib/*/bin/gcc-ld/ld.lld \
	/usr/lib/rust/*/lib/rustlib/*/bin/gcc-ld/ld.lld; do
	[ -f "$lld" ] && [ ! -L "$lld" ] && ln -sf /usr/lib/corpus/ld-capture "$lld"
done
# Dependencies can install another LLVM slot after the base was prepared.
# Save each generic driver's original executable next to that slot's bin/
# before replacing the launcher. Never follow a symlink into another tool.
for driver in /usr/lib/llvm/[0-9]*/bin/lld; do
    [ -f "$driver" ] && [ ! -L "$driver" ] || continue
    saved="${driver%/bin/lld}/corpus-bin/lld"
    mkdir -p -m 755 "${saved%/*}" || exit 1
    if [ -e "$saved" ]; then
        [ "$saved" -ef "$driver" ] || { echo "stale saved driver: $saved" >&2; exit 1; }
    else
        ln "$driver" "$saved" || exit 1
    fi
    ln -sf /usr/lib/corpus/ld-capture "$driver" || exit 1
done
