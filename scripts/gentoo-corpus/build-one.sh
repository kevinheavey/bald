#!/bin/bash
# Build one package inside a disposable corpus job root.
#
#   build-one.sh CPV KEYWORD [all|deps|build]
#
# STAGE deps stops after installing dependencies and build skips that step
# (run-builds.py runs them in separate containers when it reuses dependency
# layers); all, the default, does both.
#
# Installs dependencies (binary packages where the binhost has them, built
# from source otherwise, never captured), then builds CPV from source with the
# linker shim in LLD mode. If that fails, rebuilds it in GNU ld mode. Logs and
# link records go to /corpus/records.
set -u
cpv=$1
keyword=$2
stage=${3:-all}
rec=/corpus/records
mkdir -p "$rec" /etc/portage/package.accept_keywords /etc/corpus
chmod 1777 "$rec"
mkdir -p -m 1777 "$rec/tmp"
rm -f /etc/corpus/mode

if [ "$keyword" = "~amd64" ]; then
	echo "=$cpv ~amd64" > /etc/portage/package.accept_keywords/corpus-target
fi

if [ "$stage" != build ]; then
date +%s > "$rec/start"
# Dependencies: binary packages where available; keyword and dependency USE
# changes as Portage suggests them, never license changes. Record exactly
# what was changed.
python3 /usr/lib/corpus/install-deps.py "$cpv" "$rec/deps.log"
echo $? > "$rec/deps.exit"
cat /etc/portage/package.accept_keywords/* > "$rec/accept_keywords" 2>/dev/null
cat /etc/portage/package.use/* > "$rec/package_use" 2>/dev/null
if [ "$(cat "$rec/deps.exit")" != 0 ]; then
	date +%s > "$rec/end"
	exit 0
fi
date +%s > "$rec/deps.end"
fi
[ "$stage" = deps ] && exit 0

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

for mode in lld bfd; do
	echo "$mode" > /etc/corpus/mode
	mkdir -p -m 1777 "$rec/links"
	FEATURES="-buildpkg" emerge --oneshot --nodeps --usepkg=n --getbinpkg=n \
		"=$cpv" > "$rec/build-$mode.log" 2>&1
	status=$?
	rm -f /etc/corpus/mode
	echo "$status" > "$rec/build-$mode.exit"
	mv "$rec/links" "$rec/links-$mode"
	date +%s > "$rec/build-$mode.end"
	if [ "$status" = 0 ]; then
		break
	fi
	# Keep the failing build's log tail for triage.
	tail -c 200000 "/var/tmp/portage/$cpv/temp/build.log" > "$rec/build-$mode.buildlog-tail" 2>/dev/null
	rm -rf "/var/tmp/portage/${cpv%%/*}"
done

python3 /usr/lib/corpus/collect.py "$cpv" > "$rec/installed.json" 2> "$rec/collect.err"

# Keep the installed target as a binary package when it ships linked ELF
# files: smoke-check.py later runs them with the reference and Bald outputs
# in a root rebuilt from it and the dependency binpkgs. Huge packages are
# left out (noted in target-pkg.skipped) to bound disk use.
if python3 -c 'import json,sys; sys.exit(0 if json.load(open(sys.argv[1])).get("target_elf") else 1)' \
	"$rec/installed.json" 2>/dev/null; then
	mkdir -p "$rec/target-pkg"
	PKGDIR="$rec/target-pkg" FEATURES="-binpkg-signing" quickpkg --include-config=y "=$cpv" \
		> "$rec/target-pkg.log" 2>&1
	size=$(du -sb "$rec/target-pkg" | cut -f1)
	if [ "$size" -gt 536870912 ]; then
		echo "$size" > "$rec/target-pkg.skipped"
		rm -rf "$rec/target-pkg"
	fi
fi
date +%s > "$rec/end"
