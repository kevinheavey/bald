#!/bin/bash
# Runs inside a build root whose dependencies are installed: build and install
# one package from source, with every link done by the linker MODE selects
# (ld-capture.py), and let the dynamic loader check what it installed.
#   rebuild-one.sh CPV MODE [outputs-only]
# With `outputs-only` the shim records each link's output but no inputs.
set -u
cpv=$1 mode=$2
rec=/corpus/records
mkdir -p /etc/corpus
mkdir -p -m 1777 "$rec/tmp" "$rec/links"
. /usr/lib/corpus/wrap-linkers.sh
[ "${3:-}" = outputs-only ] && touch /etc/corpus/outputs-only
echo "$mode" > /etc/corpus/mode
FEATURES="-buildpkg" emerge --oneshot --nodeps --usepkg=n --getbinpkg=n "=$cpv" > "$rec/build.log" 2>&1
status=$?
rm -f /etc/corpus/mode /etc/corpus/outputs-only
mv "$rec/links" "$rec/links-$mode"
echo "$status" > "$rec/build.exit"
if [ "$status" != 0 ]; then
	tail -c 400000 "/var/tmp/portage/$cpv/temp/build.log" > "$rec/build.buildlog-tail" 2>/dev/null
	exit 0
fi
python3 /usr/lib/corpus/collect.py "$cpv" > "$rec/installed.json" 2> "$rec/collect.err"

# Map every installed program and library and apply all of its relocations.
# If the loader complains, ask it about the reference's files too.
python3 - "$rec/installed.json" > "$rec/dynamic" <<'P'
import json, sys
for e in json.load(open(sys.argv[1]))["target_elf"]:
    if e.get("output_kind") in ("exec", "dyn"):
        print(e["path"])
P
loader() {
	xargs -r -d '\n' -P 6 -I{} sh -c '
		o=$(timeout 30 ldd -r "$1" 2>&1); s=$?
		o=$(printf "%s\n" "$o" | grep -E "undefined symbol|not found|error|unexpected|unhandled|unsupported|cannot|invalid|exited" | sed "s|^|$1: |")
		[ $s -le 1 ] || o="$o
$1: ldd exit $s"
		# Several run at once: write each message whole.
		[ -z "$o" ] || { flock 9; printf "%s\n" "$o"; } 9>/var/tmp/loader.lock' _ {} \
		< "$rec/dynamic" | sed -E 's/\(0x[0-9a-f]+\)//g' | LC_ALL=C sort -u
}
loader > "$rec/loader"
if [ -s "$rec/loader" ] && [ -d /corpus/refpkg ]; then
	cp -a /corpus/refpkg /var/tmp/refpkg
	PKGDIR=/var/tmp/refpkg FEATURES="-binpkg-request-signature" emerge --oneshot --nodeps \
		--usepkgonly --getbinpkg=n "=$cpv" > "$rec/refpkg.log" 2>&1
	echo $? > "$rec/refpkg.exit"
	loader > "$rec/loader.ref"
fi
exit 0
