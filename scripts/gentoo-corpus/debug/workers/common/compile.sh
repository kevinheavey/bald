#!/bin/bash
set -eu
cd /
cpv=$1
pkg=${cpv%-r[0-9]*}
pkg=${pkg%-[0-9]*}
recipe=/var/db/repos/gentoo/$pkg/${cpv#*/}.ebuild
case "$2" in
 debug) flags="-O0 -g -pipe" ;;
 release) flags="-O2 -pipe" ;;
esac
printf '\nCOMMON_FLAGS="%s"\nCFLAGS="%s"\nCXXFLAGS="%s"\n' "$flags" "$flags" "$flags" >> /etc/portage/make.conf
echo "$recipe $flags"
test -f "$recipe"
start=$(date +%s%N)
status=0
ebuild "$recipe" clean compile || status=$?
echo "$(( $(date +%s%N)-start ))" > /corpus/build.ns
echo "$status" > /corpus/status
exit "$status"
