#!/bin/bash
# Build one package and run its test suite inside a run-tests.py job root
# whose dependencies (test dependencies included) are already installed.
#
#   test-one.sh CPV MODE TEST_SECONDS [retest]
#
# With "retest", only the test phase runs again (on the tree a previous call
# built), into test.exit.2/test.log.2/results.2.
# MODE is the capture shim's mode for every link of the build: lld or bfd
# (the reference linker the full run used) or test-lld/test-bfd (the linker
# under test, under the same flavour). The package's own phases run through
# `ebuild` rather than emerge, so the work tree, with every test harness's
# result files, is still there after the test phase. Writes to /corpus/records:
#   build.exit, test.exit   phase exit statuses (124: test phase timed out)
#   build.log, test.log     the phases' output (test.log truncated to 2 MB)
#   test.cases              selected result and summary lines from long logs
#   results/                test result files found under the work tree
#   gcc-root/               private in-tree GCC tools for reference replays
#   links/                  link records, as in the full run
#   installed.json          reference arm: installed packages, input owners
set -u
cpv=$1
mode=$2
seconds=$3
again=${4:-}
rec=/corpus/records
# Some GCC tests use xgcc from the build directory. The installed driver
# in the base root cannot reproduce those links. Preserve only the LTO
# programs and the empty directories walked via testsuite/<name>/../..
# for a private overlay on the reference replay base.
save_gcc_tools() {
	local work=$1 gcc dest name file part
	gcc="$work/work/build/gcc"
	[[ -x $gcc/lto-wrapper && -x $gcc/lto1 ]] || return 0
	dest="$rec/gcc-root$gcc"
	mkdir -p "$dest" || return 1
	for name in xgcc xg++ gfortran lto1 lto-wrapper liblto_plugin.so; do
		[[ -f $gcc/$name ]] || continue
		file=$(readlink -e -- "$gcc/$name") || return 1
		[[ $file == "$work"/work/build/* && -f $file ]] || return 1
		cp -p -- "$file" "$dest/$name" || return 1
	done
	for part in "$gcc"/testsuite/*; do
		[[ -d $part && ! -L $part ]] || continue
		mkdir -p "$dest/testsuite/${part##*/}" || return 1
	done
}
save_results() {
	local work=$1 result=$2
	shift 2
	mkdir -p "$result" || return 1
	[[ -d $work ]] || return 0
	# On a retry, "$@" is a find predicate. A failed or cached test
	# can leave reports from the first attempt in place.
	(cd "$work" && find . \( -path '*/meson-logs/testlog.json' -o -path '*/Testing/Temporary/LastTest*.log' \
		-o -name 'test-suite.log' -o -name '*.trs' -o -name 'junit*.xml' -o -name '*-junit.xml' \
		\) ! -path './temp/pytest-xml/*' -type f "$@" -size -20M -print0 2>/dev/null |
		head -z -n 5000 | xargs -0 -r cp --parents -t "$result" 2>/dev/null) || return 1
	# Large epytest reports can be much bigger than the generic file cap.
	if [[ -d $work/temp/pytest-xml ]]; then
		(cd "$work" && find temp/pytest-xml -type f "$@" -name '*.xml' -print0 |
			xargs -0 -r cp --parents -t "$result") || return 1
	fi
	case "$cpv" in
		sci-electronics/pcb-*)
			# Automake omits the detailed output from test-suite.log on success.
			(cd "$work" && find work \( -path 'work/*/tests/run_tests.sh.log' -o -path 'work/*/tests/run_tests.log' \) \
				-type f "$@" -size -20M -print0 | xargs -0 -r cp --parents -t "$result") || return 1 ;;
		sys-libs/glibc-*)
			(cd "$work" && find work -path 'work/build-*/tests.sum' -type f "$@" -size -20M -print0 |
				xargs -0 -r cp --parents -t "$result") || return 1 ;;
		sys-devel/gcc-*)
			if [[ $result == "$rec/results" && ($mode == bfd || $mode == lld) ]]; then
				save_gcc_tools "$work" || return 1
			fi
			# Retain the merged summaries. The numbered worker directories
			# repeat those cases and can be larger than the merged files.
			(cd "$work" && find work/build -regextype posix-extended -path '*/testsuite/*' \
				! -regex '.*/(gcc|g\+\+|gfortran|normal|objc|obj-c\+\+|go|lib.*)[0-9]+/[^/]+\.sum' \
				-type f "$@" -name '*.sum' -size -128M -print0 | xargs -0 -r cp --parents -t "$result") || return 1 ;;
	esac
}
# Verbose test logs can fill the tail with a small fraction of
# the cases. Keep a second bounded log of complete result lines in that
# situation. Never label a partial extraction as a complete one.
save_test_log() {
	local file=$1 suffix=$2
	local cases="$rec/test.cases$suffix"
	tail -c 2000000 "$file" > "$rec/test.log$suffix" || exit 1
	if [[ $(stat -c %s "$file") -gt 2000000 ]]; then
		LC_ALL=C awk '
			{
				lit = /^Total Discovered Tests: / || (lit && /^[ \t]+[A-Za-z ]+:[ \t]+[0-9]+ \([0-9.]+%\)$/)
			}
			lit || /^(FAIL|XPASS|TIMEOUT|UNRESOLVED): [-A-Za-z0-9_.]+ :: .* \([0-9]+ of [0-9]+\)$/ ||
			/^\[==========\] (Running )?[0-9]+ tests? from / ||
			/^\[ +(PASSED|FAILED|SKIPPED) +\] [0-9]+ tests?[.,]/ ||
			/^Tests (run|passed|skipped|disabled): +[0-9]+ *$/ ||
			/^(##### |(ok  |FAIL)\t|go test .*[-]json|==> Test \[[0-9]+\] )/ ||
			/^(running [0-9]+ tests?$|test result: (ok|FAILED)\.|test .+ \.\.\. (ok|FAILED|ignored|[0-9]{4}-))/ ||
			/^(ok|FAILED|ignored)([0-9]{4}-|$)/ ||
			(/^\{/ && /"Action":"(pass|fail|skip)"/ && /"Package":/ && (!/"Test":/ || /"Test":"[^/"]+"/)) {
				bytes += length($0) + 1
				if (bytes > 2000000) exit 1
				print
			}
		' "$file" > "$cases" || rm -f "$cases"
		[[ -s $cases ]] || rm -f "$cases"
	fi
}
# The test phase runs without MAKEOPTS's -l: the eclasses turn it into
# ctest --test-load and meson's load cap, which stall a suite under a busy
# host's load until the cap kills it.
test_makeopts=$(echo "${MAKEOPTS:-}" | sed -E 's/(^| )(-l ?[0-9.]+|--load-average(=| )[0-9.]+)//g')
# Portage can restore MAKEOPTS from the saved compile environment after
# reading the environment of "ebuild test". Apply the same adjustment in
# the phase hook of this arm's private overlay. Retests reuse the overlay.
if [ "$again" != retest ]; then
	# Keep Portage's network sandbox for all other jobs. The test guest
	# has a network namespace of its own for both the build and the tests.
	if [[ ${CORPUS_PRIVATE_LOOPBACK:-} == 1 ]]; then
		[[ $(ls /sys/class/net) == lo ]] || exit 1
		echo 'FEATURES="test -network-sandbox"' >> /etc/portage/env/corpus-test.conf || exit 1
	fi
	cat >> /etc/portage/bashrc <<'BASHRC' || exit 1

if [[ ${EBUILD_PHASE:-} == test ]]; then
	MAKEOPTS=$(printf '%s\n' "${MAKEOPTS:-}" | sed -E 's/(^|[[:space:]])(-l[[:space:]]*|--load-average[=[:space:]])[0-9.]+([[:space:]]|$)/\1\3/g')
fi
BASHRC
fi
if [ "$again" = retest ]; then
	ebuild=$(python3 -c 'import sys, portage; print(portage.portdb.findname(sys.argv[1]))' "$cpv")
	echo "$mode" > /etc/corpus/mode
	touch "$rec/retest.start" || exit 1
	rm -rf "/var/tmp/portage/$cpv/.tested" "/var/tmp/portage/$cpv/temp/pytest-xml"
	MAKEOPTS="$test_makeopts" timeout --kill-after=60 "$seconds" ebuild "$ebuild" test > "$rec/test.full.log.2" 2>&1
	echo $? > "$rec/test.exit.2"
	save_test_log "$rec/test.full.log.2" ".2"
	rm -f "$rec/test.full.log.2" /etc/corpus/mode
	save_results "/var/tmp/portage/$cpv" "$rec/results.2" -newer "$rec/retest.start" || exit 1
	exit 0
fi
# As in build-one.sh, capture toolchains pulled in by the package.
# The Cargo C helper can invoke rustc's bundled gcc-ld/ld.lld directly.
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

mkdir -p "$rec/links" /etc/corpus
chmod 1777 "$rec" "$rec/links"
mkdir -p -m 1777 "$rec/tmp"
ebuild=$(python3 -c 'import sys, portage; print(portage.portdb.findname(sys.argv[1]))' "$cpv")
echo "$mode" > /etc/corpus/mode
ebuild "$ebuild" clean prepare configure compile > "$rec/build.log" 2>&1
echo $? > "$rec/build.exit"
if [ "$(cat "$rec/build.exit")" = 0 ]; then
	MAKEOPTS="$test_makeopts" timeout --kill-after=60 "$seconds" ebuild "$ebuild" test > "$rec/test.full.log" 2>&1
	echo $? > "$rec/test.exit"
	save_test_log "$rec/test.full.log" ""
	rm -f "$rec/test.full.log"
fi
rm -f /etc/corpus/mode
mv "$rec/links" "$rec/links-$mode" || exit 1
# The reference arm's links are corpus cases: record the installed packages
# and each input's owner, as the full run does (build-dataset.py withholds
# inputs of packages that restrict redistribution).
case $mode in
lld | bfd) python3 /usr/lib/corpus/collect.py "$cpv" > "$rec/installed.json" 2> "$rec/collect.err" ;;
esac
save_results "/var/tmp/portage/$cpv" "$rec/results" || exit 1
date +%s > "$rec/end"
