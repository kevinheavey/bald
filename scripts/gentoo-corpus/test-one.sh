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
#   results/                test result files found under the work tree
#   links/                  link records, as in the full run
#   installed.json          reference arm: installed packages, input owners
set -u
cpv=$1
mode=$2
seconds=$3
again=${4:-}
rec=/corpus/records
# The test phase runs without MAKEOPTS's -l: the eclasses turn it into
# ctest --test-load and meson's load cap, which stall a suite under a busy
# host's load until the cap kills it.
test_makeopts=$(echo "${MAKEOPTS:-}" | sed -E 's/(^| )(-l ?[0-9.]+|--load-average(=| )[0-9.]+)//g')
if [ "$again" = retest ]; then
	ebuild=$(python3 -c 'import sys, portage; print(portage.portdb.findname(sys.argv[1]))' "$cpv")
	echo "$mode" > /etc/corpus/mode
	rm -rf "/var/tmp/portage/$cpv/.tested" "/var/tmp/portage/$cpv/temp/pytest-xml"
	MAKEOPTS="$test_makeopts" timeout --kill-after=60 "$seconds" ebuild "$ebuild" test > "$rec/test.full.log.2" 2>&1
	echo $? > "$rec/test.exit.2"
	tail -c 2000000 "$rec/test.full.log.2" > "$rec/test.log.2"
	rm -f "$rec/test.full.log.2" /etc/corpus/mode
	work=/var/tmp/portage/$cpv
	mkdir -p "$rec/results.2"
	(cd "$work" && find . \( -path '*/meson-logs/testlog.json' -o -path '*/Testing/Temporary/LastTest*.log' \
		-o -name 'test-suite.log' -o -name '*.trs' -o -name 'junit*.xml' -o -name '*-junit.xml' \) \
		-size -20M -print0 2>/dev/null | head -z -n 5000 | xargs -0 -r cp --parents -t "$rec/results.2" 2>/dev/null) \
		|| true
	(cd "$work" && cp -r --parents -t "$rec/results.2" temp/pytest-xml 2>/dev/null) || true
	exit 0
fi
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
	tail -c 2000000 "$rec/test.full.log" > "$rec/test.log"
	rm -f "$rec/test.full.log"
fi
rm -f /etc/corpus/mode
mv "$rec/links" "$rec/links-$mode"
# The reference arm's links are corpus cases: record the installed packages
# and each input's owner, as the full run does (build-dataset.py withholds
# inputs of packages that restrict redistribution).
case $mode in
lld | bfd) python3 /usr/lib/corpus/collect.py "$cpv" > "$rec/installed.json" 2> "$rec/collect.err" ;;
esac
# Result files of the common harnesses: Meson, CTest, Automake, pytest's
# JUnit XML (epytest's temp/pytest-xml), and any other JUnit.
work=/var/tmp/portage/$cpv
mkdir -p "$rec/results"
if [ -d "$work" ]; then
	(cd "$work" && find . \( -path '*/meson-logs/testlog.json' -o -path '*/Testing/Temporary/LastTest*.log' \
		-o -name 'test-suite.log' -o -name '*.trs' -o -name 'junit*.xml' -o -name '*-junit.xml' \) \
		-size -20M -print0 2>/dev/null | head -z -n 5000 | xargs -0 -r cp --parents -t "$rec/results" 2>/dev/null) \
		|| true
	# Gentoo's epytest writes JUnit XML there.
	(cd "$work" && cp -r --parents -t "$rec/results" temp/pytest-xml 2>/dev/null) || true
fi
date +%s > "$rec/end"
