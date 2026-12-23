#!/bin/bash
# build.sh FORMULA capture|bald [xcode]: dependencies from bottles, the formula from source, then its test.
set -u
. /opt/corpus/env.sh
formula=$1 mode=$2 xcode=${3:-}
work=/private/tmp/corpus
rm -rf $work; mkdir -p $work/logs; rm -f /opt/corpus/mode
cp "/Volumes/My Shared Files/input/bald" /opt/corpus/ld64.lld; chmod 755 /opt/corpus/ld64.lld
[ "$xcode" = xcode ] && sudo xcode-select -s /Applications/Xcode.app
step() {
    local name=$1 start=$SECONDS; shift
    "$@" >"$work/logs/$name.log" 2>&1 </dev/null
    local code=$?
    printf '{"step":"%s","exit":%d,"seconds":%d}\n' "$name" $code $((SECONDS - start)) >>$work/steps.jsonl
    return $code
}
finish() {
    rm -f /opt/corpus/mode
    [ "$mode" = capture ] && step check "$(xcrun -f python3)" -I /opt/corpus/check.py
    cp -R ~/Library/Logs/Homebrew $work/logs/brew 2>/dev/null
    exit 0
}
step deps brew install --only-dependencies --include-test "$formula" || finish
step builddeps brew install --only-dependencies --build-from-source "$formula" || finish
step fetch brew fetch --build-from-source "$formula" || finish
# After the downloads: Homebrew's own curl may use this formula.
brew list --formula "$formula" >/dev/null 2>&1 && step uninstall brew uninstall --ignore-dependencies "$formula"
echo "$mode" >/opt/corpus/mode
step build brew install --build-from-source --verbose "$formula" || finish
step test brew test --verbose "$formula"
finish
