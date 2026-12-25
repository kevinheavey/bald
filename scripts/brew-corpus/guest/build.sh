#!/bin/bash
# build.sh FORMULA capture|bald [xcode|clt]: dependencies from bottles, the formula from source, then its test.
set -u
. /opt/corpus/env.sh
formula=$1 mode=$2 xcode=${3:-}
work=/private/tmp/corpus
rm -rf $work; mkdir -p $work/logs; rm -f /opt/corpus/mode
cp "/Volumes/My Shared Files/input/bald" /opt/corpus/ld64.lld; chmod 755 /opt/corpus/ld64.lld
if [ "$xcode" = xcode ]; then
    sudo xcode-select -s /Applications/Xcode.app
    # The first use mounts the Metal tools, which Homebrew's sandbox does not allow.
    xcrun metal --version >/dev/null 2>&1
fi
if [ -n "$xcode" ]; then
    # Swift's package manager reads the system's proxy, and needs an address to
    # believe that it is online. The card still leads nowhere (vm.py).
    networksetup -listallnetworkservices | sed 1d | while read -r service; do
        sudo networksetup -setmanual "$service" 192.168.64.2 255.255.255.0 192.168.64.1
        sudo networksetup -setwebproxy "$service" 127.0.0.1 3128
        sudo networksetup -setsecurewebproxy "$service" 127.0.0.1 3128
    done >/dev/null 2>&1
    # The settings can take a minute to apply.
    for _ in $(seq 120); do scutil --proxy | grep -q HTTPSProxy && break; sleep 1; done
fi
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
direct=$(sed -n "s/^$formula //p" /opt/corpus/direct.txt)
if [ -n "$direct" ]; then
    # shellcheck disable=SC2086
    sudo "$(xcrun -f python3)" -I /opt/corpus/direct.py $direct >"$work/logs/direct.log" 2>&1 </dev/null &
    sleep 2
    unset http_proxy https_proxy all_proxy HTTP_PROXY HTTPS_PROXY
fi
echo "$mode" >/opt/corpus/mode
step build brew install --build-from-source --verbose "$formula" || finish
[ -n "$direct" ] && . /opt/corpus/env.sh
step test brew test --verbose "$formula"
finish
