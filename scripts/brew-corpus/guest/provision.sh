#!/bin/bash
# Turn the stock image into the golden guest. Runs once, inside the guest.
set -euxo pipefail
input="/Volumes/My Shared Files/input"
sudo mkdir -p /opt/corpus
sudo chown "$(id -u)" /opt/corpus
cp "$input"/guest/* /opt/corpus/
xcode-select -p
clang -O2 -o /opt/corpus/bridge /opt/corpus/bridge.c
python=$(xcrun -f python3)
# Xcode is optional. Unpack it to /Applications first (see README.md).
if [ -d /Applications/Xcode.app ]; then
    sudo env DEVELOPER_DIR=/Applications/Xcode.app xcodebuild -license accept
    sudo env DEVELOPER_DIR=/Applications/Xcode.app xcodebuild -runFirstLaunch
fi
# mlx compiles Metal shaders. This needs the proxy and Apple's download hosts.
if [ -d /Applications/Xcode.app ] && [ "${METAL:-}" = 1 ]; then
    sudo env DEVELOPER_DIR=/Applications/Xcode.app xcodebuild -downloadComponent MetalToolchain
fi
# The stock image has a pnpm that Homebrew did not install, and pnpm's own formula cannot replace it.
rm -f /opt/homebrew/bin/{pn,pnpm,pnpx,pnx}
for tools in /Library/Developer/CommandLineTools/usr/bin \
    /Applications/Xcode.app/Contents/Developer/Toolchains/XcodeDefault.xctoolchain/usr/bin; do
    if [ -e "$tools/ld" ] && [ ! -e "$tools/ld-apple" ]; then
        sudo mv "$tools/ld" "$tools/ld-apple"
        printf '#!/bin/sh\nCORPUS_LD="%s/ld" exec "%s" -I -S /opt/corpus/ld-shim.py "$@"\n' "$tools" "$python" | sudo tee "$tools/ld" >/dev/null
        sudo chmod 755 "$tools/ld"
    fi
done
ld -v
sw_vers; clang --version; xcrun --show-sdk-version; brew --version; df -h /
