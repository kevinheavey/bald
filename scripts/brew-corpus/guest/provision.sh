#!/bin/bash
# Turn the stock image into the golden guest. Runs once, inside the guest.
set -euxo pipefail
input="/Volumes/My Shared Files/input"
sudo mkdir -p /opt/corpus
sudo chown "$(id -u)" /opt/corpus
cp "$input"/guest/* /opt/corpus/
xcode-select -p
clang -O2 -o /opt/corpus/bridge /opt/corpus/bridge.c
tools=$(dirname "$(xcrun -f ld)")
if [ ! -e "$tools/ld-apple" ]; then
    sudo mv "$tools/ld" "$tools/ld-apple"
    python=$(xcrun -f python3)
    printf '#!/bin/sh\nCORPUS_LD="%s/ld" exec "%s" -I -S /opt/corpus/ld-shim.py "$@"\n' "$tools" "$python" | sudo tee "$tools/ld" >/dev/null
    sudo chmod 755 "$tools/ld"
fi
ld -v
sw_vers; clang --version; xcrun --show-sdk-version; brew --version; df -h /
