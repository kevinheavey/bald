#!/bin/bash
set -euo pipefail
cd /
chmod -R a+rX /seed /var/db/repos/gentoo
bash /seed/configure.sh
tar -C /opt -xzf /go.tgz
export GOTOOLCHAIN=local GOPROXY=off GOSUMDB=off GOENV=off
test "$(/opt/go/bin/go version)" = 'go version go1.27.4 linux/amd64'
echo "fde108f718d71b7e472a8bb78a5d0053cbd8c049c03cc3b82d734c747f48ffbf  /usr/x86_64-pc-linux-gnu/binutils-bin/2.47/ld.bfd" | sha256sum -c -
install -m755 /seed/go.sh /usr/bin/go
install -m755 /seed/cc.sh /usr/bin/w32-cc
cpv=$(cat /seed/packages)
bash /seed/capture.sh "$cpv"
