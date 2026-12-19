#!/usr/bin/env bash
set -euo pipefail
cd /opt/bald-ci
export RUNNER_TEMP=/tmp
mkdir -p "$RUNNER_TEMP/apt-archives/partial"
if [[ "$1" == base ]]; then
    cat > /etc/apt/apt.conf.d/50bald-pinned <<CONFIG
APT::Snapshot "$(cat snapshot)";
Acquire::Languages "none";
Acquire::Retries "3";
APT::Install-Recommends "false";
DPkg::Options {
  "--force-unsafe-io";
  "--path-exclude=/usr/share/doc/*";
  "--path-include=/usr/share/doc/*/copyright";
  "--path-exclude=/usr/share/man/*";
  "--path-exclude=/usr/share/locale/*";
  "--path-exclude=/usr/share/info/*";
};
CONFIG
    echo 'Acquire::https::CAInfo "/run/secrets/ca";' > /etc/apt/apt.conf.d/51bald-ca
    extra=(zstd)
else
    dpkg --add-architecture i386
    extra=()
fi
echo 'Dir::Cache::Archives "/tmp/apt-archives";' > /etc/apt/apt.conf.d/52bald-build
apt-get -o APT::Update::Error-Mode=any update || apt-get -o APT::Update::Error-Mode=any update
read -ra packages <<< "$(xargs < "$1-packages")"
packages+=("${extra[@]}")
bash prefetch-packages.sh "${packages[@]}"
apt-get -qq install -y "${packages[@]}"
rm -rf /var/lib/apt/lists/* "$RUNNER_TEMP/apt-archives"
rm -f /etc/apt/apt.conf.d/{51bald-ca,52bald-build}
