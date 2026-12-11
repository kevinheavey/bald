#!/usr/bin/env bash
# Install the MinGW-w64 toolchain the pe_mingw_crt suite was ported against:
# LLVM-MinGW 20261202 (Clang 23) with its mingw-w64 headers and CRT rebuilt
# at 6bbf64ca2c67, the mingw-w64 revision the suite's tests come from
# (crates/bald/tests/pe_upstream/README.md). Ubuntu 24.04's mingw-w64 11.0.1
# lacks CRT functions the tests call (stat64, _stat32, feenableexcept,
# freopen64, _recalloc, __dstbias, ...) and differs in formatting, locale
# and TLS destructor order, and LLVM-MinGW's own CRT (44440eafbd82) lacks the
# .CRT$XP callbacks and the %hZ formatting fix that came after it.
#
# CRT selects the default C runtime: msvcrt (the default), whose CRT runs
# every test under Wine 9, or ucrt. Needs curl, git, make and xz on a Linux
# x86-64 host.
#
#   scripts/build-mingw-crt.sh [PREFIX [CRT]]
#
# Installs PREFIX/llvm-mingw-20261202-CRT-crt-6bbf64ca2c67 (default PREFIX
# /opt/bald-test) and prints its bin directory. The suite uses the msvcrt
# install at the default PREFIX, or the bin directory BALD_TEST_MINGW_BIN
# names. Rerunning skips a finished install.
set -euo pipefail

prefix=${1:-/opt/bald-test}
crt=${2:-msvcrt}
release=20261202
archive=llvm-mingw-$release-$crt-ubuntu-22.04-x86_64
case $crt in
  msvcrt) archive_sha256=f3dc5a5eae99d9f4db82caba3905ff2212e1d04d39f84a0c5ce0447608b20917 ;;
  ucrt) archive_sha256=a6e2251b0e80035795726afe6b8f5be7c095826ff28434188ce18c4b82f0802b ;;
  *) echo "usage: $0 [PREFIX [msvcrt|ucrt]]" >&2; exit 2 ;;
esac
mingw_w64=6bbf64ca2c67b4571e8bd46024f6cdfe2f9c4875
install="$prefix/llvm-mingw-$release-$crt-crt-${mingw_w64:0:12}"
stamp="$install/.bald-complete"

if [ ! -e "$stamp" ]; then
  work=$(mktemp -d)
  trap 'rm -rf "$work"' EXIT
  curl -fsSL -o "$work/$archive.tar.xz" \
    "https://github.com/mstorsjo/llvm-mingw/releases/download/$release/$archive.tar.xz"
  echo "$archive_sha256  $work/$archive.tar.xz" | sha256sum -c --quiet
  rm -rf "$install"
  mkdir -p "$install"
  tar xJf "$work/$archive.tar.xz" -C "$install" --strip-components=1

  # A full commit ID names the tree's contents, so the fetch is pinned too.
  git init -q "$work/mingw-w64"
  git -C "$work/mingw-w64" fetch -q --depth 1 https://github.com/mingw-w64/mingw-w64 "$mingw_w64"
  git -C "$work/mingw-w64" checkout -q FETCH_HEAD
  [ "$(git -C "$work/mingw-w64" rev-parse HEAD)" = "$mingw_w64" ]

  # The same configuration as LLVM-MinGW's build-mingw-w64.sh at the release
  # tag, for every architecture the release ships, so its headers and CRTs
  # stay one revision.
  export PATH="$install/bin:$PATH"
  jobs=$(nproc)
  mkdir "$work/headers"
  (cd "$work/headers" &&
    "$work/mingw-w64/mingw-w64-headers/configure" --prefix="$install/generic-w64-mingw32" \
      --enable-idl --with-default-win32-winnt=0x601 --with-default-msvcrt=$crt INSTALL="install -C" >/dev/null &&
    make install >/dev/null)
  for arch in i686 x86_64 armv7 aarch64; do
    case $arch in
      i686) flags="--enable-lib32 --disable-lib64" ;;
      x86_64) flags="--disable-lib32 --enable-lib64" ;;
      armv7) flags="--disable-lib32 --disable-lib64 --enable-libarm32" ;;
      aarch64) flags="--disable-lib32 --disable-lib64 --enable-libarm64 --enable-arm64x" ;;
    esac
    mkdir "$work/crt-$arch"
    (cd "$work/crt-$arch" &&
      "$work/mingw-w64/mingw-w64-crt/configure" --host="$arch-w64-mingw32" --prefix="$install/$arch-w64-mingw32" \
        $flags --with-default-msvcrt=$crt --enable-silent-rules --enable-cfguard >/dev/null &&
      make -j"$jobs" >/dev/null &&
      make install >/dev/null)
  done
  touch "$stamp"
fi
echo "$install/bin"
