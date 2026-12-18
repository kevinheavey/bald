#!/bin/bash
set -euo pipefail

# Cloud-agent setup scripts often run as a COPY of this file from outside the
# checkout (so $0-relative paths break); locate the repo instead: alongside
# $0 if that works, else the git toplevel of the cwd, else the standard
# clone path.
ROOT=""
for cand in "$(dirname "$0")/.." \
            "$(git rev-parse --show-toplevel 2>/dev/null)" \
            /home/user/bald \
            "$HOME"/*/bald; do
    [ -n "$cand" ] && [ -f "$cand/scripts/bench-setup.sh" ] \
        && { ROOT="$(cd "$cand" && pwd)"; break; }
done
[ -n "$ROOT" ] || {
    echo "setup: cannot find the bald checkout; run from inside it" >&2
    exit 1
}
command -v uv >/dev/null 2>&1 || {
    echo "setup: uv is required; install it before running this script" >&2
    exit 1
}
# Read the floor without uv/Python: an older uv rejects the repo configuration
# before it can install Python. Ignore that configuration while updating.
UV_VERSION=$(sed -n 's/^required-version = ">=\([^"]*\)"$/\1/p' "$ROOT/uv.toml")
[ -n "$UV_VERSION" ] || {
    echo "setup: cannot read the oldest supported uv version from $ROOT/uv.toml" >&2
    exit 1
}
INSTALLED_UV=$(uv --no-config --version | awk '{print $2}')
if [ "$(printf '%s\n%s\n' "$UV_VERSION" "$INSTALLED_UV" | sort -V | head -n1)" != "$UV_VERSION" ]; then
    echo "==> updating uv to $UV_VERSION"
    # `self update` only works for uv from the standalone installer; a uv
    # from pip or an image is replaced in place by the pinned installer.
    if ! UV_NO_MODIFY_PATH=1 uv --no-config self update "$UV_VERSION"; then
        curl -LsSf "https://astral.sh/uv/$UV_VERSION/install.sh" \
            | env UV_NO_MODIFY_PATH=1 UV_INSTALL_DIR="$(dirname "$(command -v uv)")" sh
    fi
    hash -r
fi
uv --directory "$ROOT" python install

if [ -n "${BALD_REFERENCE:-}" ]; then
    REF=$BALD_REFERENCE
elif [ -d /home/user ] || [ "$(id -u)" -eq 0 ]; then
    REF=/home/user/reference
else
    REF="$HOME/reference"
fi
mkdir -p "$REF"

# Run apt/install steps as root only if needed.
SUDO=""
if [ "$(id -u)" -ne 0 ]; then SUDO="sudo"; fi

JOB_LOGS=$(mktemp -d)
APT_TMP_ARCHIVES=""
APT_STAGE_DIR=""
# Stage downloaded .deb archives in RAM tmpfs when enough space is free so
# overlayfs does not absorb gigabytes of temporary archive writes/deletes and
# docker-clean does not wipe prefetched packages between transactions.
if [ -d /dev/shm ] && [ "$(df -Pm /dev/shm 2>/dev/null | awk 'NR==2 {print $4}')" -ge 2500 ] 2>/dev/null; then
    APT_TMP_ARCHIVES=$(mktemp -d /dev/shm/bald-apt.XXXXXX)
    APT_STAGE_DIR=$(mktemp -d /dev/shm/bald-apt-stage.XXXXXX)
    chmod 755 "$APT_TMP_ARCHIVES" "$APT_STAGE_DIR"
    mkdir -p "$APT_TMP_ARCHIVES/partial"
    chmod 1777 "$APT_TMP_ARCHIVES/partial"
fi
cleanup_setup() {
    rm -rf "$JOB_LOGS" ${APT_TMP_ARCHIVES:+"$APT_TMP_ARCHIVES"} ${APT_STAGE_DIR:+"$APT_STAGE_DIR"}
}
trap cleanup_setup EXIT

# Ephemeral cloud setup does not need fsyncs (eatmydata + force-unsafe-io),
# translations, docs, manpages, locales, or llvm-22's unused static archives
# (bald-lto-build links shared libLLVM-22.so). Keeping pkgcache in tmpfs also
# overrides docker-clean's empty pkgcache so apt parses Packages.gz once.
apt_get() {
    local extra=()
    if [ -n "$APT_TMP_ARCHIVES" ]; then
        extra+=(
            -o "Dir::Cache::Archives=$APT_TMP_ARCHIVES"
            -o "Dir::Cache::pkgcache=$APT_TMP_ARCHIVES/pkgcache.bin"
            -o "Dir::Cache::srcpkgcache=$APT_TMP_ARCHIVES/srcpkgcache.bin"
        )
    fi
    local wrap=()
    command -v eatmydata >/dev/null 2>&1 && wrap=(eatmydata)
    $SUDO env DEBIAN_FRONTEND=noninteractive "${wrap[@]}" apt-get \
        "${extra[@]}" \
        -o Acquire::Languages=none \
        -o Dpkg::Options::="--force-unsafe-io" \
        -o Dpkg::Options::="--path-exclude=/usr/share/doc/*" \
        -o Dpkg::Options::="--path-exclude=/usr/share/man/*" \
        -o Dpkg::Options::="--path-exclude=/usr/share/locale/*" \
        -o Dpkg::Options::="--path-exclude=/usr/share/info/*" \
        -o Dpkg::Options::="--path-exclude=/usr/lib/llvm-22/lib/libLLVM*.a" \
        "$@"
}

apt_archive_dir() {
    echo "${APT_TMP_ARCHIVES:-/var/cache/apt/archives}"
}

# Collect 'URI FILENAME SHA256' lines for an apt-get install invocation.
apt_collect_uris() {
    local out=$1
    shift
    [ "$#" -gt 0 ] || return 0
    apt_get -qq --print-uris -o Acquire::ForceHash=SHA256 install --no-install-recommends "$@" 2>/dev/null \
        | awk "/^'/ && \$4 ~ /^SHA256:/ { gsub(/^'|'\$/, \"\", \$1); sub(/^SHA256:/, \"\", \$4); print \$1, \$2, \$4 }" \
        >>"$out" || true
}

# Download .deb files in parallel into a sibling staging directory (never
# APT's partial/, which a concurrent apt-get install cleans) and verify
# SHA-256 digests before moving them into APT's archive directory.
apt_prefetch_file() {
    local urifile=$1
    [ -s "$urifile" ] || return 0
    local dir stage_dir cfg sums
    dir=$(apt_archive_dir)
    if [ -n "$APT_STAGE_DIR" ]; then
        stage_dir="$APT_STAGE_DIR"
    else
        stage_dir="$dir/bald-prefetch"
        $SUDO mkdir -p "$stage_dir"
    fi
    cfg=$(mktemp "$JOB_LOGS/curl.XXXXXX")
    sums=$(mktemp "$JOB_LOGS/sums.XXXXXX")
    awk -v dir="$dir" -v stage="$stage_dir" '
        !seen[$2]++ {
            dest = dir "/" $2
            if ((getline _ < dest) >= 0) { close(dest); next }
            printf "url = \"%s\"\noutput = \"%s/%s.prefetch\"\n", $1, stage, $2 > cfg
            printf "%s  %s/%s.prefetch\n", $3, stage, $2 > sums
        }
    ' cfg="$cfg" sums="$sums" "$urifile"
    [ -s "$cfg" ] || { rm -f "$cfg" "$sums"; return 0; }
    if command -v curl >/dev/null 2>&1 && curl --help all 2>/dev/null | grep -q -- '--parallel'; then
        local runner=()
        [ -n "$APT_TMP_ARCHIVES" ] || runner=($SUDO)
        "${runner[@]}" curl -sSL --parallel --parallel-max 12 --retry 1 \
            --connect-timeout 10 --speed-time 10 --speed-limit 25000 --max-time 60 \
            -K "$cfg" >/dev/null 2>&1 || true
        "${runner[@]}" xargs -a "$sums" -r -n2 -P4 bash -c '
            dir=$1 hash=$2 path=$3
            [ -f "$path" ] || exit 0
            if [ "$(sha256sum "$path" | cut -d" " -f1)" = "$hash" ]; then
                mv -f -- "$path" "$dir/$(basename "$path" .prefetch)"
            else
                rm -f -- "$path"
            fi
        ' verify "$dir" || true
    elif [ -x /usr/lib/apt/apt-helper ]; then
        $SUDO xargs -a "$urifile" -r -n3 -P8 bash -c '
            dir=$1 stage=$2 uri=$3 name=$4 hash=$5
            dest=$dir/$name
            part=$stage/$name.prefetch
            [ -f "$dest" ] && exit 0
            if /usr/lib/apt/apt-helper -o Acquire::Retries=1 -o Acquire::http::Timeout=15 \
                download-file "$uri" "$part" "SHA256:$hash" >/dev/null 2>&1; then
                mv -f -- "$part" "$dir/$name"
            else
                rm -f -- "$part"
            fi
        ' prefetch "$dir" "$stage_dir" || true
    fi
    rm -f "$cfg" "$sums"
}

apt_prefetch() {
    [ "$#" -gt 0 ] || return 0
    local urifile
    urifile=$(mktemp "$JOB_LOGS/uris.XXXXXX")
    apt_collect_uris "$urifile" "$@"
    apt_prefetch_file "$urifile"
    rm -f "$urifile"
}

log() { echo "==> $*"; }

# A cloud environment is snapshotted only when setup finishes in about five
# minutes, so independent steps run concurrently, and benchmark workloads and
# reference-linker builds need BALD_SETUP_BENCH=1.
BENCH=${BALD_SETUP_BENCH:-0}
# Build Mold and Wild with Bald's pinned toolchain instead of their own.
REF_TOOLCHAIN=$(sed -n 's/^channel = "\(.*\)"$/\1/p' "$ROOT/rust-toolchain.toml")
TEST_PREFIX=${BALD_TEST_PREFIX:-/opt/bald-test}
GNU_LD="$TEST_PREFIX/binutils-2.44/bin/ld"
MINGW_LD="$TEST_PREFIX/binutils-2.44-x86_64-w64-mingw32/bin/x86_64-w64-mingw32-ld"
LIBCTF="$TEST_PREFIX/binutils-2.44/lib/libctf.so.0"

JOBS=()
background() {
    local name=$1
    shift
    log "started $name in the background"
    "$@" >"$JOB_LOGS/$name.log" 2>&1 &
    JOBS+=("$!:$name")
}

# aarch64 validates bald-sha256's ARMv8-crypto path under qemu:
#   CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_LINKER=aarch64-linux-gnu-gcc \
#   CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_RUNNER="qemu-aarch64-static -L /usr/aarch64-linux-gnu" \
#   QEMU_CPU=max \
#   cargo test -p bald-sha256 --target aarch64-unknown-linux-gnu
# (QEMU_CPU=max advertises `sha2`.) The benchmark linkers build in the same
# job so two rustup processes never install the toolchain at once.
rust_job() {
    for target in aarch64-unknown-linux-gnu x86_64-pc-windows-msvc; do
        (cd "$ROOT" && rustup target add "$target" >/dev/null 2>&1) \
            && log "rust target $target ready" \
            || log "could not add rust target $target"
    done
    [ "$BENCH" != 0 ] || return 0
    BALD_REFERENCE="$REF" "$ROOT/scripts/update-benchmark-linkers.sh"
    log "building mold (Rust $REF_TOOLCHAIN, locked)"
    (cd "$REF/mold" && rustup run "$REF_TOOLCHAIN" cargo build --release --locked --bin mold)
    "$REF/mold/target/release/mold" --version
    log "building wild (Rust $REF_TOOLCHAIN, locked)"
    (cd "$REF/wild" && rustup run "$REF_TOOLCHAIN" cargo build --release --locked --bin wild)
    "$REF/wild/target/release/wild" --version | head -1
}
if command -v rustup >/dev/null 2>&1; then
    background rust rust_job
fi

# scripts/test-all.sh runs the suites with cargo nextest: install the release
# CI pins, read with its SHA-256 from .github/actions/nextest/action.yml.
nextest_job() {
    local action="$ROOT/.github/actions/nextest/action.yml" target version sum
    case "$(uname -m)" in
        x86_64) target=x86_64-unknown-linux-gnu ;;
        aarch64) target=aarch64-unknown-linux-gnu ;;
        *) log "no pinned cargo-nextest for $(uname -m)"; return 0 ;;
    esac
    version=$(sed -n 's/^ *version=\([0-9.]*\)$/\1/p' "$action")
    sum=$(sed -n "s/.* target=$target sum=\([0-9a-f]\{64\}\) .*/\1/p" "$action")
    [ -n "$version" ] && [ -n "$sum" ] || {
        echo "setup: cannot read the pinned cargo-nextest from $action" >&2
        return 1
    }
    local bin="${CARGO_HOME:-$HOME/.cargo}/bin"
    if [ "$("$bin/cargo-nextest" nextest --version 2>/dev/null | head -1 | awk '{print $2}')" = "$version" ]; then
        log "cargo-nextest $version already installed"
        return 0
    fi
    local archive
    archive=$(mktemp)
    curl --proto '=https' --tlsv1.2 -sSfL --retry 3 -o "$archive" \
        "https://github.com/nextest-rs/nextest/releases/download/cargo-nextest-$version/cargo-nextest-$version-$target.tar.gz"
    if [ "$(sha256sum "$archive" | cut -d' ' -f1)" != "$sum" ]; then
        echo "setup: cargo-nextest archive SHA-256 does not match $sum" >&2
        rm -f "$archive"
        return 1
    fi
    mkdir -p "$bin"
    tar -xzf "$archive" -C "$bin"
    rm -f "$archive"
    "$bin/cargo-nextest" nextest --version | head -1
}
background nextest nextest_job

# Everything the test suite and benchmarks need beyond the base image:
#   hyperfine        benchmark driver (scripts/bench*.sh)
#   lld              ld.lld/wasm-ld for benchmarks and LLVM builds (the tests'
#                    reference LLD is the pinned Rust toolchain's rust-lld)
#   llvm             llvm-lib / llvm-dlltool for PE archive and import cases
#   llvm-dev         LLVM headers/llvm-config for the native LTO helper below,
#                    and the static libraries the W6/W8 benchmark links
#   g++-mingw-w64-*  Windows CRT + headers/import libs (x86-64 win32/posix and
#                    i686 win32; skips unused i686-posix), so the PE backend
#                    can link a real CRT program (tests/pe.rs end-to-end test)
#   wine / wine64    runs the linked PE executables under the same test
#   wine32:i386      runs the PE32 output of the i386 PE tests (installed
#                    separately below, since it needs the i386 architecture)
#   musl-tools       musl-gcc + libc.a for the static-archive benchmark
#                    workload (scripts/bench-scorecard.py)
#   g++-<target>     cross compilers for the cross-architecture ELF tests:
#                    AArch64, RISC-V, PPC64LE/PPC64/PPC, ARM, s390x, SPARC64,
#                    SH4, m68k and LoongArch (GCC 14, linked to unversioned
#                    names below)
#   qemu-user-static  executes those binaries in the suite
#   valgrind         callgrind instruction/cache profiles — the perf work's
#                    deterministic judge on noisy containers
#   strace           records the actual files opened by untimed provenance links
#   libzstd-dev      the static zstd LLVM's libraries need in the W6/W8 link
#   libclang-rt-18-dev  clang's profiling runtime, for the PGO profile tests
#   mold / binutils-gold  references for the cross-cutting option policy tests
#   libc6-i386       executes the 32-bit glibc regparm regression
#   libc6-dev-i386 / lib32stdc++-13-dev
#                    let gcc/g++ -m32 link 32-bit C and C++ programs for the
#                    i386 reference links of the EH and IFUNC suites; installed
#                    with --no-install-recommends so libc6-dev-i386 does not
#                    pull in gcc-multilib (which conflicts with cross GCCs),
#                    and in a transaction of their own (LIB32, below) so apt's
#                    resolver does not give up on cross compilers beside i386.
#   flex             GNU ld 2.44's configure needs it if building from source
#   fuse3            the coarse-time FUSE mount the fast-relink tests use
APT_PKGS=(hyperfine lld llvm llvm-dev libzstd-dev libclang-rt-18-dev
          g++-mingw-w64-x86-64-win32 g++-mingw-w64-x86-64-posix g++-mingw-w64-i686-win32
          musl-tools valgrind strace
          mold curl gnupg ca-certificates
          flex fuse3
          pkg-config libfreetype-dev libx11-dev libxext-dev libgl-dev libegl-dev
          g++-aarch64-linux-gnu g++-riscv64-linux-gnu g++-powerpc64le-linux-gnu
          g++-powerpc64-linux-gnu g++-powerpc-linux-gnu g++-arm-linux-gnueabihf
          g++-s390x-linux-gnu g++-sparc64-linux-gnu g++-sh4-linux-gnu g++-m68k-linux-gnu
          g++-14-loongarch64-linux-gnu qemu-user-static)
# On Ubuntu 24.04 binutils itself provides ld.gold (binutils-gold is virtual).
command -v ld.gold >/dev/null 2>&1 || APT_PKGS+=(binutils-gold)
LIB32=()
if [ "$(dpkg --print-architecture)" = amd64 ]; then
    APT_PKGS+=(libc6-i386)
    LIB32=(libc6-dev-i386 lib32stdc++-13-dev)
fi
# With --no-install-recommends, wine64 does not pull in the wine wrapper.
command -v wine >/dev/null 2>&1 || APT_PKGS+=(wine wine64)

# CREL and table64 fixture producers need newer clang without changing the
# default compiler used with the native LLVM SDK. Register its apt repo before
# the single apt-get update whenever curl and gpg are already available.
add_llvm22_repo() {
    . /etc/os-release
    local codename=${VERSION_CODENAME:?cannot determine LLVM apt distribution}
    log "adding LLVM 22 packages for $codename"
    curl -fsSL https://apt.llvm.org/llvm-snapshot.gpg.key \
        | gpg --dearmor \
        | $SUDO tee /etc/apt/trusted.gpg.d/bald-llvm22.gpg >/dev/null
    printf 'deb https://apt.llvm.org/%s/ llvm-toolchain-%s-22 main\n' \
        "$codename" "$codename" \
        | $SUDO tee /etc/apt/sources.list.d/bald-llvm22.list >/dev/null
}
NEED_APT_UPDATE=0
if ! command -v clang-22 >/dev/null 2>&1 || [ ! -e /usr/lib/llvm-22/lib/libLTO.so ]; then
    if ! apt-cache show clang-22 >/dev/null 2>&1 \
        && command -v curl >/dev/null 2>&1 && command -v gpg >/dev/null 2>&1; then
        add_llvm22_repo
        NEED_APT_UPDATE=1
    fi
    if [ -e /etc/apt/sources.list.d/bald-llvm22.list ] || apt-cache show clang-22 >/dev/null 2>&1; then
        APT_PKGS+=(clang-22 llvm-22-dev llvm-22-linker-tools)
    fi
fi

# Adding wine32 to an existing 64-bit-only ~/.wine can break that prefix
# (every program exits 53); the tests use their own prefixes, so only a
# hand-made default prefix is at risk.
WINE32=
if ! dpkg -s wine32:i386 >/dev/null 2>&1; then
    { dpkg --print-foreign-architectures | grep -qx i386 \
          || $SUDO dpkg --add-architecture i386; } && WINE32=wine32:i386
fi

# The script-layout suites need GNU ld 2.44; Ubuntu 24.04's 2.42 lays
# sections out differently. Keep PATH under sudo so uv stays visible and
# build-gnu-ld.sh can fetch the prebuilt binutils-2.44 artifact right away
# without waiting for apt-get update or flex.
GNU_LD_STARTED=0
GNU_LD_HAD_FLEX=0
if dpkg -s flex >/dev/null 2>&1; then
    GNU_LD_HAD_FLEX=1
fi
if [ "$GNU_LD_HAD_FLEX" = 1 ] || { [ -z "${BALD_NO_FETCH:-}" ] && [ "$(uname -m)" = x86_64 ]; }; then
    background gnu-ld $SUDO env "PATH=$PATH" "$ROOT/scripts/build-gnu-ld.sh" "$TEST_PREFIX"
    GNU_LD_STARTED=1
fi

MISSING_APT=()
for pkg in "${APT_PKGS[@]}"; do
    dpkg -s "$pkg" >/dev/null 2>&1 || MISSING_APT+=("$pkg")
done
MISSING_LIB32=()
for pkg in "${LIB32[@]}"; do
    dpkg -s "$pkg" >/dev/null 2>&1 || MISSING_LIB32+=("$pkg")
done
if [ "$NEED_APT_UPDATE" = 1 ] || [ "${#MISSING_APT[@]}" -gt 0 ] \
    || [ "${#MISSING_LIB32[@]}" -gt 0 ] || [ -n "$WINE32" ]; then
    apt_get update -qq
    # eatmydata (25 KB) cuts dpkg unpack/configure time roughly in half on
    # overlayfs by suppressing fsyncs that --force-unsafe-io still leaves behind.
    if ! command -v eatmydata >/dev/null 2>&1 \
        && { [ "${#MISSING_APT[@]}" -gt 5 ] || [ -n "$WINE32" ]; }; then
        apt_get install -y --no-install-recommends -qq eatmydata >/dev/null 2>&1 || true
    fi
fi

if [ "$GNU_LD_STARTED" = 0 ]; then
    dpkg -s flex >/dev/null 2>&1 || apt_get install -y --no-install-recommends -qq flex
    GNU_LD_HAD_FLEX=1
    background gnu-ld $SUDO env "PATH=$PATH" "$ROOT/scripts/build-gnu-ld.sh" "$TEST_PREFIX"
fi

COMBINED_WINE32_LIB32=0
if [ "${#MISSING_APT[@]}" -gt 0 ]; then
    # Pipeline download and unpack across 4 waves on fresh hosts so dpkg never
    # sits idle waiting on a 1+ GB download: Wave 1 (~120 MB) starts unpacking
    # within seconds and triggers ppc64be-musl, then Wave N+1 downloads in RAM
    # tmpfs while eatmydata/dpkg unpacks Wave N.
    WAVE1=()
    WAVE2=()
    WAVE3=()
    WAVE4=()
    for pkg in "${MISSING_APT[@]}"; do
        case "$pkg" in
            flex|fuse3|hyperfine|musl-tools|strace|mold|curl|gnupg|ca-certificates|\
            libc6-i386|binutils-gold|g++-powerpc64-linux-gnu|qemu-user-static|valgrind|lld|llvm)
                WAVE1+=("$pkg") ;;
            llvm-dev|libzstd-dev|libclang-rt-18-dev|pkg-config|\
            libfreetype-dev|libx11-dev|libxext-dev|libgl-dev|libegl-dev|\
            g++-aarch64-linux-gnu|g++-riscv64-linux-gnu)
                WAVE2+=("$pkg") ;;
            g++-mingw-w64-*|g++-powerpc64le-*|g++-powerpc-linux-*|g++-arm-*|\
            g++-s390x-*|g++-sparc64-*|g++-sh4-*|g++-m68k-*|g++-14-loongarch64-*)
                WAVE3+=("$pkg") ;;
            *)
                WAVE4+=("$pkg") ;;
        esac
    done
    NON_EMPTY_WAVES=0
    [ "${#WAVE1[@]}" -eq 0 ] || NON_EMPTY_WAVES=$((NON_EMPTY_WAVES + 1))
    [ "${#WAVE2[@]}" -eq 0 ] || NON_EMPTY_WAVES=$((NON_EMPTY_WAVES + 1))
    [ "${#WAVE3[@]}" -eq 0 ] || NON_EMPTY_WAVES=$((NON_EMPTY_WAVES + 1))
    [ "${#WAVE4[@]}" -eq 0 ] || NON_EMPTY_WAVES=$((NON_EMPTY_WAVES + 1))

    if [ "$NON_EMPTY_WAVES" -ge 2 ]; then
        WAVE4_ALL=("${WAVE4[@]}")
        [ -z "$WINE32" ] || WAVE4_ALL+=("$WINE32")
        [ "${#MISSING_LIB32[@]}" -eq 0 ] || WAVE4_ALL+=("${MISSING_LIB32[@]}")

        URIS_W1=$(mktemp "$JOB_LOGS/uris-w1.XXXXXX")
        URIS_W2=$(mktemp "$JOB_LOGS/uris-w2.XXXXXX")
        URIS_W3=$(mktemp "$JOB_LOGS/uris-w3.XXXXXX")
        URIS_W4=$(mktemp "$JOB_LOGS/uris-w4.XXXXXX")
        [ "${#WAVE1[@]}" -eq 0 ] || apt_collect_uris "$URIS_W1" "${WAVE1[@]}"
        [ "${#WAVE2[@]}" -eq 0 ] || apt_collect_uris "$URIS_W2" "${WAVE2[@]}"
        [ "${#WAVE3[@]}" -eq 0 ] || apt_collect_uris "$URIS_W3" "${WAVE3[@]}"
        [ "${#WAVE4_ALL[@]}" -eq 0 ] || {
            apt_collect_uris "$URIS_W4" "${WAVE4_ALL[@]}"
            # Also collect separately if combined resolution fails on an older release.
            if [ ! -s "$URIS_W4" ]; then
                [ "${#WAVE4[@]}" -eq 0 ] || apt_collect_uris "$URIS_W4" "${WAVE4[@]}"
                [ -z "$WINE32" ] || apt_collect_uris "$URIS_W4" "$WINE32"
                [ "${#MISSING_LIB32[@]}" -eq 0 ] || apt_collect_uris "$URIS_W4" "${MISSING_LIB32[@]}"
            fi
        }

        PREFETCH_PID=""
        wait_prefetch() {
            [ -z "$PREFETCH_PID" ] || { wait "$PREFETCH_PID" || true; PREFETCH_PID=""; }
        }
        start_prefetch() {
            local f=$1
            [ -s "$f" ] || return 0
            apt_prefetch_file "$f" &
            PREFETCH_PID=$!
        }

        if [ "${#WAVE1[@]}" -gt 0 ]; then
            apt_prefetch_file "$URIS_W1"
            start_prefetch "$URIS_W2"
            log "installing apt wave 1: ${WAVE1[*]}"
            apt_get install -y --no-install-recommends "${WAVE1[@]}"
        fi
        # powerpc64-linux-gnu-gcc is ready now; build ppc64be-musl concurrently
        # with Waves 2-4.
        background ppc64be-musl $SUDO "$ROOT/scripts/build-ppc64be-musl.sh" "$TEST_PREFIX"

        if [ "${#WAVE2[@]}" -gt 0 ]; then
            wait_prefetch
            [ -s "$URIS_W2" ] && apt_prefetch_file "$URIS_W2"
            start_prefetch "$URIS_W3"
            log "installing apt wave 2: ${WAVE2[*]}"
            apt_get install -y --no-install-recommends "${WAVE2[@]}"
        fi

        if [ "${#WAVE3[@]}" -gt 0 ]; then
            wait_prefetch
            [ -s "$URIS_W3" ] && apt_prefetch_file "$URIS_W3"
            start_prefetch "$URIS_W4"
            log "installing apt wave 3: ${WAVE3[*]}"
            apt_get install -y --no-install-recommends "${WAVE3[@]}"
        fi

        wait_prefetch
        if [ "${#WAVE4_ALL[@]}" -gt 0 ]; then
            [ -s "$URIS_W4" ] && apt_prefetch_file "$URIS_W4"
            log "installing apt wave 4: ${WAVE4_ALL[*]}"
            if apt_get install -y --no-install-recommends "${WAVE4_ALL[@]}"; then
                COMBINED_WINE32_LIB32=1
            elif [ "${#WAVE4[@]}" -gt 0 ]; then
                # Fall back to separate passes if wine64/wine32/LIB32 conflict on a release.
                apt_get install -y --no-install-recommends "${WAVE4[@]}" \
                    || { WAVE4=("${WAVE4[@]/wine64/wine}"); \
                         apt_prefetch "${WAVE4[@]}"; \
                         apt_get install -y --no-install-recommends "${WAVE4[@]}"; }
            fi
        fi
    else
        log "installing apt packages: ${MISSING_APT[*]}"
        apt_prefetch "${MISSING_APT[@]}"
        # wine64 may be unavailable on some releases; fall back to plain wine.
        apt_get install -y --no-install-recommends "${MISSING_APT[@]}" \
            || { MISSING_APT=("${MISSING_APT[@]/wine64/wine}"); \
                 apt_prefetch "${MISSING_APT[@]}"; \
                 apt_get install -y --no-install-recommends "${MISSING_APT[@]}"; }
        background ppc64be-musl $SUDO "$ROOT/scripts/build-ppc64be-musl.sh" "$TEST_PREFIX"
    fi
else
    log "apt packages already present: ${APT_PKGS[*]}"
    background ppc64be-musl $SUDO "$ROOT/scripts/build-ppc64be-musl.sh" "$TEST_PREFIX"
fi

if [ "$COMBINED_WINE32_LIB32" = 0 ]; then
    if [ -n "$WINE32" ]; then
        log "installing apt package: $WINE32"
        apt_prefetch "$WINE32"
        apt_get install -y --no-install-recommends "$WINE32" \
            || log "could not install wine32:i386 (i386 PE tests will fail)"
    fi
    if [ "${#MISSING_LIB32[@]}" -gt 0 ]; then
        log "installing apt packages: ${MISSING_LIB32[*]}"
        apt_prefetch "${MISSING_LIB32[@]}"
        apt_get install -y --no-install-recommends "${MISSING_LIB32[@]}"
    fi
fi
# The tests run the LoongArch GCC and the user-mode emulators under their
# unversioned and unsuffixed names.
for tool in gcc g++ gcc-ar gcc-nm gcc-ranlib; do
    $SUDO ln -sf "/usr/bin/loongarch64-linux-gnu-$tool-14" "/usr/local/bin/loongarch64-linux-gnu-$tool"
done
for arch in aarch64 aarch64_be arm armeb i386 ppc ppc64 ppc64le riscv32 riscv64 s390x sparc64 sh4 sh4eb m68k loongarch64; do
    $SUDO ln -sf "/usr/bin/qemu-$arch-static" "/usr/local/bin/qemu-$arch"
done

# Fallback if curl/gpg were not installed yet before the main apt pass above.
if ! command -v clang-22 >/dev/null 2>&1 || [ ! -e /usr/lib/llvm-22/lib/libLTO.so ]; then
    if ! apt-cache show clang-22 >/dev/null 2>&1; then
        add_llvm22_repo
        apt_get update -qq
    fi
    apt_prefetch clang-22 llvm-22-dev llvm-22-linker-tools
    apt_get install -y --no-install-recommends clang-22 llvm-22-dev llvm-22-linker-tools
fi
clang-22 --version | head -1
command -v x86_64-w64-mingw32-gcc >/dev/null 2>&1 \
    && x86_64-w64-mingw32-gcc --version | head -1 || log "mingw-w64 not found"
# Wine keeps its server socket under /run/user/<uid>; without that
# directory (containers that run as root have none) wine aborts at start
# with "free(): invalid pointer" before running anything.
uid=$(id -u)
[ -d "/run/user/$uid" ] || $SUDO install -d -m 700 -o "$uid" "/run/user/$uid"
command -v wine >/dev/null 2>&1 && wine --version 2>/dev/null | head -1 || true
for tool in aarch64-linux-gnu-g++ riscv64-linux-gnu-g++ \
            qemu-aarch64-static qemu-riscv64-static; do
    command -v "$tool" >/dev/null 2>&1 \
        && "$tool" --version | head -1 || log "$tool not found"
done

failed=
for job in "${JOBS[@]}"; do
    name=${job#*:}
    if wait "${job%%:*}"; then
        log "$name finished"
    elif [ "$name" = gnu-ld ] && [ "$GNU_LD_HAD_FLEX" = 0 ]; then
        log "gnu-ld retry after flex install"
        if $SUDO env "PATH=$PATH" "$ROOT/scripts/build-gnu-ld.sh" "$TEST_PREFIX" >"$JOB_LOGS/$name.log" 2>&1; then
            log "$name finished"
        else
            log "$name FAILED"
            failed=1
        fi
    else
        log "$name FAILED"
        failed=1
    fi
    sed "s/^/[$name] /" "$JOB_LOGS/$name.log"
done
rm -rf "$JOB_LOGS"
[ -z "$failed" ] || exit 1
# The CTF oracle links its s390x and PowerPC cases with the cross ld on PATH;
# Ubuntu's are 2.42, so put the 2.44 builds ahead of them.
for cross_ld in "$TEST_PREFIX/binutils-2.44-cross/bin/"*-ld; do
    $SUDO ln -sf "$cross_ld" "/usr/local/bin/$(basename "$cross_ld")"
done

# Point cargo at GNU ld 2.44, its MinGW build and libctf through
# BALD_REFERENCE_GNU_LD, BALD_REFERENCE_MINGW_LD and BALD_REFERENCE_LIBCTF,
# at LLVM 22, the musl sysroot and mold through BALD_TEST_NEWER_LLVM,
# BALD_PPC64BE_MUSL_ROOT and BALD_MOLD, in the user's cargo config: setup runs
# once, outside the sessions' shells, so an exported variable would not reach
# them.
"$GNU_LD" --version | head -1
"$MINGW_LD" --version | head -1
CARGO_CONFIG="${CARGO_HOME:-$HOME/.cargo}/config.toml"
mkdir -p "$(dirname "$CARGO_CONFIG")"
touch "$CARGO_CONFIG"
cargo_env() { # cargo_env NAME VALUE: set NAME in the cargo config's [env]
    if grep -q "^$1 *=" "$CARGO_CONFIG"; then
        sed -i "s|^$1 *=.*|$1 = \"$2\"|" "$CARGO_CONFIG"
    elif grep -q '^\[env\]' "$CARGO_CONFIG"; then
        sed -i "/^\[env\]/a $1 = \"$2\"" "$CARGO_CONFIG"
    else
        printf '\n[env]\n%s = "%s"\n' "$1" "$2" >> "$CARGO_CONFIG"
    fi
    log "$1=$2 (set in $CARGO_CONFIG)"
}
cargo_env BALD_REFERENCE_GNU_LD "$GNU_LD"
cargo_env BALD_REFERENCE_MINGW_LD "$MINGW_LD"
cargo_env BALD_REFERENCE_LIBCTF "$LIBCTF"
cargo_env BALD_TEST_NEWER_LLVM /usr/lib/llvm-22
cargo_env BALD_PPC64BE_MUSL_ROOT "$TEST_PREFIX/musl-1.2.4-powerpc64"
# The pinned mold is built only with BALD_SETUP_BENCH=1 (about four minutes);
# the big-endian and LoongArch suites compare with it when it is there.
[ ! -x "$REF/mold/target/release/mold" ] || cargo_env BALD_MOLD "$REF/mold/target/release/mold"

# The LTO tests build libbald-lto on first use and skip without a shared
# LLVM SDK.
if command -v llvm-config >/dev/null 2>&1 || command -v llvm-config-18 >/dev/null 2>&1; then
    log "llvm-config found; LTO tests will build the native helper on demand"
else
    log "llvm-config not found; native LTO tests will skip"
fi

"$(uv run --managed-python --script "$ROOT/scripts/reference_lld.py" ld.lld)" --version | head -1

if [ "$BENCH" != 0 ]; then
    bash "$ROOT/scripts/bench-setup.sh" \
        || log "bench-setup failed (benchmarks unavailable; tests unaffected)"
else
    log "skipping benchmark workloads (BALD_SETUP_BENCH=1 builds them)"
fi

log "environment ready"
