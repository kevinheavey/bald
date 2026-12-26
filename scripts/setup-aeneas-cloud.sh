# Sourced by setup-aeneas.sh --cloud on the saved bald Debian amd64 image.
# No sudo, system symlinks, elan redirects or hosted build caches.
tools=$fork/.cloud
mkdir -p "$tools"
# The image has pkgconf providing pkg-config. Check GMP here and keep
# opam from trying to install system packages with apt.
pkg-config --exists gmp
export OPAMROOT=$tools/opam OPAMJOBS=3 OPAMNODEPEXTS=1
export PATH="$tools/debs/usr/bin:$PATH"
export LD_LIBRARY_PATH="$tools/debs/usr/lib/x86_64-linux-gnu${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"

cloud_packages() (
    mkdir -p "$tools/debs/lists/partial" "$tools/debs/empty"
    cd "$tools/debs"
    if [[ ! -f ready ]]; then
        echo 'deb https://deb.debian.org/debian trixie main' >sources.list
        # Avoid the image's system-wide apt cleanup hooks.
        printf 'Dir::Etc::Parts "%s/empty";\nAcquire::Languages "none";\n' "$PWD" >apt.conf
        export APT_CONFIG=$PWD/apt.conf
        apt=(apt-get -o Dir::Etc::sourcelist="$PWD/sources.list" -o Dir::Etc::sourceparts=-
             -o Dir::State::lists="$PWD/lists" -o Dir::Cache="$PWD")
        "${apt[@]}" update --error-on=any
        "${apt[@]}" download m4 rsync libpopt0 opam opam-installer libglpk40 libamd3 libcolamd3 libsuitesparseconfig7
        for deb in *.deb; do dpkg-deb -x "$deb" .; done
        opam --version
        rsync --version
        touch ready
    fi
)

cloud_lean() {
    local version dir archive name url rev
    version=$(cat "$root/lean-toolchain")
    [[ $version == leanprover/lean4:v4.36.0 ]] || { echo "Need a release checksum for $version" >&2; exit 1; }
    dir=lean-${version##*:v}-linux
    archive=$tools/$dir.tar.zst
    if [[ ! -f $tools/$dir/ready ]]; then
        retry curl -fsSL "https://github.com/leanprover/lean4/releases/download/${version##*:}/$dir.tar.zst" -o "$archive"
        echo "2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb  $archive" | sha256sum -c -
        tar -C "$tools" -xf "$archive"
        touch "$tools/$dir/ready"
        rm "$archive"
    fi
    ln -sfn "$dir" "$tools/lean"
    export PATH="$tools/lean/bin:$PATH"
    cd backends/lean
    "$root/scripts/check-lean-version.sh" lean-toolchain
    # Lake otherwise clones the full history of mathlib.
    jq -er '.packages[] | [.name,.url,.rev] | @tsv' lake-manifest.json >"$tools/lake.tsv"
    while read -r name url rev; do
        checkout ".lake/packages/$name" "$url" "$rev"
        git -C ".lake/packages/$name" remote get-url origin >/dev/null 2>&1 ||
            git -C ".lake/packages/$name" remote add origin "$url"
    done <"$tools/lake.tsv"
    export CI=1 LEAN_NUM_THREADS=4
}

cloud_opam() {
    if [[ ! -f $OPAMROOT/config ]]; then
        checkout "$tools/opam-repository" https://github.com/ocaml/opam-repository.git \
            c3aacf3337902a4739fecb71607e5e7a524aca1d
        python3 "$root/scripts/setup-aeneas-opam.py" "$tools/opam-repository" "$tools/repo"
        opam init -y --no-setup --disable-sandboxing --bare default "$tools/repo"
    fi
}
