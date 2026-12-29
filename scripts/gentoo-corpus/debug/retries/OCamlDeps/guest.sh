#!/bin/bash
set -euo pipefail
cd /
chmod -R a+rX /var/db/repos/gentoo /seed
bash /seed/configure.sh
echo 'fde108f718d71b7e472a8bb78a5d0053cbd8c049c03cc3b82d734c747f48ffbf  /usr/x86_64-pc-linux-gnu/binutils-bin/2.47/ld.bfd' | sha256sum -c -
for file in /seed/binpkgs/*/*.gpkg.tar; do
    cpv=${file#/seed/binpkgs/}
    cpv=${cpv%.gpkg.tar}
    db=/var/db/pkg/$cpv
    test ! -e "$db"
    mkdir -p "$db"
    case "$cpv" in
        sci-libs/gsl-*|dev-libs/libpcre-*) suffix=xz; decoder=xz ;;
        *) suffix=zst; decoder=zstd ;;
    esac
    for part in metadata image; do
        dest=/
        if [[ $part == metadata ]]; then dest=$db; fi
        tar xOf "$file" --wildcards "*/$part.tar.$suffix" | "$decoder" -dc |
            tar -C "$dest" --strip-components=1 -xf -
    done
    md5sum "$file" | cut -d' ' -f1 > "$db/BINPKGMD5"
done
ldconfig
python3 - <<'PY'
from pathlib import Path
import json
for cpv, dep in json.loads(Path('/seed/retry.json').read_text())['objects'].items():
    db = Path('/var/db/pkg', cpv)
    for key, expected in zip(('CATEGORY', 'PF', 'USE'), [*cpv.split('/'), dep['use']]):
        if (db / key).read_text().strip() != expected:
            raise ValueError((cpv, key))
PY
ocamlopt -version
cpv=$(cat /seed/packages)
case "$cpv" in
    dev-ml/camlpdf-*|dev-ml/num-*|dev-ml/gsl-ocaml-*|dev-ml/mmap-*|dev-ml/pcre-ocaml-*)
        # OCaml's recorded compiler command supplies -O2 even under Portage.
        mkdir /seed/cc
        cc=x86_64-pc-linux-gnu-gcc
        if [[ $cpv == dev-ml/camlpdf-* ]]; then cc=cc; fi
        printf '#!/bin/bash\nexec %s "$@" -O0 -g -pipe\n' "$(command -v "$cc")" > "/seed/cc/$cc"
        chmod 755 "/seed/cc/$cc"
        cat >> /etc/portage/bashrc <<'SH'
if [[ ${EBUILD_PHASE:-} == compile ]]; then export PATH="/seed/cc:$PATH"; fi
SH
        ;;
esac
bash /seed/capture.sh "$cpv"
