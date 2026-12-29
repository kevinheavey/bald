#!/bin/bash
set -euo pipefail
test -f /.dockerenv
chmod -R a+rX /var/db/repos/gentoo /seed
if [[ $1 == dynamic ]]; then
    mkdir -p /etc/portage/package.use
    echo "=app-editors/emacs-31.1-r5 dynamic-loading" >/etc/portage/package.use/emacs31
fi
bash /seed/configure.sh
echo "fde108f718d71b7e472a8bb78a5d0053cbd8c049c03cc3b82d734c747f48ffbf  /usr/x86_64-pc-linux-gnu/binutils-bin/2.47/ld.bfd" | sha256sum -c -
mkdir -p /corpus/{hcache,store,records/{tmp,links}}
chmod -R 1777 /corpus
emerge -1 --nodeps =app-eselect/eselect-ctags-1.20 =app-eselect/eselect-emacs-1.20 =app-emacs/emacs-common-1.14 =net-libs/liblockfile-1.17
emerge -1 --nodeps =app-editors/emacs-31.1-r5
emacs --version
