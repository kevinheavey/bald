set -eu
cd /
mkdir -p /var/cache/distfiles /var/cache/binpkgs /var/log /var/tmp
cp -a /seed/binpkgs/. /var/cache/binpkgs/
cp /seed/distfiles/* /var/cache/distfiles/
chmod -R a+rX /seed /var/cache/{binpkgs,distfiles}
chown portage:portage /var/cache/{distfiles,binpkgs}
chmod 2775 /var/cache/{distfiles,binpkgs}
cat >> /etc/portage/make.conf <<'CONF'

MAKEOPTS="-j4"
FEATURES="-getbinpkg -news -pid-sandbox -network-sandbox -ipc-sandbox -mount-sandbox -xattr -parallel-fetch -test"
ACCEPT_LICENSE="-* @FREE"
ACCEPT_KEYWORDS="amd64 ~amd64"
CONF
emerge --nodeps --buildpkg --oneshot =app-text/dos2unix-7.5.6
emaint binhost --fix
emerge --nodeps --usepkgonly --oneshot =dev-lang/ghc-9.8.4-r1
emerge --nodeps --oneshot --buildpkg =app-admin/haskell-updater-1.5.0.0
cat >> /etc/portage/make.conf <<'FLAGS'
COMMON_FLAGS="-O2 -pipe"
CFLAGS="-O2 -pipe"
CXXFLAGS="-O2 -pipe"
FLAGS
emerge --nodeps --oneshot --buildpkg =dev-haskell/data-array-byte-0.1.0.2
emerge --nodeps --oneshot --usepkgonly =dev-haskell/os-string-2.0.8
emerge --nodeps --oneshot --usepkgonly =dev-haskell/hashable-1.4.7.0
emerge --nodeps --oneshot --usepkgonly =dev-haskell/text-short-0.1.6.1
emerge --nodeps --oneshot --usepkgonly =dev-haskell/basement-0.0.16
cat >> /etc/portage/make.conf <<'FLAGS'
COMMON_FLAGS="-O2 -pipe"
CFLAGS="-O2 -pipe"
CXXFLAGS="-O2 -pipe"
FLAGS
emerge --nodeps --oneshot --buildpkg =dev-haskell/mtl-compat-0.2.2-r1
emerge --nodeps --oneshot --usepkgonly =dev-haskell/unordered-containers-0.2.21
emerge --nodeps --oneshot --usepkgonly =dev-haskell/utf8-string-1.0.2
