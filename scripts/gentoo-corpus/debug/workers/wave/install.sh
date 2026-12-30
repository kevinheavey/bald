set -eo pipefail
cd /
for f in /deps/*.gpkg.tar; do
 name=${f##*/}; name=${name%.gpkg.tar}
 dest=/var/db/pkg/$(grep -F "/$name" /deps/list |grep "/$name$")
 mkdir -p "$dest"
 for kind in metadata image;do
  m=$(tar tf "$f" | grep "/$kind.tar." |grep -v '\.sig$')
  case "$m" in *.xz) dec=xzcat;; *.zst) dec=zstdcat;; *.bz2) dec=bzcat;; *) exit 5;; esac
  dir=/
  if [ "$kind" = metadata ];then dir=$dest;fi
  tar -xOf "$f" "$m" | "$dec" | tar xf - -C "$dir" --strip-components=1
 done
done
ldconfig
