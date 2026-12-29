#!/bin/bash
# Call it as lld-link, link, ld.lld or ld: link with the patched Bald, then compare its tables with the image.
# DUMP_BALD is the patched bald-pe, DUMP_DIR has room for files, and LEAN_PATH the compiled PeLinkBaldReplay.
D=$(mktemp -u $DUMP_DIR/d.XXXXXX); n=$(basename "$0")
(BALD_DUMP=$D exec -a "$0" $DUMP_BALD "$@"); rc=$?
if [ $rc = 0 ] && [ -f $D ]; then
  out=; p=; for a in "$@"; do case "$a" in /out:*|-out:*|/OUT:*) out=${a#*:};; esac; [ "$p" = -o ] && out=$a; p=$a; done
  r=$(LEAN_BACKTRACE=0 $LEAN_PATH/PeLinkPlacedReplay $D "$out" $n "$@" 2>&1 | head -c 1500 | tr '\n' '~'); echo "$n $PWD $out: $r" >> $DUMP_DIR/corpus.log
fi; rm -f $D; exit $rc
