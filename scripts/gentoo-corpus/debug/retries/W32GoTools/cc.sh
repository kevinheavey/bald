#!/bin/bash
set -eu
# Package #cgo directives can follow CGO_CFLAGS. Record the actual final argv.
case " $* " in
    *' -c '*)
        set -- "$@" -grecord-gcc-switches -O0 -g
        printf -v line '%q ' "$@"
        printf '%s\n' "$line" >> /corpus/cc.log
        ;;
esac
exec x86_64-pc-linux-gnu-gcc "$@"
