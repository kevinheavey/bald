#!/bin/sh
# Cargo's RUSTC_WRAPPER for one no-default-features ELF build. Leave build
# scripts, external crates and feature-specific builds to the usual compiler.
case " ${BALD_MIR_PACKAGES:-} " in
    *" ${CARGO_PKG_NAME:-} "*) ;;
    *) exec "$@" ;;
esac
case "${CARGO_MANIFEST_DIR:-}:${CARGO_CRATE_NAME:-}" in
    "$PWD"/crates/bald-*:bald_*)
        case " $* " in
            *' --cfg feature='*) ;;
            *' --crate-type lib '*)
                # Host and target copies must never overwrite one another.
                exec "$@" "--emit=mir=$BALD_MIR_DIR/$CARGO_PKG_NAME.$$.mir" ;;
        esac ;;
esac
exec "$@"
