//! Which names have both TLS and ordinary symbols.
use bald_elf_types::STT_TLS;
use bald_input_types::{FileRef, InputSymbolId};
use bald_resolve_types::{Definition, Global, TLS_PLAIN_REFERENCE, TLS_REFERENCE};

use crate::ShardGlobalId;

/// Only TLS definitions/references need this check. No extra table walk or
/// type lookup is charged to an ordinary definition's resolution.
#[cold]
#[inline(never)]
pub fn record_definition(
    files: &[FileRef<'_>],
    file: FileRef<'_>,
    symbol: usize,
    global: &mut Global<'_>,
    index: ShardGlobalId,
    touched: &mut Vec<u32>,
) {
    // An earlier COMMON is TLS only if it was a TLS COMMON.
    let plain_common =
        matches!(global.def, Definition::Common { .. }) && global.tls & bald_resolve_types::TLS_COMMON == 0;
    if file.symbols[symbol].is_common() {
        if file.symbols[symbol].sym_type() == STT_TLS {
            global.tls |= TLS_REFERENCE | bald_resolve_types::TLS_COMMON;
            if plain_common {
                global.tls |= TLS_PLAIN_REFERENCE;
            }
        } else {
            global.tls |= TLS_PLAIN_REFERENCE;
        }
        touched.push(index.get());
        return;
    }
    if file.symbol_is_tls(symbol) {
        global.tls |= TLS_REFERENCE;
        touched.push(index.get());
        let plain = match global.def {
            Definition::Section(previous) => !is_tls(files, previous),
            Definition::Common { .. } => plain_common,
            Definition::LinkerDefined
            | Definition::Absolute { .. }
            | Definition::WeakUndef
            | Definition::DeferredUndef
            | Definition::Dynamic { .. }
            | Definition::DiscardedCommon { .. } => false,
        };
        if plain {
            global.tls |= TLS_PLAIN_REFERENCE;
        }
    } else {
        global.tls |= TLS_PLAIN_REFERENCE;
    }
}

fn is_tls(files: &[FileRef<'_>], symbol: InputSymbolId) -> bool {
    files[symbol.file.index()].symbol_is_tls(symbol.sym.index())
}
