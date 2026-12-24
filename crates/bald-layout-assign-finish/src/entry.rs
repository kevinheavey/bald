//! Where a program starts, from the global that has the name of its entry.
use bald_input_types::SymbolValue;
use bald_resolve_types::{Definition, DynamicSource, Global, StrongReference};

/// The value of the entry's definition, or `None` if nothing usable defines it. `value` is the one that the
/// layout gave the global. `dependency` looks up an absolute definition in a shared library.
pub fn defined(
    global: &Global<'_>,
    value: SymbolValue,
    lld: bool,
    dependency: impl FnOnce(DynamicSource) -> Option<u64>,
) -> Option<u64> {
    match global.def {
        // GNU ld treats a dependency's section-defined entry as missing:
        // its runtime address belongs to the dependency. SHN_ABS is usable.
        Definition::Dynamic { source, .. } if !lld => dependency(source),
        Definition::Dynamic { source, .. } if source.dso().is_none() => None,
        // A symbol named only by the entry root is still undefined.
        Definition::WeakUndef if matches!(global.strong_ref(), Some(StrongReference::Forced)) => None,
        Definition::Section(_)
        | Definition::Common { .. }
        | Definition::LinkerDefined
        | Definition::Absolute { .. }
        | Definition::WeakUndef
        | Definition::DeferredUndef
        | Definition::Dynamic { .. }
        | Definition::DiscardedCommon { .. } => global.value(value),
    }
}

/// The lowest bit of an entry in Thumb code is set.
pub fn address(value: u64, thumb: bool) -> u64 {
    if thumb { value | 1 } else { value }
}
