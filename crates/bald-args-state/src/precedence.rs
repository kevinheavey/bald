//! Which of an option and a linker script decides.
use bald_args_common::EntryPoint;
use bald_script_clause_policy::Repeated;

/// What the scripts leave of GNU ld's built-in layout.
pub(crate) enum Layout {
    Builtin,
    /// The first INSERT adds to a layout, and may name an output section.
    Augmented {
        named: bool,
    },
    Replaced,
}

/// `replaced` says that a script replaced the default script, whatever its layout.
pub(crate) fn entry(entry: &mut EntryPoint, script: Option<Vec<u8>>, layout: Layout, replaced: bool, lld: bool) {
    if entry.explicit() {
        return;
    }
    match script {
        // GNU reads its built-in ENTRY after a command script that only augments the layout.
        Some(_) if !lld && !replaced && matches!(layout, Layout::Augmented { named: true }) => {}
        Some(name) => *entry = EntryPoint::Script(name),
        None if !lld && matches!(layout, Layout::Replaced) => *entry = EntryPoint::ScriptFallback,
        None => {}
    }
}

/// Both frontends take only the first raw/native script OUTPUT_FORMAT.
pub(crate) fn script_format<T>(directives: &[T], lld: bool) -> Option<&T> {
    let mut first = None;
    for directive in directives {
        let _discarded = Repeated::OutputFormat.keep(lld).offer(&mut first, directive);
    }
    first
}

/// The raw format to write, if any. GNU --oformat replaces the script; LLD's
/// ELF spelling leaves script binary active.
pub(crate) fn raw_format<T>(option: Option<Option<T>>, script: Option<T>, lld: bool) -> Option<T> {
    match option {
        None => script,
        Some(None) if lld => script,
        Some(format) => format,
    }
}
