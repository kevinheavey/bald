use bald_macho_incr_state::{Global, GlobalState};

/// An unchanged common has image storage but no defining object, and so has
/// a name the linker gives the image's header.
pub enum Recorded<'a> {
    Common(u64),
    Definition(Global<'a>),
}

/// How a patch takes the record of a name a changed object uses.
pub fn recorded(global: Global<'_>) -> Recorded<'_> {
    if global.flags & GlobalState::COMMON != 0 || names_header(&global) {
        Recorded::Common(global.addr)
    } else {
        Recorded::Definition(global)
    }
}

/// `___dso_handle`, which each object that registers a destructor uses, or
/// the image's `__mh_*_header`, unless an object defines it. A dylib's is at
/// address 0, as is the record of a definition that LTO alone saw.
fn names_header(global: &Global<'_>) -> bool {
    global.definer.is_none()
        && global.flags & GlobalState::LTO == 0
        && (global.name == "___dso_handle" || global.name.starts_with("__mh_") && global.name.ends_with("_header"))
}
