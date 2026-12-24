//! Names that options ask to export, as the options spell them.
use bald_version_script::DynamicList;

pub enum Export {
    /// `--export-dynamic-symbol`, with a pattern.
    Pattern(String),
    /// `--dynamic-list-data`.
    Data,
    /// `--dynamic-list-cpp-new`.
    CppNew,
    /// `--dynamic-list-cpp-typeinfo`.
    CppTypeinfo,
}

/// Add them to the list as GNU ld reads them. The result says whether one of them names symbols.
pub fn add(exports: Vec<Export>, list: &mut Option<DynamicList>) -> bald_error_core::Result<bool> {
    let mut explicit = false;
    for export in exports {
        let list = list.get_or_insert_with(Default::default);
        explicit |= !matches!(export, Export::Data);
        match export {
            Export::Pattern(pattern) => list.add_str_for(&pattern, false)?,
            Export::Data => list.add_all_data(),
            Export::CppNew => list.add_cpp_new(),
            Export::CppTypeinfo => list.add_cpp_typeinfo(),
        }
    }
    Ok(explicit)
}
