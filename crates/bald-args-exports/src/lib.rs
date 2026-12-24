//! What options ask for about the exported names, before anything opens the files.
use bald_version_script::DynamicList;

/// A file that an option names. Only the search directories before the option count.
pub struct Source {
    pub path: String,
    pub dirs: usize,
}

pub enum Export {
    /// `--export-dynamic-symbol`, with a pattern.
    Pattern(String),
    /// `--dynamic-list-data`.
    Data,
    /// `--dynamic-list-cpp-new`.
    CppNew,
    /// `--dynamic-list-cpp-typeinfo`.
    CppTypeinfo,
    /// `--dynamic-list`, or `--export-dynamic-symbol-list`.
    List(Source),
    /// `--version-script`.
    Versions(Source),
}

/// Add names that are not in a file to the list, as GNU ld reads them.
pub fn add(export: Export, list: &mut DynamicList) -> bald_error_core::Result<()> {
    match export {
        Export::Pattern(pattern) => list.add_str_for(&pattern, false)?,
        Export::Data => list.add_all_data(),
        Export::CppNew => list.add_cpp_new(),
        Export::CppTypeinfo => list.add_cpp_typeinfo(),
        Export::List(_) | Export::Versions(_) => {}
    }
    Ok(())
}
