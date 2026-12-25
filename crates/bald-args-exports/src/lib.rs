//! What options ask for about names, before anything opens the files.
use bald_version_script::DynamicList;

/// A file that an option names. Only the search directories before the option count.
pub struct Source {
    pub path: String,
    pub dirs: usize,
}

/// `--defsym` with a number.
pub struct Definition {
    pub name: String,
    pub value: u64,
    /// The number of inputs before it, and the group that is open there.
    pub position: usize,
    pub group: u32,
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
    Definition(Definition),
    /// `--format` with the name of the ordinary format, after this many inputs.
    InputFormat(usize),
    /// `--oformat` with such a name.
    OutputFormat(String),
}

/// What the words that `bald-args-plain` reads ask of the messages and of the
/// indexes for debuggers. `None` and `false` keep what was there.
#[derive(Default)]
pub struct Reports {
    /// `-y`: say which files mention these names.
    pub traced: Vec<String>,
    pub common: Option<bool>,
    pub stack: Option<bool>,
    pub stack_explicit: Option<bool>,
    pub stack_error: Option<bool>,
    pub writable_code: Option<bool>,
    pub writable_code_explicit: bool,
    pub writable_code_error: Option<bool>,
    pub gdb_index: Option<bool>,
    pub debug_names: Option<bool>,
    pub hide_skipped_libraries: bool,
    pub cross_reference: Option<bool>,
    pub text_relocations: Option<bool>,
    pub backward_references: Option<bool>,
    pub mangled_names: Option<bool>,
    /// Options that Bald only mentions.
    pub traditional_format: bool,
    pub section_align: bool,
    /// `--no-threads`, `--no-color-diagnostics` and `--force-exe-suffix`.
    pub one_thread: bool,
    pub plain_messages: bool,
    pub exe_suffix: bool,
    /// The last `-soname` was empty, and none came before it.
    pub nameless: bool,
    /// An empty `-soname` after another, which GNU ld reports at once: whether warnings were fatal then.
    pub kept_names: Vec<bool>,
}

/// Add names that are not in a file to the list, as GNU ld reads them.
pub fn add(export: &Export, list: &mut DynamicList) -> bald_error_core::Result<()> {
    match export {
        Export::Pattern(pattern) => list.add_str_for(pattern, false)?,
        Export::Data => list.add_all_data(),
        Export::CppNew => list.add_cpp_new(),
        Export::CppTypeinfo => list.add_cpp_typeinfo(),
        Export::List(_)
        | Export::Versions(_)
        | Export::Definition(_)
        | Export::InputFormat(_)
        | Export::OutputFormat(_) => {}
    }
    Ok(())
}
