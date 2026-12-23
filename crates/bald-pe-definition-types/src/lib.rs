use bald_pe_export_request::ExportRequest;
use bstr::{BStr, BString, ByteSlice};

#[derive(Debug, Default, Eq, PartialEq)]
pub struct ModuleDefinition {
    pub name: Option<BString>,
    pub library: bool,
    /// Nonzero DEF fields override command-line/default settings.
    pub image_base: Option<u64>,
    pub stack: DefinitionSize,
    pub heap: DefinitionSize,
    pub image_version: Option<(u16, u16)>,
    /// GNU's `DESCRIPTION`, which only `--output-def` writes.
    pub description: Option<BString>,
    /// GNU `SECTIONS` entries, for `--output-def`; they also apply as directives.
    pub sections: Vec<DefSection>,
    pub exports: Vec<ExportRequest>,
    pub excluded_symbols: Vec<Vec<u8>>,
    pub directives: Vec<String>,
    pub imports: Vec<DefImport>,
    /// Statements link.exe ignores with a warning (LNK4017), as messages.
    pub warnings: Vec<String>,
}
/// The latest STACKSIZE or HEAPSIZE statement and the commit the image uses.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum DefinitionSize {
    #[default]
    Absent,
    Reserve(u64),
    WithCommit(u64, u64),
    /// The last statement omitted the commit, but an earlier GNU file set it.
    InheritedCommit(u64, u64),
}

impl From<(u64, Option<u64>)> for DefinitionSize {
    fn from((reserve, commit): (u64, Option<u64>)) -> Self {
        match commit {
            Some(commit) => Self::WithCommit(reserve, commit),
            None => Self::Reserve(reserve),
        }
    }
}

impl DefinitionSize {
    pub fn declared(self) -> Option<(u64, Option<u64>)> {
        match self {
            Self::Absent => None,
            Self::Reserve(reserve) | Self::InheritedCommit(reserve, _) => Some((reserve, None)),
            Self::WithCommit(reserve, commit) => Some((reserve, Some(commit))),
        }
    }

    pub fn image(self) -> Option<(u64, Option<u64>)> {
        match self {
            Self::InheritedCommit(reserve, commit) => Some((reserve, Some(commit))),
            other @ (Self::Absent | Self::Reserve(_) | Self::WithCommit(..)) => other.declared(),
        }
    }

    fn merge(&mut self, next: Self) {
        match next {
            Self::Absent => {}
            Self::Reserve(r) => {
                *self = match *self {
                    Self::WithCommit(_, c) | Self::InheritedCommit(_, c) => Self::InheritedCommit(r, c),
                    Self::Absent | Self::Reserve(_) => next,
                };
            }
            Self::WithCommit(..) | Self::InheritedCommit(..) => *self = next,
        }
    }
}

/// A `SECTIONS` entry: name, `CLASS`, and its attributes as `RWES` letters.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DefSection {
    pub name: BString,
    pub class: Option<BString>,
    pub flags: String,
}
/// GNU IMPORTS: [internal=] module[.ext].(name|ordinal) [==its_name].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DefImport {
    pub module: BString,
    pub lookup: ImportLookup,
    pub its_name: Option<BString>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ImportLookup {
    Name { internal: Option<BString>, name: BString },
    Ordinal { internal: BString, ordinal: u16 },
}
impl DefImport {
    pub fn symbol(&self) -> &BStr {
        match &self.lookup {
            ImportLookup::Name { internal, name } => internal.as_ref().unwrap_or(name).as_bstr(),
            ImportLookup::Ordinal { internal, .. } => internal.as_bstr(),
        }
    }
    pub fn name(&self) -> Option<&BString> {
        match &self.lookup {
            ImportLookup::Name { name, .. } => Some(name),
            ImportLookup::Ordinal { .. } => None,
        }
    }
    pub fn ordinal(&self) -> Option<u16> {
        match self.lookup {
            ImportLookup::Ordinal { ordinal, .. } => Some(ordinal),
            ImportLookup::Name { .. } => None,
        }
    }
}
// Most DEF files populate only a few of the lists. Skip the append machinery
// for the remaining lists, including the common scalar-only case.
fn append_entries<T>(current: &mut Vec<T>, next: &mut Vec<T>) {
    if !next.is_empty() {
        current.append(next);
    }
}

impl ModuleDefinition {
    /// GNU adds exports and imports across DEF files; scalar directives use
    /// the last file that specifies them.
    pub fn merge(&mut self, mut next: Self) {
        if next.name.is_some() {
            self.name = next.name;
            self.library = next.library;
        }
        if next.image_base.is_some() {
            self.image_base = next.image_base;
        }
        self.stack.merge(next.stack);
        self.heap.merge(next.heap);
        if next.image_version.is_some() {
            self.image_version = next.image_version;
        }
        if next.description.is_some() {
            self.description = next.description;
        }
        append_entries(&mut self.sections, &mut next.sections);
        append_entries(&mut self.exports, &mut next.exports);
        append_entries(&mut self.excluded_symbols, &mut next.excluded_symbols);
        append_entries(&mut self.directives, &mut next.directives);
        append_entries(&mut self.imports, &mut next.imports);
    }

    /// What GNU ld's `--output-def` writes between the `LIBRARY` line and
    /// `EXPORTS` (pe-dll.c's pe_dll_generate_def_file).
    pub fn gnu_output_def_header(&self) -> Vec<u8> {
        let mut out = Vec::new();
        if let Some(description) = &self.description {
            out.extend_from_slice(b"DESCRIPTION ");
            quote_into::<true>(&mut out, description);
            out.push(b'\n');
        }
        if let Some((major, minor)) = self.image_version {
            out.extend(format!("VERSION {major}.{minor}\n").bytes());
        }
        if self.stack != DefinitionSize::Absent || self.heap != DefinitionSize::Absent {
            out.push(b'\n');
        }
        for (keyword, value) in [("STACKSIZE", self.stack.declared()), ("HEAPSIZE", self.heap.declared())] {
            match value {
                Some((reserve, Some(commit))) => out.extend(format!("{keyword} {reserve:#x},{commit:#x}\n").bytes()),
                Some((reserve, None)) => out.extend(format!("{keyword} {reserve:#x}\n").bytes()),
                None => {}
            }
        }
        if !self.sections.is_empty() {
            out.extend_from_slice(b"\nSECTIONS\n\n");
        }
        for section in &self.sections {
            out.extend_from_slice(b"    ");
            quote_into::<false>(&mut out, &section.name);
            if let Some(class) = &section.class {
                out.extend_from_slice(b" CLASS ");
                quote_into::<false>(&mut out, class);
            }
            for (letter, word) in [('R', " READ"), ('W', " WRITE"), ('E', " EXECUTE"), ('S', " SHARED")] {
                if section.flags.contains(letter) {
                    out.extend_from_slice(word.as_bytes());
                }
            }
            out.push(b'\n');
        }
        out
    }
    /// The output lld-link names after `name` when the command line has no
    /// `/OUT`: `name` itself, directory included, with `.dll` for a
    /// `LIBRARY` or `.exe` for a `NAME` unless its file name has an
    /// extension.
    pub fn output_name(&self) -> Option<BString> {
        let name = self.name.as_ref()?;
        Some(module_name(name, true, cfg!(windows), self.library).into())
    }
    /// The DLL name `name` gives the import library, without its
    /// directory. lld-link's takes `.dll` (for a DLL) or `.exe` without an
    /// extension, and drops the directory as the host's paths do
    /// (`sys::path::filename`, so `\\` only on Windows); GNU ld's, which
    /// names the export directory too, drops a directory after either
    /// separator and takes `.dll` for a `LIBRARY` or `.exe` for a `NAME`
    /// (def_image_name).
    pub fn image_name(&self, gnu: bool, dll: bool) -> Option<BString> {
        let name = self.name.as_ref()?;
        Some(module_name(name, false, gnu || cfg!(windows), if gnu { self.library } else { dll }).into())
    }
}

/// Where the file name of `name` starts: after its last separator.
fn file_name_start(name: &[u8], backslash: bool) -> usize {
    name.iter().rposition(|&b| b == b'/' || backslash && b == b'\\').map_or(0, |at| at + 1)
}

/// `name`, or only its file name, with `.dll` or `.exe` unless the file name has an extension.
fn module_name(name: &[u8], directory: bool, backslash: bool, dll: bool) -> Vec<u8> {
    let start = file_name_start(name, backslash);
    let mut result = name[if directory { 0 } else { start }..].to_vec();
    if !name[start..].contains(&b'.') {
        if dll {
            result.extend_from_slice(b".dll");
        } else {
            result.extend_from_slice(b".exe");
        }
    }
    result
}

/// GNU applies each present DEF size, including zero. LLVM applies only nonzero components.
pub fn override_sizes(sizes: Option<(u64, Option<u64>)>, reserve: &mut u64, commit: &mut u64, gnu: bool) {
    let Some((new_reserve, new_commit)) = sizes else {
        return;
    };
    if gnu || new_reserve != 0 {
        *reserve = new_reserve;
    }
    if let Some(new_commit) = new_commit.filter(|&value| gnu || value != 0) {
        *commit = new_commit;
    }
}

/// pe-dll.c's quoteput: quoted (with `"` and `\\` escaped) when asked or
/// when `text` holds a quote, backslash, space, comma or semicolon.
fn quote_into<const QUOTE: bool>(out: &mut Vec<u8>, text: &[u8]) {
    let quote =
        QUOTE || text.iter().any(|b| matches!(b, b'\'' | b'"' | b'\\' | b',' | b';') || b.is_ascii_whitespace());
    if !quote {
        out.extend_from_slice(text);
        return;
    }
    out.push(b'"');
    for &byte in text {
        if matches!(byte, b'"' | b'\\') {
            out.push(b'\\');
        }
        out.push(byte);
    }
    out.push(b'"');
}
