//! Reads YAML text stubs that are laid out as TAPI writes them: a line for each key, lists in brackets, entries that
//! start with their targets, and no comments or escapes. It gives up on everything else, which another reader makes into
//! a tree. Stubs in JSON are such trees too, and `tree` finds the same in one.

mod names;
mod scan;
mod targets;
pub mod tree;

use bald_macho_tbd_syntax::schema::{self, Section, SymbolKey};
use names::{runtime_names, strings, symbols};
use scan::{Piece, item, key, line_end, list, scalar, spaces};
pub use targets::Want;
use targets::{Match, exempt, matches, platform};

/// The exported names that a link asks for.
pub trait Keep {
    fn keep(&self, name: &[u8]) -> bool;
    /// Whether it may ask for names of the Objective-C runtime.
    fn runtime(&self) -> bool;
}

/// What the libraries of a stub have, one after the other.
#[derive(Default)]
pub struct Lists {
    pub exports: Vec<Vec<u8>>,
    pub weak_exports: Vec<Vec<u8>>,
    pub thread_local_exports: Vec<Vec<u8>>,
    pub reexported: Vec<String>,
}

/// One library, and where its part of each list starts.
#[derive(Default)]
pub struct Library {
    pub install_name: String,
    pub current_version: u32,
    pub compatibility_version: u32,
    pub exports: usize,
    pub weak_exports: usize,
    pub thread_local_exports: usize,
    pub reexported: usize,
    /// Whether it names the clients that may link it.
    pub clients: bool,
    pub app_extension_unsafe: bool,
}

/// The libraries for the target. The first is the one that the stub stands for.
#[derive(Default)]
pub struct Stub {
    pub lists: Lists,
    pub libraries: Vec<Library>,
    /// These are of the first library.
    pub clients: Vec<String>,
    pub umbrella: Option<String>,
}

/// The document that is being read.
struct Document {
    version: u32,
    root: bool,
    implicit: bool,
    library: Library,
    named: bool,
    targets: Option<Match>,
    platform: bool,
    /// Whether a list of entries has started. What entries are for depends on the keys before the first of them.
    fixed: bool,
    /// The list of entries that the last key without spaces before it starts.
    section: Option<Section>,
    /// Whether that list has an entry, how far its dash is from the start of the line, and its keys.
    open: bool,
    dash: usize,
    column: usize,
    /// Whether the next key is the first of its entry, whether the entry is for the target, and whether its clients
    /// count.
    first: bool,
    live: bool,
    clients: bool,
}

impl Document {
    fn new(lists: &Lists, version: u32, root: bool, implicit: bool) -> Self {
        Self {
            version,
            root,
            implicit,
            library: Library {
                install_name: String::new(),
                current_version: 0x1_0000,
                compatibility_version: 0x1_0000,
                exports: lists.exports.len(),
                weak_exports: lists.weak_exports.len(),
                thread_local_exports: lists.thread_local_exports.len(),
                reexported: lists.reexported.len(),
                clients: false,
                app_extension_unsafe: false,
            },
            named: false,
            targets: None,
            platform: true,
            fixed: false,
            section: None,
            open: false,
            dash: 0,
            column: 0,
            first: false,
            live: false,
            clients: false,
        }
    }

    /// Whether something with this match is for the target. Some libraries serve more platforms than they list.
    fn applies(&self, found: Match) -> Option<bool> {
        if found.exact {
            Some(true)
        } else if !found.cpu {
            Some(false)
        } else if self.named {
            Some(exempt(&self.library.install_name))
        } else {
            None
        }
    }

    /// Whether the library is for the target.
    fn library_applies(&self) -> Option<bool> {
        let found = self.targets?;
        self.applies(Match { exact: found.exact && self.platform, ..found })
    }

    /// Pass over a value that makes no difference.
    fn skip(&self, text: &str, at: usize) -> Option<usize> {
        let bytes = text.as_bytes();
        let Some(mut at) = list(bytes, at) else { return Some(scalar(bytes, at)?.next) };
        loop {
            let piece = item(bytes, at)?;
            at = piece.next;
            if piece.start == piece.end {
                return line_end(bytes, at);
            }
        }
    }

    /// A key of the library itself. Returns the start of the next line.
    fn row(&mut self, stub: &mut Stub, want: &Want<'_>, text: &str, start: usize) -> Option<usize> {
        let bytes = text.as_bytes();
        let colon = key(bytes, start)?;
        let key = &text[start..colon];
        let at = colon + 1;
        if !schema::known(self.version, Section::Root, key) {
            return None;
        }
        self.section = None;
        self.open = false;
        if let Some(next) = line_end(bytes, at) {
            self.section = Some(Section::of(key)?);
            self.fixed = true;
            return Some(next);
        }
        match key {
            "targets" | "archs" => {
                if self.fixed || self.targets.is_some() {
                    return None;
                }
                let (found, next) = matches(text, at, want, self.implicit)?;
                self.targets = Some(found);
                return Some(next);
            }
            "flags" => {
                let (found, next) = names::has(text, at, "not_app_extension_safe")?;
                self.library.app_extension_unsafe = found;
                return Some(next);
            }
            "uuids" | "undefineds" | "objc-constraint" | "swift-version" | "swift-abi-version" => {
                return self.skip(text, at);
            }
            _ => {}
        }
        let Piece { start, end, next } = scalar(bytes, at)?;
        let value = &text[start..end];
        match key {
            "tbd-version" => {
                if value != "4" {
                    return None;
                }
            }
            "platform" => {
                if self.fixed {
                    return None;
                }
                self.platform = platform(value, want, self.implicit);
            }
            "install-name" => {
                if self.fixed || self.named {
                    return None;
                }
                self.named = true;
                self.library.install_name = value.to_owned();
            }
            "current-version" => {
                self.library.current_version = bald_args_macho_numbers::parse_deployment_version(value).ok()?;
            }
            "compatibility-version" => {
                self.library.compatibility_version = bald_args_macho_numbers::parse_deployment_version(value).ok()?;
            }
            "parent-umbrella" => {
                if self.root && stub.umbrella.is_none() {
                    stub.umbrella = Some(value.to_owned());
                }
            }
            _ => return None,
        }
        Some(next)
    }

    /// A key of an entry.
    fn field<K: Keep>(
        &mut self,
        stub: &mut Stub,
        want: &Want<'_>,
        keep: &K,
        section: Section,
        text: &str,
        start: usize,
    ) -> Option<usize> {
        let bytes = text.as_bytes();
        let colon = key(bytes, start)?;
        let key = &text[start..colon];
        let at = colon + 1;
        if !schema::known(self.version, section, key) {
            return None;
        }
        let first = self.first;
        self.first = false;
        if matches!(section, Section::Uuids | Section::Undefineds) {
            return self.skip(text, at);
        }
        if key == "targets" || key == "archs" {
            if !first {
                return None;
            }
            let (found, next) = matches(text, at, want, self.implicit)?;
            self.clients = found.any;
            self.live = self.live && self.applies(found)?;
            return Some(next);
        }
        if matches!(section, Section::ParentUmbrella) {
            let piece = scalar(bytes, at)?;
            if self.root && self.live && stub.umbrella.is_none() {
                stub.umbrella = Some(text[piece.start..piece.end].to_owned());
            }
            return Some(piece.next);
        }
        match key {
            "libraries" | "re-exports" => strings(text, at, self.live, &mut stub.lists.reexported),
            "clients" | "allowable-clients" | "allowed-clients" => {
                self.library.clients = self.library.clients || self.clients;
                strings(text, at, self.root && self.clients, &mut stub.clients)
            }
            _ => match schema::symbol(self.version, key)? {
                kind @ (SymbolKey::Symbols | SymbolKey::Weak | SymbolKey::Tls) => {
                    symbols(bytes, at, self.live, keep, &mut stub.lists, kind)
                }
                kind => {
                    runtime_names(bytes, at, self.live, keep, &mut stub.lists.exports, kind, self.version)
                },
            },
        }
    }

    /// The line that starts at `at`. Returns the start of the next one.
    fn line<K: Keep>(&mut self, stub: &mut Stub, want: &Want<'_>, keep: &K, text: &str, at: usize) -> Option<usize> {
        let bytes = text.as_bytes();
        let start = spaces(bytes, at);
        let byte = *bytes.get(start)?;
        if byte == b'\n' {
            return Some(start + 1);
        }
        if start == at && byte != b'-' {
            return self.row(stub, want, text, at);
        }
        let section = self.section?;
        if byte != b'-' {
            if !self.open || start - at != self.column {
                return None;
            }
            return self.field(stub, want, keep, section, text, start);
        }
        let dash = start - at;
        let start = start + 1;
        if *bytes.get(start)? != b' ' || (self.open && dash != self.dash) {
            return None;
        }
        self.live = self.library_applies()?;
        self.clients = true;
        self.first = true;
        self.dash = dash;
        let start = spaces(bytes, start);
        self.open = true;
        self.column = start - at;
        self.field(stub, want, keep, section, text, start)
    }
}

/// The version of the format that a document says it has, and the start of the next line.
fn header(text: &str, at: usize) -> Option<(u32, usize)> {
    let bytes = text.as_bytes();
    let tag = at + 3;
    if let Some(next) = line_end(bytes, tag) {
        return Some((1, next));
    }
    let start = spaces(bytes, tag);
    let stop = start + memchr::memchr(b'\n', &bytes[start..])?;
    let version = match &text[start..stop] {
        "!tapi-tbd" => 4,
        "!tapi-tbd-v2" => 2,
        "!tapi-tbd-v3" => 3,
        _ => return None,
    };
    Some((version, stop + 1))
}

fn starts(bytes: &[u8], at: usize, byte: u8) -> bool {
    at < bytes.len() && bytes.len() - at >= 3 && bytes[at] == byte && bytes[at + 1] == byte && bytes[at + 2] == byte
}

/// Read a stub. The error is the start of the line that this reader gives up on.
pub fn read<K: Keep>(text: &str, want: &Want<'_>, keep: &K) -> Result<Stub, usize> {
    let bytes = text.as_bytes();
    // Comments, tabs and carriage returns are rare.
    if let Some(at) = memchr::memchr3(b'#', b'\t', b'\r', bytes) {
        return Err(at);
    }
    let mut stub = Stub::default();
    let mut at = 0;
    while at < bytes.len() {
        match document(&mut stub, want, keep, text, at) {
            Ok(next) => at = next,
            Err(at) => return Err(at),
        }
    }
    Ok(stub)
}

/// The document that starts at `at`. Returns the start of the next one.
fn document<K: Keep>(stub: &mut Stub, want: &Want<'_>, keep: &K, text: &str, at: usize) -> Result<usize, usize> {
    let bytes = text.as_bytes();
    if !starts(bytes, at, b'-') {
        return Err(at);
    }
    let Some((version, mut next)) = header(text, at) else { return Err(at) };
    let root = stub.libraries.is_empty();
    let mut document = Document::new(&stub.lists, version, root, want.implicit || !root);
    while !starts(bytes, next, b'-') {
        if starts(bytes, next, b'.') {
            next = spaces(bytes, next + 3);
            if next == bytes.len() {
                break;
            }
            next = match line_end(bytes, next) {
                Some(next) => next,
                None => return Err(next),
            };
            break;
        }
        next = match document.line(stub, want, keep, text, next) {
            Some(next) => next,
            None => return Err(next),
        };
    }
    let live = if document.named { document.library_applies() } else { None };
    match live {
        Some(true) => stub.libraries.push(document.library),
        Some(false) if !root => {}
        _ => return Err(at),
    }
    Ok(next)
}
