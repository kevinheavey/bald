#![forbid(unsafe_code)]

//! What the objects of an lld-link extraction ask of libraries and members,
//! beside the walk of them (`bald_pe_extract_queue`).

use bald_coff_directive_option::DirectiveOption;
use bald_pe_archive_names::ArchiveNames;
use bald_pe_extract_types::{ArchiveSymbols, ParsedCoff};
use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::Arc;

type Member = (usize, u64);

/// The `suspects` lld-link would report as duplicates (LLD #31950): the
/// member and a command-line object (`eager`) both define the name, not
/// both in COMDATs. link.exe, reading objects first, leaves the member out.
/// `bitcode` tells of a definition in bitcode, whose summary does not,
/// whether it is weak and whether it is in a COMDAT: lld-link replaces a weak
/// one outside COMDATs.
pub fn duplicates<'o, 'a: 'o>(
    par: &bald_par::Par,
    suspects: impl Iterator<Item = (Member, usize)>,
    (objects, summaries): (&[ParsedCoff<'a>], &[Arc<ArchiveSymbols>]),
    member: impl Fn(Member) -> Option<&'o ParsedCoff<'a>>,
    names: &ArchiveNames<'_>,
    bitcode: impl Fn(&ParsedCoff<'a>, &[u8]) -> Option<(bool, bool)>,
) -> Vec<(Member, usize)> {
    let suspects: Vec<_> = suspects.collect();
    if suspects.is_empty() {
        return Vec::new();
    }
    // The command line's objects that define each suspect name.
    let reasons: FxHashSet<usize> = suspects.iter().map(|&(_, reason)| reason).collect();
    let found: Vec<(usize, usize)> = (par.iter(summaries).enumerate())
        .flat_map_iter(|(at, symbols)| {
            let named = symbols.defined.iter().filter(|id| reasons.contains(id));
            named.map(move |&id| (id, at))
        })
        .collect();
    let mut definers: FxHashMap<usize, Vec<usize>> = FxHashMap::default();
    for (id, at) in found {
        definers.entry(id).or_default().push(at);
    }
    (suspects.into_iter())
        .filter(|&(loc, reason)| {
            let plain = |object: &ParsedCoff<'a>| match names.name(reason).and_then(|name| bitcode(object, name)) {
                Some((true, false)) => None,
                Some((_, comdat)) => Some(!comdat),
                None => plain_definition(object, reason, names),
            };
            let Some(member) = member(loc).and_then(plain) else { return false };
            let definers = definers.get(&reason).into_iter().flatten();
            definers.filter_map(|&at| plain(&objects[at])).any(|object| object || member)
        })
        .collect()
}

/// Whether `object` defines `id` as an ordinary external (`Some(true)`), only
/// in a COMDAT (`Some(false)`), or not at all.
fn plain_definition(object: &ParsedCoff<'_>, id: usize, names: &ArchiveNames<'_>) -> Option<bool> {
    let mut found = None;
    let external = |symbol: &&bald_coff_types::Symbol| {
        symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL && symbol.section_number != 0
    };
    for symbol in object.symbols.iter().filter(external) {
        if names.lookup(object.symbol_name(symbol)) == Some(id) {
            let section = usize::try_from(symbol.section_number - 1).ok().and_then(|at| object.sections.get(at));
            let comdat = section.is_some_and(|s| s.characteristics & bald_coff_types::IMAGE_SCN_LNK_COMDAT != 0);
            found = Some(found.unwrap_or(false) || !comdat);
        }
    }
    found
}

/// The libraries read, by lowercase file name: a member that names another
/// in a `/DEFAULTLIB` has a later round add it, as lld-link mode walks.
pub struct ReadLibraries(FxHashSet<Vec<u8>>);

impl ReadLibraries {
    pub fn new<'p>(paths: impl Iterator<Item = &'p std::path::Path>) -> Self {
        Self(
            paths
                .filter_map(|path| path.file_name())
                .map(|name| name.as_encoded_bytes().to_ascii_lowercase())
                .collect(),
        )
    }

    /// Whether `object` names a library not read.
    pub fn named_by(&self, object: &ParsedCoff<'_>) -> bool {
        (object.directive_values(DirectiveOption::DefaultLib)).any(|name| !self.0.contains(&library_file_name(name)))
    }
}

/// The libraries `object` queues, with the `deferred` ones its directives
/// request in their order among its `own` (each a slot and the lowercase
/// path `spell` resolves a name to, as lld-link compares them), and the
/// deferred ones it suppresses: a request after its own suppression of the
/// library reads nothing.
pub fn deferred_directives(
    object: &ParsedCoff<'_>,
    own: &[(usize, Vec<u8>)],
    deferred: &[(usize, Vec<u8>)],
    spell: impl Fn(&[u8]) -> Vec<u8>,
) -> (Vec<usize>, Vec<usize>) {
    let (mut requested, mut suppressed) = (Vec::new(), Vec::new());
    if deferred.is_empty() {
        return (own.iter().map(|&(slot, _)| slot).collect(), suppressed);
    }
    for (option, value) in object.directives() {
        let request = DirectiveOption::DefaultLib.is(option);
        if !request && !DirectiveOption::NoDefaultLib.is(option) && !DirectiveOption::DisallowLib.is(option) {
            continue;
        }
        let Some(name) = value.filter(|name| !name.is_empty()) else { continue };
        let path = spell(name);
        let find = |list: &[(usize, Vec<u8>)]| list.iter().find(|(_, spelled)| *spelled == path).map(|&(slot, _)| slot);
        if let Some(slot) = find(deferred) {
            if !request {
                suppressed.push(slot);
            } else if !suppressed.contains(&slot) && !requested.contains(&slot) {
                requested.push(slot);
            }
        } else if let Some(slot) = find(own).filter(|slot| request && !requested.contains(slot)) {
            requested.push(slot);
        }
    }
    for &(slot, _) in own {
        if !requested.contains(&slot) {
            requested.push(slot);
        }
    }
    (requested, suppressed)
}

/// A `/DEFAULTLIB` name as the file it names, lowercase: its last path
/// component, with `.lib` added where it has no extension.
fn library_file_name(name: &[u8]) -> Vec<u8> {
    let name = name.trim_ascii();
    let name = name.strip_prefix(b"\"").and_then(|name| name.strip_suffix(b"\"")).unwrap_or(name);
    let file = name.rsplit(|&byte| byte == b'/' || byte == b'\\').next().unwrap_or(name);
    let mut file = file.to_ascii_lowercase();
    if !file.contains(&b'.') {
        file.extend_from_slice(b".lib");
    }
    file
}
