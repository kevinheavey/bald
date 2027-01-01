//! The export trie after a patch. The changed objects' exports replace the
//! ones their old selves made, as the full link would collect them: a new
//! name is exported, a name gone is not, and a moved one is exported where
//! its code now is.

use bald_binary_read::leb128::read_uleb128;
use bald_failure::Failure;
use bald_macho_core::OutputMode;
use bald_macho_dyld::{Export, ExportKind};
use bald_macho_exports::ExportInputs;
use bald_macho_incr_place::place::Mini;
use bald_macho_incr_state::StateView;
use bald_symbol_pattern::bytes::BytePattern;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

const WEAK_DEFINITION: u64 = 0x04;

pub struct Request<'a> {
    pub trie: &'a [u8],
    pub mini: &'a Mini,
    pub state: &'a StateView<'a>,
    pub exported: Option<&'a [BytePattern]>,
    pub unexported: Option<&'a [BytePattern]>,
    /// Other images see every global, as in a dylib and under `-export_dynamic`.
    pub every_name: bool,
    /// `-alias` pairs, (real name, alias).
    pub aliases: &'a [(String, String)],
    pub base: u64,
    pub weak_defines: bool,
    /// Dyld binds every reference to an export by flat lookup.
    pub flat: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Terminal {
    kind: ExportKind,
    weak: bool,
    addr: u64,
}
impl Terminal {
    fn new(kind: ExportKind, weak: bool, addr: u64) -> Self {
        Self { kind, weak, addr }
    }
    fn flags(self) -> u64 {
        bald_macho_trie_node::export_flags(self.kind as u64, self.weak, false)
    }
}

#[derive(Clone, Copy)]
enum ExportBinding {
    Absent,
    Strong,
    Weak,
}

impl ExportBinding {
    fn of(entry: Option<Terminal>) -> Self {
        match entry {
            None => Self::Absent,
            Some(t) if t.weak => Self::Weak,
            Some(_) => Self::Strong,
        }
    }

    fn check(
        self,
        next: Self,
        name: &[u8],
        weak_defines: bool,
        weakly_bound: impl FnOnce() -> bool,
    ) -> Result<(), String> {
        match (self, next) {
            (Self::Weak, Self::Absent) => Err(format!("{} loses its weak export", String::from_utf8_lossy(name))),
            (Self::Absent | Self::Strong | Self::Weak, Self::Weak) if !weak_defines => {
                Err(format!("{} becomes the image's first weak export", String::from_utf8_lossy(name)))
            }
            // Direct callers of a formerly strong definition lack dyld bindings.
            (Self::Absent | Self::Strong, Self::Weak) => {
                Err("a new weak export needs fresh dyld coalescing bindings".into())
            }
            (Self::Weak, Self::Strong) if weakly_bound() => {
                Err("a former weak export needs fresh dyld coalescing bindings".into())
            }
            (Self::Weak, Self::Weak | Self::Strong) | (Self::Absent | Self::Strong, Self::Absent | Self::Strong) => {
                Ok(())
            }
        }
    }
}

/// A rewritten trie, and what the header and weak binds need of it, found
/// from its entries before they are encoded: decoding rust-analyzer's
/// 257,000 exports again for each took 35 ms.
pub struct Rewritten {
    pub trie: Vec<u8>,
    /// Whether any export is weak.
    pub weak: bool,
    /// The strong exports that override a weak definition `dylib_weak`
    /// names ([`strong_overrides`]).
    pub overrides: Vec<Vec<u8>>,
}

/// The new trie, or `None` when every entry the patch could touch is
/// already as the full link would write it. `dylib_weak`, where asked, gives
/// the loaded images' weak names.
pub fn rewrite(
    par: &bald_par::Par,
    request: &Request<'_>,
    dylib_weak: Option<&dyn Fn() -> Result<FxHashSet<Vec<u8>>, String>>,
) -> Result<Option<Rewritten>, String> {
    let mini = request.mini;
    let no_weak = FxHashSet::default();
    let mut collected = bald_macho_exports::collect(
        par,
        &ExportInputs {
            objects: &mini.objects,
            placements: &mini.placements,
            sections: &mini.out_secs,
            globals: &mini.globals,
            hidden_weak: &mini.hidden_weak,
            object_names: &mini.object_names,
            common_symbols: &[],
            names: &mini.names,
            aliases: request.aliases,
            exported: request.exported,
            unexported: request.unexported,
            dylib_weak_exports: &no_weak,
            // Only the changed objects' names are taken: the header symbol an
            // executable exports is not one of them.
            mode: OutputMode::Dylib,
            export_dynamic: request.every_name,
            base: request.base,
        },
    );
    // An executable without an export list leaves out strong definitions with
    // Rust's mangled names (`collect`) unless `-export_dynamic` asks for them,
    // but for those that override a dylib's weak definition: one the trie has
    // did, and a new one is looked up where a dylib has any.
    if !request.every_name
        && request.exported.is_none()
        && lookup(request.trie, b"__mh_execute_header").flatten().is_some()
    {
        let kept = |export: &Export<'_>| {
            export.weak
                || !bald_macho_exports::is_rust_name(export.name)
                || lookup(request.trie, export.name).flatten().is_some()
        };
        let kept: Vec<bool> = par.iter(&collected.exports).map(kept).collect();
        let overridden = match dylib_weak {
            Some(names) if request.state.has_weak_rust_dylib_exports && !kept.iter().all(|&kept| kept) => names()?,
            _ => FxHashSet::default(),
        };
        let mut kept = kept.into_iter();
        collected.exports.retain(|export| kept.next() == Some(true) || overridden.contains(export.name));
    }
    let public = bald_macho_incr_refs::public_entries(
        &mini.names,
        mini.thunks.iter().map(|thunk| (thunk.name, thunk.at)),
        request.aliases,
    );
    for export in &mut collected.exports {
        if let Some(&at) = public.get(export.name) {
            export.addr = at - request.base;
        }
        // An alias of what an unchanged object defines has its address, but
        // not that it is thread-local.
        if export.kind == ExportKind::Regular
            && !request.aliases.is_empty()
            && let Some(Some(old)) = lookup(request.trie, export.name)
            && (old.kind, old.addr) == (ExportKind::ThreadLocal, export.addr)
        {
            export.kind = old.kind;
        }
    }
    let wanted: FxHashMap<&[u8], Terminal> =
        (collected.exports.iter()).map(|export| (export.name, terminal(export))).collect();
    // The names whose entries may change: those the changed objects' old
    // selves defined, those they define now, and their aliases.
    let state = request.state;
    let mut touched: FxHashSet<&[u8]> = (mini.old.recorded().chain(&mini.removed))
        .flat_map(|&object| state.defines(object))
        .map(|index| state.global_at(index).name.as_bytes())
        .collect();
    touched.extend(wanted.keys().copied());
    bald_macho_aliases::expand_names(&mut touched, request.aliases);
    let listed = request.exported.map(|_| {
        bald_macho_link_synthetics::common::IndexedVisibility::new(request.exported, request.unexported, None)
    });
    let names: Vec<&[u8]> = touched.iter().copied().collect();
    let changes: Result<Vec<Option<Change<'_>>>, String> = (par.iter(&names))
        .map(|&name| {
            let old = lookup(request.trie, name).ok_or("the export trie cannot be read")?;
            let new = wanted.get(name).copied();
            // The mini link sees neither an export list's hold on an auto-hidden
            // copy nor an alias target's weakness outside the changed objects.
            if old.is_some() && new.is_none() && listed.as_ref().is_some_and(|listed| listed.is_exported(name)) {
                return Err(format!("listed export {} would be dropped", String::from_utf8_lossy(name)));
            }
            if old.is_some_and(|old| old.weak)
                && new.is_some_and(|new| !new.weak)
                && request.aliases.iter().any(|(_, alias)| alias.as_bytes() == name)
            {
                return Err(format!("alias {} would lose its weak export", String::from_utf8_lossy(name)));
            }
            // An unchanged object's references go straight to a name the image
            // does not export, and through a slot bound by name to one it does.
            if request.flat && old.is_some() != new.is_some() && keeps_binds(request, name) {
                return Err(format!("{} changes how flat lookup binds it", String::from_utf8_lossy(name)));
            }
            ExportBinding::of(old)
                .check(ExportBinding::of(new), name, request.weak_defines, || keeps_binds(request, name))?;
            Ok((old != new).then_some((name, old, new)))
        })
        .collect();
    let mut changes: Vec<_> = changes?.into_iter().flatten().collect();
    if changes.is_empty() {
        return Ok(None);
    }
    if let Some((trie, weak)) = splice(request, &mut changes) {
        // The strong exports a loaded image's weak definitions meet, looked
        // up rather than read from every export.
        let overrides = match dylib_weak {
            Some(names) => {
                let names: Vec<Vec<u8>> = names()?.into_iter().collect();
                let strong: Option<Vec<bool>> =
                    par.iter(&names).map(|name| Some(lookup(&trie, name)?.is_some_and(|t| !t.weak))).collect();
                let strong = strong.ok_or("the export trie cannot be read")?;
                names.into_iter().zip(strong).filter_map(|(name, strong)| strong.then_some(name)).collect()
            }
            None => Vec::new(),
        };
        return Ok(Some(Rewritten { trie, weak, overrides }));
    }
    let kept = decode_par(par, request.trie).ok_or("the export trie cannot be read")?;
    let mut exports: Vec<Export<'_>> = (par.iter(&kept))
        .filter(|(name, _)| !touched.contains(name.as_slice()))
        .map(|(name, t)| Export { name, addr: t.addr, weak: t.weak, kind: t.kind, reexport: None })
        .collect();
    exports.extend(
        (collected.exports.iter())
            .filter(|export| touched.contains(export.name))
            .map(|export| Export { name: export.name, ..*export }),
    );
    let weak = exports.iter().any(|export| export.weak);
    let overrides = match dylib_weak {
        Some(names) => {
            let names = names()?;
            let strong = exports.iter().filter(|export| !export.weak && names.contains(export.name));
            strong.map(|export| export.name.to_vec()).collect()
        }
        None => Vec::new(),
    };
    Ok(Some(Rewritten { trie: bald_macho_dyld::encode_exports_slotted(par, exports), weak, overrides }))
}

/// Whether the image binds something to the definition `name` that the
/// patch does not write: a slot, or a pointer in an unchanged object. One
/// with a weak copy of its own, which lost, is not among the users.
fn keeps_binds(request: &Request<'_>, name: &[u8]) -> bool {
    let (state, mini) = (request.state, request.mini);
    if state.local_got().any(|(used, _)| used.as_bytes() == name) {
        return true;
    }
    let slot = std::str::from_utf8(name).ok().and_then(|name| state.import(name)).and_then(|import| import.tlv);
    slot.is_some()
        || state.global_index_bytes(name).is_some_and(|global| {
            let changed = bald_macho_incr_gone::ref_counts(state, mini.old.recorded().chain(&mini.removed), false);
            state.users(global) > changed.get(&global).copied().unwrap_or(0)
                || bald_macho_incr_live::weak::Copies::new(state, mini.old.recorded().chain(&mini.removed).copied())
                    .outside(state, global)
                    .copies
                    != 0
        })
}

/// A name whose entry changes: its old one, then its new.
type Change<'a> = (&'a [u8], Option<Terminal>, Option<Terminal>);

/// The changes made in place in a slotted trie, and whether it exports a
/// weak definition: where no weak export is changed to strong or removed,
/// what the old trie did (the state records) or a change adds.
fn splice(request: &Request<'_>, changes: &mut [Change<'_>]) -> Option<(Vec<u8>, bool)> {
    let lost = |(_, old, new): &&Change<'_>| old.is_some_and(|old| old.weak) && !new.is_some_and(|new| new.weak);
    if changes.iter().any(|change| lost(&change)) {
        return None;
    }
    let weak = request.state.has_weak_exports || changes.iter().any(|(_, _, new)| new.is_some_and(|new| new.weak));
    changes.sort_unstable_by_key(|&(name, ..)| name);
    let terminals: Vec<Option<Vec<u8>>> = changes
        .iter()
        .map(|(_, _, new)| new.map(|new| bald_macho_trie_node::terminal_bytes(new.flags(), new.addr)))
        .collect();
    let list: Vec<bald_macho_trie_splice::Change<'_>> =
        changes.iter().zip(&terminals).map(|(&(name, ..), terminal)| (name, terminal.as_deref())).collect();
    Some((bald_macho_trie_splice::splice(request.trie, &list)?, weak))
}

/// Whether the encoded exports require MH_WEAK_DEFINES.
pub fn has_weak(trie: &[u8]) -> Result<bool, String> {
    let entries = decode(trie).ok_or("the export trie cannot be read")?;
    Ok(entries.iter().any(|(_, t)| t.weak))
}

/// The strong exports that override a weak definition from a loaded image,
/// which a classic image's weak-bind stream names.
pub fn strong_overrides(trie: &[u8], weak: &FxHashSet<Vec<u8>>) -> Result<Vec<Vec<u8>>, String> {
    let entries = decode(trie).ok_or("the export trie cannot be read")?;
    Ok((entries.into_iter()).filter(|(name, t)| !t.weak && weak.contains(name)).map(|(name, _)| name).collect())
}

/// Flags of a named export, for deciding whether references need dyld lookup.
pub fn flags(trie: &[u8], name: &[u8]) -> Result<Option<u64>, String> {
    lookup(trie, name).map(|entry| entry.map(Terminal::flags)).ok_or_else(|| "the export trie cannot be read".into())
}

fn terminal(export: &Export<'_>) -> Terminal {
    Terminal::new(export.kind, export.weak, export.addr)
}

fn uleb(bytes: &[u8], at: &mut usize) -> Option<u64> {
    read_uleb128(bytes, at).ok()
}

/// A node's entry, if it has one, and where its edges start. Re-exports and
/// resolvers, which bald never writes, read as malformed.
fn node(trie: &[u8], at: usize) -> Option<(Option<Terminal>, usize)> {
    let mut cursor = at;
    let size = usize::try_from(uleb(trie, &mut cursor)?).ok()?;
    let edges = cursor.checked_add(size)?;
    if size == 0 {
        return Some((None, edges));
    }
    let terminal = TerminalBytes(trie.get(cursor..edges)?);
    Some((Some(terminal.decode()?), edges))
}

struct TerminalBytes<'a>(&'a [u8]);

impl TerminalBytes<'_> {
    fn decode(self) -> Option<Terminal> {
        let mut cursor = 0;
        let flags = uleb(self.0, &mut cursor)?;
        if flags & !(3 | WEAK_DEFINITION) != 0 {
            return None;
        }
        let value = uleb(self.0, &mut cursor)?;
        (cursor == self.0.len()).then_some(Terminal::new(
            match flags & 3 {
                0 => ExportKind::Regular,
                1 => ExportKind::ThreadLocal,
                2 => ExportKind::Absolute,
                _ => return None,
            },
            flags & WEAK_DEFINITION != 0,
            value,
        ))
    }
}

#[test]
fn terminal_is_bounded_and_has_a_known_kind() {
    assert_eq!(node(&[2, 3, 0, 0], 0), None);
    assert_eq!(node(&[1, 0, 0], 0), None);
    assert_eq!(node(&[2, 0, 128, 0], 0), None);
    assert_eq!(node(&[2, 6, 7, 0], 0), Some((Some(Terminal::new(ExportKind::Absolute, true, 7)), 3)));
}

/// The edge that starts at `at`: its label, its child, and where it ends.
fn edge(trie: &[u8], at: usize) -> Option<(&[u8], usize, usize)> {
    let rest = trie.get(at..)?;
    let end = rest.iter().position(|&byte| byte == 0)?;
    let mut cursor = at + end + 1;
    let child = usize::try_from(uleb(trie, &mut cursor)?).ok()?;
    Some((&rest[..end], child, cursor))
}

/// Each edge of the node whose edges start at `at`: its label and child.
fn edges<'a>(
    trie: &'a [u8],
    at: usize,
    mut visit: impl FnMut(&'a [u8], usize) -> Result<(), Failure>,
) -> Result<(), Failure> {
    let count = *trie.get(at).ok_or(Failure::Malformed)?;
    let mut cursor = at + 1;
    for _ in 0..count {
        let (label, child, next) = edge(trie, cursor).ok_or(Failure::Malformed)?;
        cursor = next;
        visit(label, child)?;
    }
    Ok(())
}

/// The first of the edges at `at` whose label starts `rest`: the label's
/// length and the child. All edges must be well formed, including those
/// after the match.
fn matching_edge(trie: &[u8], at: usize, rest: &[u8]) -> Option<Option<(usize, usize)>> {
    let mut left = *trie.get(at)?;
    let mut cursor = at + 1;
    let mut found = None;
    while left > 0 {
        let (label, child, next) = edge(trie, cursor)?;
        if found.is_none() && !label.is_empty() && rest.starts_with(label) {
            found = Some((label.len(), child));
        }
        cursor = next;
        left -= 1;
    }
    Some(found)
}

/// `name`'s entry in `trie`: `None` if the trie is malformed.
fn lookup(trie: &[u8], name: &[u8]) -> Option<Option<Terminal>> {
    if trie.is_empty() {
        return Some(None);
    }
    let (mut at, mut read) = (0, 0);
    loop {
        let (entry, edges_at) = node(trie, at)?;
        if read == name.len() {
            return Some(entry);
        }
        // Labels are never empty, so each step consumes some of the name.
        let Some((length, child)) = matching_edge(trie, edges_at, &name[read..])? else {
            return Some(None);
        };
        read += length;
        at = child;
    }
}

/// A trie's entries: each name and its terminal.
type Entries = Vec<(Vec<u8>, Terminal)>;

/// Every entry of `trie`; `None` if it is malformed.
fn decode(trie: &[u8]) -> Option<Entries> {
    let mut out = Vec::new();
    if !trie.is_empty() {
        walk(trie, vec![(0, Vec::new())], &mut out, trie.len()).ok()?;
    }
    Some(out)
}

/// [`decode`], walking subtrees in parallel once the top levels give
/// enough of them.
fn decode_par(par: &bald_par::Par, trie: &[u8]) -> Option<Entries> {
    let mut out = Vec::new();
    if trie.is_empty() {
        return Some(out);
    }
    let mut frontier = vec![(0usize, Vec::new())];
    // Each round expands every frontier node; a cycle still ends here, as
    // the rounds are bounded and each walk below counts its own visits.
    for _ in 0..4 {
        if frontier.len() >= 256 {
            break;
        }
        let mut next = Vec::new();
        for (at, prefix) in frontier {
            let (entry, edges_at) = node(trie, at)?;
            if let Some(entry) = entry {
                out.push((prefix.clone(), entry));
            }
            edges(trie, edges_at, |label, child| {
                if label.is_empty() {
                    return Err(Failure::Malformed);
                }
                next.push((child, [prefix.as_slice(), label].concat()));
                Ok(())
            })
            .ok()?;
        }
        frontier = next;
    }
    let parts: Vec<Option<Entries>> = (par.into_iter(frontier))
        .map(|root| {
            let mut part = Vec::new();
            walk(trie, vec![root], &mut part, trie.len()).ok().map(|()| part)
        })
        .collect();
    for part in parts {
        out.extend(part?);
    }
    Some(out)
}

/// Pushes every entry under `stack`'s nodes; `None` if malformed or if
/// more than `limit` nodes are visited, which only a cycle does.
fn walk(trie: &[u8], mut stack: Vec<(usize, Vec<u8>)>, out: &mut Entries, limit: usize) -> Result<(), Failure> {
    let mut visits = 0usize;
    while let Some((at, prefix)) = stack.pop() {
        visits += 1;
        if visits > limit {
            return Err(Failure::Malformed);
        }
        let (entry, edges_at) = node(trie, at).ok_or(Failure::Malformed)?;
        if trie.get(edges_at) == Some(&0) {
            if let Some(entry) = entry {
                out.push((prefix, entry));
            }
            continue;
        }
        if let Some(entry) = entry {
            out.push((prefix.clone(), entry));
        }
        edges(trie, edges_at, |label, child| {
            if label.is_empty() {
                return Err(Failure::Malformed);
            }
            let mut name = Vec::with_capacity(prefix.len() + label.len());
            name.extend_from_slice(&prefix);
            name.extend_from_slice(label);
            stack.push((child, name));
            Ok(())
        })?;
    }
    Ok(())
}

/// A private-extern definition an export pattern names, which a full link
/// warns it cannot export: a patch, which replays the cached link's
/// warnings, would stay silent about it.
pub fn hidden_export(
    exported: Option<&[bald_symbol_pattern::bytes::BytePattern]>,
    objects: &[bald_macho_input::MachoObject<'_>],
) -> Option<String> {
    let patterns = bald_symbol_pattern::bytes::PatternSet::new(exported?);
    objects.iter().flat_map(|object| object.symbols.iter().map(move |symbol| (object, symbol))).find_map(
        |(object, symbol)| {
            let defined = symbol.is_defined_sect() || symbol.is_absolute();
            let name = object.sym_name(symbol);
            (!symbol.is_stab() && symbol.is_ext() && symbol.is_private_ext() && defined && patterns.matches(name))
                .then(|| String::from_utf8_lossy(name).into_owned())
        },
    )
}

/// An `-alias` name a changed object defines, or refers to with no record of
/// it: the record drops an alias when its target's object is patched, so a
/// patch would miss the duplicate, or bind the reference to a library's name.
pub fn unrecorded_alias<'a>(
    aliases: &'a [(String, String)],
    state: &StateView<'_>,
    objects: &[bald_macho_input::MachoObject<'_>],
) -> Option<&'a str> {
    let aliases: FxHashSet<&str> = aliases.iter().map(|(_, alias)| alias.as_str()).collect();
    if aliases.is_empty() {
        return None;
    }
    objects.iter().flat_map(|object| object.symbols.iter().map(move |symbol| (object, symbol))).find_map(
        |(object, symbol)| {
            if symbol.is_stab() || !symbol.is_ext() {
                return None;
            }
            let &alias = aliases.get(std::str::from_utf8(object.sym_name(symbol)).ok()?)?;
            let defined = symbol.is_defined_sect() || symbol.is_absolute() || symbol.is_common();
            (defined || state.global(alias).is_none()).then_some(alias)
        },
    )
}

#[cfg(test)]
mod tests;

#[test]
fn coalescing_transitions() {
    use ExportBinding::{Absent, Strong, Weak};
    for (old, allowed) in [(Absent, [true, true, false]), (Strong, [true, true, false]), (Weak, [false, true, true])] {
        for (new, ok) in [Absent, Strong, Weak].into_iter().zip(allowed) {
            assert_eq!(old.check(new, b"x", true, || false).is_ok(), ok);
        }
        assert!(old.check(Weak, b"x", false, || unreachable!()).is_err());
    }
    assert!(Weak.check(Strong, b"x", true, || true).is_err());
}
