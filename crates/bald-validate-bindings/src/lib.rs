//! Static symbol resolution and reachability from the selected input objects.
#![forbid(unsafe_code)]
mod common;
pub mod debug;
pub mod gc;
const SHN_ABS: usize = 0xfff1;
const SHN_COMMON: usize = 0xfff2;
use bald_validate_startup::{is_boundary, is_data_limit};
use gc::Discarded;
use {bald_validate_placement::Locations, bald_validate_section_family::family};

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Unsupported(String),
    Contradiction(String),
}

use bald_validate_elf::{Elf, Symbol};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy)]
struct Definition {
    file: usize,
    row: usize,
    strong: bool,
}

// Visit definitions in command order. A collision is a failed obligation
// even if no surviving instruction references the name.
fn select(previous: Option<Definition>, next: Definition) -> Option<Definition> {
    match previous {
        Some(old) if old.strong && next.strong => None,
        Some(old) if !next.strong => Some(old),
        _ => Some(next),
    }
}

#[derive(Default)]
pub struct Bindings<'a> {
    pub gnu_export_dynamic: bool,
    pub metadata: Option<(usize, usize)>,
    shared: bool,
    pub text_entry: bool,
    defs: BTreeMap<&'a [u8], Definition>,
    // A reference can make a definition in a different object less visible.
    visibility: BTreeMap<&'a [u8], u8>,
    localized: BTreeSet<&'a [u8]>,
    required: BTreeSet<&'a [u8]>,
    tls_helpers: BTreeSet<(usize, usize)>,
    absolute_files: BTreeSet<usize>,
    absolute_binding: bool,
    ifunc: bool,
    absolute: BTreeMap<&'a [u8], (u64, u64, u8)>,
    commons: BTreeMap<&'a [u8], common::Common>,
    /// Noncontiguous objects, proved by the merge validator.
    pub pooled: BTreeMap<(usize, usize, u64), (usize, u64)>,
}

fn label(name: &[u8]) -> String {
    String::from_utf8_lossy(name).into_owned()
}

/// A GNU link warning is a diagnostic only. Admit glibc's printable,
/// NUL-terminated form with a single local label over the whole message.
/// No field can point into or originate in these excluded bytes.
pub fn is_warning(obj: &Elf<'_>, index: usize) -> bool {
    let Some(s) = obj.sections.get(index) else { return false };
    let Some(name) = s.name.strip_prefix(b".gnu.warning.") else { return false };
    let Some(message) = s.data.strip_suffix(&[0]) else { return false };
    if name.is_empty()
        || !name.iter().all(|b| b.is_ascii_alphanumeric() || *b == b'_')
        || (s.kind, s.addr, s.flags, s.link, s.info, s.entsize) != (1, 0, 0, 0, 0, 0)
        || s.size != s.data.len() as u64
        || message.is_empty()
        || !message.iter().all(|b| b.is_ascii_graphic() || *b == b' ')
    {
        return false;
    }
    let mut labels = obj.symbols.iter().enumerate().filter(|(_, sym)| sym.section == index);
    let Some((row, marker)) = labels.next() else { return false };
    labels.next().is_none()
        && marker.name.strip_prefix(b"__evoke_link_warning_") == Some(name)
        && (marker.bind, marker.kind, marker.vis, marker.value, marker.size) == (0, 1, 0, 0, s.size)
        && !obj.relas.iter().any(|r| r.section == index || r.symbol == row)
        && obj.symbols.iter().any(|sym| {
            sym.name == name && sym.bind != 0 && obj.sections.get(sym.section).is_some_and(|t| t.flags & 2 != 0)
        })
}

fn local(s: &Symbol<'_>) -> bool {
    s.bind == 0 && (s.kind <= 2 || s.kind == 6) && !s.name.is_empty() && !s.name.starts_with(b".L")
}

impl<'a> Bindings<'a> {
    pub fn value(&self, s: Symbol<'_>, locations: &Locations, file: usize) -> Result<(usize, u64), Error> {
        if s.section == SHN_ABS && self.absolute_files.contains(&file) {
            return Ok((SHN_ABS, s.value));
        }
        if s.kind == 1
            && let Some(&v) = self.pooled.get(&(file, s.section, s.value))
        {
            return Ok(v);
        }
        let missing = || Error::Unsupported(format!("no placement for symbol {:?}", label(s.name)));
        let loc = locations.get(&(file, s.section)).ok_or_else(missing)?;
        let overflow = || Error::Contradiction("symbol value overflow".into());
        let value = loc.address.checked_add(s.value).ok_or_else(overflow)?;
        Ok((loc.output, value))
    }

    pub fn add(&mut self, file: usize, obj: &Elf<'a>, discarded: &Discarded) -> Result<(), Error> {
        if let Some(row) = bald_validate_got::tls::resolver(obj).map_err(|s| Error::Unsupported(s.into()))? {
            self.tls_helpers.insert((file, row));
        }
        for (row, &s) in obj.symbols.iter().enumerate().skip(1) {
            if self.tls_helpers.contains(&(file, row)) || s.is_file() {
                continue; // TLS helper or STT_FILE
            }
            let section = obj.sections.get(s.section);
            if discarded.contains(&(file, s.section)) {
                // A hidden function or object in a losing COMDAT still restricts its winner.
                if s.bind != 0 && matches!(s.kind, 1 | 2) && s.vis == 2 {
                    self.visibility.insert(s.name, s.vis);
                }
                continue;
            }
            if section.is_some_and(|s| s.kind == 17) {
                continue;
            }
            if is_warning(obj, s.section) || s.section == 0 && is_boundary(s.name) {
                continue;
            }
            if s.bind > 2 && !bald_validate_groups::unique_definition(&s, section)
                || s.vis != 0 && (s.bind == 0 || !matches!(s.vis, 2 | 3))
                || s.kind > 3 && !matches!(s.kind, 6 | 10)
                || s.bind != 0 && (s.kind == 3 || s.name.is_empty())
            {
                return Err(Error::Unsupported(format!("symbol {row} metadata")));
            }
            if s.kind == 10 {
                if s.bind == 0
                    || matches!(s.name, b"_start" | b"_init" | b"_fini")
                    || !section.is_some_and(|t| family(t.name) == Some(b".text") && s.value < t.size)
                {
                    return Err(Error::Unsupported("expected a defined global IFUNC resolver in code".into()));
                }
                self.ifunc = true;
            }
            if s.vis != 0 {
                // STV_HIDDEN (2) is more restrictive than STV_PROTECTED (3).
                self.visibility.entry(s.name).and_modify(|v| *v = (*v).min(s.vis)).or_insert(s.vis);
            }
            // GNU ld -r emits section labels even on nonallocated metadata.
            if (s.bind, s.kind, s.size, s.value) == (0, 3, 0, 0)
                && s.name.is_empty()
                && section.is_some_and(|s| {
                    debug::is_debug(s) || s.flags & 2 == 0 && matches!(s.name, b".note.GNU-stack" | b".comment")
                })
                && !obj.relas.iter().any(|r| r.symbol == row)
            {
                continue;
            }
            if s.name == b"_GLOBAL_OFFSET_TABLE_" {
                if (s.section, s.bind, s.kind, s.size, s.value, s.vis) != (0, 1, 0, 0, 0, 0)
                    // Only GOTPC32 and GOTPC64 can refer to the synthetic anchor.
                    || obj.relas.iter().any(|r| r.symbol == row && !bald_validate_got::fields::uses_anchor(r.kind))
                {
                    return Err(Error::Unsupported("unexpected GOT symbol".into()));
                }
                continue;
            }
            if s.section == 0 {
                if s.bind == 1 {
                    self.required.insert(s.name);
                }
                continue;
            }
            if section.is_none() && matches!(s.name, b"_start" | b"_init" | b"_fini") {
                return Err(Error::Unsupported("absolute or common startup symbol".into()));
            }
            if section.is_none() && s.section == SHN_COMMON {
                self.tentative(s, file, row)?;
                continue;
            } else if section.is_none() && s.section == SHN_ABS {
                self.absolute_files.insert(file);
                // An unused assembler constant has no binding or load-bias
                // obligations. Its retained symbol value is still checked.
                self.absolute_binding |=
                    (s.bind, s.kind, s.size) != (0, 0, 0) || obj.relas.iter().any(|r| r.symbol == row);
                if s.kind > 2 || s.name.is_empty() || s.vis != 0 {
                    return Err(Error::Unsupported(format!("absolute symbol {row} metadata")));
                }
                // GNU accepts repeated identical strong absolute definitions.
                let metadata = (s.value, s.size, s.kind);
                if s.bind == 1 && self.absolute.insert(s.name, metadata) == Some(metadata) {
                    continue;
                }
            } else {
                let section = section
                    .filter(|sec| sec.flags & 2 != 0 || self.metadata == Some((file, s.section)))
                    .ok_or_else(|| Error::Unsupported(format!("symbol {row} outside ordinary sections")))?;
                if s.kind != 3 && (s.kind == 6) != bald_validate_tls::is_tls(section) {
                    return Err(Error::Unsupported("symbol type disagrees with TLS storage".into()));
                }
                if s.value > section.size || s.size > section.size - s.value {
                    return Err(Error::Unsupported(format!("symbol {row} outside its contribution")));
                }
            }
            if s.bind == 0 {
                continue;
            }
            let next = Definition { file, row, strong: s.bind != 2 };
            let def = select(self.defs.get(s.name).copied(), next)
                .ok_or_else(|| Error::Contradiction(format!("duplicate strong definition {:?}", label(s.name))))?;
            self.defs.insert(s.name, def);
        }
        Ok(())
    }

    pub fn has_common(&self) -> bool {
        !self.commons.is_empty()
    }

    pub fn has_special_definitions(&self, allow_ifunc: bool, allow_common: bool, allow_absolute: bool) -> bool {
        // A COMMON overridden by a strong definition after resolve()
        // does not allocate a slot. Its references use the regular winner.
        self.absolute_binding && !allow_absolute || self.has_common() && !allow_common || self.ifunc && !allow_ifunc
    }

    pub fn complete(&mut self, defer_unresolved: bool) -> Result<(), Error> {
        self.resolve(defer_unresolved, false)
    }

    /// Shared links and GNU scripts without ENTRY have no implicit _start root.
    pub fn resolve(&mut self, defer_unresolved: bool, shared: bool) -> Result<(), Error> {
        self.shared = shared;
        if !self.tls_helpers.is_empty() && self.defs.contains_key(b"__tls_get_addr".as_slice()) {
            return Err(Error::Unsupported("user-defined TLS resolver".into()));
        }
        self.resolve_commons();
        if !defer_unresolved
            && let Some(&name) =
                self.required.iter().find(|name| !self.defs.contains_key(**name) && !is_data_limit(name))
        {
            return Err(Error::Contradiction(format!("unresolved strong name {:?}", label(name))));
        }
        if !shared && !self.text_entry && !self.defs.contains_key(b"_start".as_slice()) {
            return Err(Error::Unsupported("expected _start".into()));
        }
        Ok(())
    }

    /// Apply the anonymous script after resolving the original names.
    /// GNU publishes all other retained definitions as default-visible locals.
    pub fn localize_except(&mut self, names: [&[u8]; 2]) -> Result<(), Error> {
        for name in names {
            if !self.defs.contains_key(name) || self.visibility.contains_key(name) {
                return Err(Error::Contradiction(format!("missing visible plugin export {:?}", label(name))));
            }
        }
        let private = self.defs.keys().filter(|key| !names.contains(key));
        self.visibility.extend(private.map(|&name| (name, 2)));
        Ok(())
    }

    /// LLD gives script-local definitions local binding and preserves their default visibility.
    pub fn localize(&mut self, name: &'a [u8]) {
        self.visibility.insert(name, 2);
        self.localized.insert(name);
    }

    /// LLD preserves STV_HIDDEN when a global becomes local. An
    /// anonymous version script instead localizes the default visibility.
    pub fn hidden_winner(&self, name: &[u8]) -> bool {
        self.visibility.get(name) == Some(&2) && !self.localized.contains(name)
    }

    pub fn defines(&self, name: &[u8]) -> bool {
        self.defs.contains_key(name)
    }

    pub fn winners(&self) -> impl Iterator<Item = (usize, usize)> + '_ {
        self.defs.values().map(|d| (d.file, d.row))
    }

    pub fn winning_symbols<'b>(&'b self, objects: &'b [Elf<'a>]) -> impl Iterator<Item = (usize, Symbol<'a>)> + 'b {
        self.winners().map(|(f, r)| {
            let s = objects[f].symbols[r];
            (f, Symbol { vis: self.visibility.get(s.name).copied().unwrap_or_default(), ..s })
        })
    }

    pub fn root(&self) -> (usize, usize) {
        let d = self.defs[b"_start".as_slice()];
        (d.file, d.row)
    }

    // Reachability and field checks must use the same input symbol identity.
    pub fn target(&self, file: usize, row: usize, s: Symbol<'_>) -> Result<Option<(usize, usize)>, Error> {
        if s.bind == 0 {
            return Ok((row != 0).then_some((file, row)));
        }
        match self.defs.get(s.name) {
            Some(d) => Ok(Some((d.file, d.row))),
            None if s.bind == 2 || is_boundary(s.name) || is_data_limit(s.name) => Ok(None),
            None => Err(Error::Contradiction(format!("unresolved {:?}", label(s.name)))),
        }
    }

    pub fn address(&self, objects: &[Elf<'_>], locations: &Locations, file: usize, row: usize) -> Result<u64, Error> {
        let target = self.target(file, row, objects[file].symbols[row])?;
        self.resolved_address(objects, locations, target)
    }

    /// The field checker has already selected this target to determine
    /// TLS, IFUNC and weak-reference semantics. Use that same winner.
    pub fn resolved_address(
        &self,
        objects: &[Elf<'_>],
        locations: &Locations,
        target: Option<(usize, usize)>,
    ) -> Result<u64, Error> {
        let Some((owner, index)) = target else { return Ok(0) };
        let winner = objects[owner].symbols[index];
        if winner.section == SHN_COMMON && objects[owner].sections.len() <= SHN_COMMON {
            self.commons
                .get(winner.name)
                .and_then(|c| c.address)
                .ok_or_else(|| Error::Contradiction("missing live COMMON location".into()))
        } else {
            Ok(self.value(winner, locations, owner)?.1)
        }
    }

    pub fn check_symbols(
        &self,
        objects: &[Elf<'_>],
        locations: &Locations,
        (out, forwarded_entry): (&Elf<'_>, Option<u64>),
        (stripped, lld, retained, discard): (bool, bool, bool, bool),
        (dead, folded): (&Discarded, &Discarded),
        hosted: Option<(&bald_validate_client::Client<'_>, bald_validate_client::Request<'_>)>,
    ) -> Result<(), Error> {
        let client = self.shared || bald_validate_elf::dynamic::is_client(out);
        let weak =
            if client && lld && out.kind == 3 { bald_validate_pie::weak::unresolved(objects) } else { BTreeSet::new() };
        if client && self.visibility.keys().any(|&name| !self.defs.contains_key(name) && !weak.contains(name))
            || !client && out.kind != 2 && !self.visibility.is_empty()
        {
            return Err(Error::Unsupported("dynamic symbol visibility".into()));
        }
        if !self.shared && !self.text_entry {
            let (file, row) = self.root();
            let sym = objects[file].symbols[row];
            let input = objects[file].sections[sym.section];
            if family(input.name) != Some(b".text") || sym.value >= input.size {
                return Err(Error::Unsupported("entry outside input code".into()));
            }
            let body = self.value(sym, locations, file)?.1;
            if out.entry != body && forwarded_entry != Some(body) {
                return Err(Error::Contradiction("wrong entry address".into()));
            }
        }
        // GNU --strip-all --emit-relocs keeps a reduced table, inventoried with the retained records.
        if (stripped && !retained) != out.symbols.is_empty() {
            return Err(Error::Contradiction("symbol table disagrees with strip mode".into()));
        }
        if stripped {
            return Ok(());
        }

        let tls = out.segments.iter().find(|p| p.kind == 7);
        let placed = |sym: Symbol<'_>, file| {
            let (section, address) = self.value(sym, locations, file)?;
            let address = if sym.kind == 6 {
                tls.and_then(|p| address.checked_sub(p.vaddr))
                    .ok_or_else(|| Error::Contradiction("TLS symbol outside module".into()))?
            } else {
                address
            };
            Ok::<_, Error>((section, address))
        };
        // The CRT and standalone PIE TLS checks establish their own anchors.
        let mut anchors = client && objects.iter().flat_map(|o| &o.sections).any(|s| s.name == b".tm_clone_table")
            || !client && out.kind == 3 && tls.is_some();
        if self.shared && !lld && !anchors && !dead.is_empty() {
            bald_validate_startup::crt::anchors(out, lld).map_err(|e| Error::Contradiction(e.to_string()))?;
            anchors = true;
        }
        let mut globals = BTreeMap::new();
        let mut locals = BTreeMap::new();
        for s in &out.symbols {
            if s.kind == 10 && (s.bind == 0 || !self.defs.contains_key(s.name)) {
                return Err(Error::Contradiction("unexplained IFUNC definition".into()));
            }
            if is_boundary(s.name) || anchors && local(s) && matches!(s.name, b"_GLOBAL_OFFSET_TABLE_" | b"_DYNAMIC") {
                continue;
            }
            if local(s) && s.name == b"_GLOBAL_OFFSET_TABLE_" && (!client || out.kind == 2) {
                continue; // Required and checked against .got.plt by the GOT table checker.
            }
            if out.kind == 3
                && local(s)
                && s.name == b"_DYNAMIC"
                && s.size == 0
                && ((s.kind, s.vis) == (0, 2) || !lld && !client && (s.kind, s.vis) == (1, 0))
                && out.sections.get(s.section).is_some_and(|t| t.name == b".dynamic" && s.value == t.addr)
            {
                continue;
            }
            // The GNU driver adds a local anchor for the unwind search table.
            if local(s)
                && (s.name, s.kind, s.size) == (b"__GNU_EH_FRAME_HDR".as_slice(), 0, 0)
                && out.sections.get(s.section).is_some_and(|t| t.name == b".eh_frame_hdr" && s.value == t.addr)
            {
                continue;
            }
            // A GNU executable can print the shadowed DSO version in
            // .symtab for a weak regular function. This is diagnostic
            // spelling only. .dynsym still has to publish the unversioned
            // definition. Verify the suffix against the retained library.
            let mut name = s.name;
            if !lld
                && !self.shared
                && (s.bind, s.kind, s.vis) == (2, 2, 0)
                && let Some((c, req)) = hosted
                && let Some(at) = name.iter().position(|&b| b == b'@')
                && self.defs.contains_key(&name[..at])
            {
                let base = &name[..at];
                let mut providers = c.needed().iter().filter_map(|&i| req.libraries[i].library.lookup(base, None));
                if !providers
                    .next()
                    .is_some_and(|e| e.symbol.kind == 2 && e.default && e.version == Some(&name[at + 1..]))
                    || providers.next().is_some()
                {
                    return Err(Error::Contradiction(format!("wrong output definition version {:?}", label(name))));
                }
                name = base;
            }
            // LLD localizes a hidden global and keeps STV_HIDDEN. Keep it
            // distinct from a same-named ordinary STB_LOCAL in another file.
            if local(s) && !(lld && s.vis == 2) {
                *locals.entry((s.name, s.kind, s.size, s.section, s.value, s.vis)).or_insert(0usize) += 1;
            } else if (s.bind != 0 || lld && s.vis == 2) && globals.insert(name, s).is_some() {
                return Err(Error::Contradiction(format!("duplicate output symbol {:?}", label(s.name))));
            }
        }
        for name in weak {
            let live = dead.is_empty()
                || objects.iter().enumerate().any(|(file, obj)| {
                    obj.symbols.iter().enumerate().any(|(row, s)| {
                        s.name == name
                            && bald_validate_pie::weak::hook(s)
                            && obj.relas.iter().any(|r| r.symbol == row && !dead.contains(&(file, r.section)))
                    })
                });
            if !live {
                if globals.contains_key(name) {
                    return Err(Error::Contradiction(format!("discarded hidden weak symbol {:?}", label(name))));
                }
                continue;
            }
            if !globals
                .get(name)
                .is_some_and(|s| (s.section, s.bind, s.kind, s.vis, s.value, s.size) == (0, 0, 0, 2, 0, 0))
            {
                return Err(Error::Contradiction(format!("wrong hidden weak symbol {:?}", label(name))));
            }
        }
        // GNU localizes all hidden definitions for DSOs and -E, otherwise only PLT32 targets in PIEs.
        let localize = !lld && (self.shared || self.gnu_export_dynamic);
        let mut hidden_calls = BTreeSet::new();
        if !localize && client && out.kind == 3 && !lld {
            for (file, obj) in objects.iter().enumerate() {
                for r in &obj.relas {
                    let s = obj.symbols[r.symbol];
                    let call = r.kind == 4 && s.bind != 0 && obj.sections[r.section].flags & 2 != 0;
                    if call && !dead.contains(&(file, r.section)) {
                        hidden_calls.insert(s.name);
                    }
                }
            }
        }
        for (&name, d) in &self.defs {
            let expected = objects[d.file].symbols[d.row];
            if expected.section == SHN_COMMON && objects[d.file].sections.len() <= SHN_COMMON {
                continue; // Metadata and location were checked by common_end.
            }
            if dead.contains(&(d.file, expected.section)) {
                if globals.contains_key(name) {
                    return Err(Error::Contradiction(format!("discarded definition {:?}", label(name))));
                }
                continue;
            }
            let vis = self.visibility.get(name).copied().unwrap_or_default();
            let (section, address) = placed(expected, d.file)?;
            if let Some((owner, stub)) = hosted.and_then(|(c, _)| c.indirect().canonical((d.file, d.row))) {
                if !globals.get(name).is_some_and(|s| {
                    (s.section, s.value, s.size, s.kind, s.bind, s.vis) == (owner, stub, 0, 2, expected.bind, vis)
                }) {
                    return Err(Error::Contradiction(format!("wrong canonical IFUNC definition {:?}", label(name))));
                }
                continue;
            }
            if vis == 2 && (localize || self.localized.contains(name) || hidden_calls.contains(name)) {
                if globals.contains_key(name) {
                    return Err(Error::Contradiction(format!("global hidden definition {:?}", label(name))));
                }
                let count = locals
                    .get_mut(&(name, expected.kind, expected.size, section, address, 0))
                    .filter(|n| **n > 0)
                    .ok_or_else(|| Error::Contradiction(format!("wrong output definition {:?}", label(name))))?;
                *count -= 1;
                continue;
            }
            let bind = if lld && vis == 2 { 0 } else { expected.bind };
            if !globals.get(name).is_some_and(|s| {
                (s.section, s.value, s.size, s.kind, s.bind, s.vis)
                    == (section, address, expected.size, expected.kind, bind, vis)
            }) {
                return Err(Error::Contradiction(format!("wrong output definition {:?}", label(name))));
            }
        }
        // Match repeated local names across files as a multiset.
        for (file, obj) in objects.iter().enumerate() {
            for &s in obj.symbols.iter().filter(|s| !discard && local(s)) {
                if obj.sections.get(s.section).is_some_and(|s| s.kind == 17)
                    || dead.contains(&(file, s.section))
                    || !lld && folded.contains(&(file, s.section))
                    || is_warning(obj, s.section)
                {
                    continue;
                }
                // GNU omits the local begin marker of an empty clone table.
                // Its location is still required by PC-relative references.
                if !lld
                    && s.name == b"__TMC_LIST__"
                    && obj.sections.get(s.section).is_some_and(|s| s.name == b".tm_clone_table")
                {
                    continue;
                }
                let (section, address) = placed(s, file)?;
                let key = (s.name, s.kind, s.size, section, address, s.vis);
                let count = locals
                    .get_mut(&key)
                    .filter(|n| **n > 0)
                    .ok_or_else(|| Error::Contradiction(format!("input {file}: missing local {:?}", label(s.name))))?;
                *count -= 1;
            }
        }
        if !(dead.is_empty() && folded.is_empty()) && locals.values().any(|&count| count != 0) {
            return Err(Error::Contradiction("unexpected retained local symbol".into()));
        }
        Ok(())
    }
}

#[cfg(kani)]
#[kani::proof]
fn first_weak_or_unique_strong() {
    let (a, b, c): (bool, bool, bool) = kani::any();
    let def = |file, strong| Definition { file, row: file + 1, strong };
    let first = select(None, def(0, a)).unwrap();
    let result = select(Some(first), def(1, b)).and_then(|d| select(Some(d), def(2, c)));
    let count = u8::from(a) + u8::from(b) + u8::from(c);
    assert!(result.is_none() == (count > 1));
    if let Some(d) = result {
        let winner = if c {
            2
        } else if b {
            1
        } else {
            0
        };
        assert!(d.file == winner && d.row == winner + 1 && d.strong == (count == 1));
        kani::cover!(count == 0, "three weak definitions use the first");
        kani::cover!(c, "last strong overrides weak");
    }
    kani::cover!(result.is_none(), "multiple strong definitions rejected");
}
