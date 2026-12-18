//! Input graph shared by the native C2 backend and the Windows executable
//! used under Wine. Symbols are byte strings, never file names.
use anyhow::{Context, Result, ensure};
use bald_symbol_pattern::Pattern;
use rustc_hash::{FxHashMap as Map, FxHashSet as Set};
use std::collections::VecDeque;
use std::rc::Rc;

mod producer;
pub mod resolver;

type Name = Rc<[u8]>;

#[derive(Default)]
pub struct Unit {
    pub ir: bool,
    pub eager: bool,
    pub code_import: bool,
    deferred: bool,
    pub input: u32,
    pub offset: u32,
    pub size: u32,
    // C2 retains an opaque per-unit token. The units vector can grow
    // while adding default libraries, so its elements cannot be tokens.
    pub token: Option<Box<[u32; 3]>>,
    pub defines: Vec<Name>,
    libraries: Vec<Name>,
    options: Vec<Name>,
    references: Vec<Name>,
    alternates: Vec<Name>,
    weak: Vec<(Name, u8)>,
}

#[derive(Clone, Copy)]
enum Startup {
    Dll,
    Infer,
    Console,
    Gui,
}

#[derive(Clone, Default)]
struct Includes {
    names: Vec<Name>,
    globs: Vec<Pattern>,
}

pub struct Inputs {
    includes: Option<Box<Includes>>,
    startup: Option<Startup>,
    pub discover: bool,
    pub machine: u16,
    pub dll: bool,
    pub gc: bool,
    pub incremental: bool,
    pub omit_types: bool,
    pub debug: bool,
    pub units: Vec<Unit>,
    command: Unit,
    roots: Vec<Name>,
}

impl Inputs {
    /// See bald-pe-msvc-inputs::manifest. The helper must also reject malformed
    /// files when launched independently of the linker.
    pub fn parse(mut data: &[u8]) -> Result<Self> {
        let header = data.split_off(..8).context("truncated C2 header")?;
        let current = &header[..4] == b"BC26";
        ensure!(
            (current || &header[..4] == b"BC25") && header[6] <= 1 && header[7] <= if current { 127 } else { 3 },
            "invalid input manifest"
        );
        let discover = current && header[7] & 16 == 0;
        let incremental = header[7] & 2 != 0;
        let omit_types = header[7] & 32 != 0;
        let full_debug = header[7] & 64 != 0;
        ensure!(!full_debug || (!incremental && !omit_types), "conflicting C2 debug modes");
        let mut inputs = Self {
            includes: None,
            startup: match header[7] & 12 {
                4 if header[6] != 0 => Some(Startup::Dll),
                4 => Some(Startup::Infer),
                8 => Some(Startup::Console),
                12 => Some(Startup::Gui),
                _ => None,
            },
            discover,
            machine: u16::from_le_bytes([header[4], header[5]]),
            dll: header[6] != 0,
            gc: header[7] & 1 != 0,
            incremental,
            omit_types,
            debug: full_debug || (incremental && !omit_types),
            units: Vec::new(),
            command: Unit::default(),
            roots: Vec::new(),
        };
        loop {
            let tag = *data.split_off_first().context("truncated input manifest")?;
            match tag {
                b'!' => {
                    ensure!(data.is_empty(), "trailing input records");
                    return Ok(inputs);
                }
                b'G' | b'M' | b'N' | b'P' => {
                    let eager = *data.split_off_first().context("missing input flags")?;
                    ensure!(eager <= 1, "invalid input flags");
                    ensure!(tag != b'P' || (current && eager == 0), "invalid deferred native member");
                    let mut field = || {
                        data.split_off(..4)
                            .and_then(|s| s.try_into().ok())
                            .map(u32::from_le_bytes)
                            .context("truncated input record")
                    };
                    let (input, offset, size) = (field()?, field()?, field()?);
                    let ir = tag == b'G';
                    inputs.units.push(Unit {
                        ir,
                        token: ir.then(|| Box::new([input, offset, size])),
                        code_import: tag == b'M',
                        deferred: tag == b'P',
                        eager: eager != 0,
                        input,
                        offset,
                        size,
                        ..Unit::default()
                    });
                }
                b'D' | b'R' | b'W' | b'A' | b'I' | b'L' | b'T' | b'O' | b'B' => {
                    let end = data.iter().position(|&b| b == 0).context("unterminated symbol")?;
                    ensure!(end != 0, "empty input symbol");
                    let name = Name::from(&data[..end]);
                    data = &data[end + 1..];
                    if matches!(tag, b'O' | b'B') {
                        ensure!(current && inputs.units.is_empty(), "unexpected optional C2 include");
                        let includes = inputs.includes.get_or_insert_with(Default::default);
                        if tag == b'O' {
                            includes.names.push(name);
                        } else {
                            includes.globs.push(Pattern::parse(std::str::from_utf8(&name)?));
                        }
                        continue;
                    }
                    if tag == b'R' && inputs.units.is_empty() {
                        inputs.roots.push(name);
                        continue;
                    }
                    let owner = inputs.units.last_mut().unwrap_or(&mut inputs.command);
                    match tag {
                        b'W' => {
                            let search = *data.split_off_first().context("missing weak search")?;
                            ensure!((1..=4).contains(&search), "invalid weak search");
                            owner.weak.push((name, search));
                        }
                        b'T' => {
                            ensure!(current, "unexpected image directive");
                            owner.options.push(name);
                        }
                        b'L' => {
                            ensure!(discover, "unexpected default library directive");
                            owner.libraries.push(name);
                        }
                        b'A' => owner.alternates.push(name),
                        b'D' => owner.defines.push(name),
                        _ => owner.references.push(name),
                    }
                }
                _ => anyhow::bail!("invalid input record"),
            }
        }
    }
}

/// The native CRT archive supplies a default process-attach callback
/// alongside its startup routine on each target.
pub fn dll_callback(startup: &[u8]) -> Option<&'static [u8]> {
    match startup {
        b"_DllMainCRTStartup" => Some(b"DllMain"),
        b"__DllMainCRTStartup@12" => Some(b"_DllMain@12"),
        _ => None,
    }
}

const NOLIBRARY: u8 = 1;
const LIBRARY: u8 = 2;
const ALIAS: u8 = 3;
const ANTI: u8 = 4;

struct Weak {
    search: u8,
    prior: bool,
    target: Option<Name>,
}
impl Weak {
    fn search_library(&self, legacy: bool, strong: bool) -> bool {
        // Before LINK 14.36 a late strong reference could reopen a NOLIBRARY search.
        self.search == LIBRARY || (legacy && strong && self.search == NOLIBRARY) || (self.prior && self.search != ALIAS)
    }
    fn slot(&self, name: &[u8]) -> bool {
        self.search == ANTI && name.starts_with(b"__imp_")
    }
}

#[derive(Default)]
pub struct Graph {
    pub throwing_new: bool,
    startup: Option<Startup>,
    i386: bool,
    legacy: bool,
    pub defined: Set<Name>,
    pub external: Set<Name>,
    index: Map<Name, usize>,
    selected: Vec<bool>,
    weak: Map<Name, Weak>,
    alternates: Map<Name, Name>,
    requested: Map<Name, bool>,
    needed: VecDeque<Name>,
    pending: VecDeque<Name>,
    forced: Vec<usize>,
    includes: Option<Box<Includes>>,
    retained: Vec<Name>,
    discover: bool,
    missed: VecDeque<Name>,
    deferred: Vec<u8>,
    searching: bool,
    changed: bool,
    known_libraries: Set<Name>,
    libraries: Vec<u8>,
}

impl Graph {
    pub fn new(inputs: &Inputs, legacy: bool) -> Result<Self> {
        let mut g = Self { legacy, startup: inputs.startup, i386: inputs.machine == 0x14c, ..Self::default() };
        g.includes.clone_from(&inputs.includes);
        g.native(&inputs.command)?;
        g.discover = inputs.discover;
        // Command line directives are already held by the resolver and
        // retain their own search precedence and suppression semantics.
        if !inputs.command.libraries.is_empty() {
            g.libraries.push(0);
        }
        for name in &inputs.roots {
            let name = if inputs.machine == 0x14c && name[0] != b'?' {
                Name::from([b"_".as_slice(), name].concat())
            } else {
                name.clone()
            };
            g.reference(name, true, true);
        }
        for entry in [
            "main",
            "wmain",
            "WinMain",
            "wWinMain",
            "DllMain",
            "_main",
            "_wmain",
            "_WinMain@16",
            "_wWinMain@16",
            "_DllMain@12",
        ] {
            g.external.insert(Name::from(entry.as_bytes()));
        }
        g.extend(&inputs.units);
        Ok(g)
    }

    pub fn extend(&mut self, units: &[Unit]) {
        let start = self.selected.len();
        self.selected.resize(start + units.len(), false);
        for (i, unit) in units.iter().enumerate().filter(|(_, u)| !u.eager) {
            for name in &unit.defines {
                self.index.entry(name.clone()).or_insert(start + i);
            }
        }
        if units.iter().any(|u| !u.eager) {
            self.needed.append(&mut self.missed);
        }
    }

    fn library(&mut self, directive: Name) {
        if self.discover && self.known_libraries.insert(directive.clone()) {
            self.libraries.extend_from_slice(&directive);
            self.libraries.push(0);
        }
    }

    fn needs_search(&self) -> bool {
        !self.libraries.is_empty() || (self.searching && self.changed && !self.missed.is_empty())
    }

    pub fn take_libraries(&mut self) -> Option<Vec<u8>> {
        if !self.deferred.is_empty() {
            return Some(std::mem::take(&mut self.deferred));
        }
        if !self.needs_search() {
            return None;
        }
        self.searching = true;
        self.changed = false;
        let mut request = vec![b'L'];
        request.extend((self.libraries.len() as u64).to_le_bytes());
        request.append(&mut self.libraries);
        // Keep large CRT indexes in the driver. Ask only for entries
        // that can satisfy an outstanding request, in request order.
        for name in &self.missed {
            if self.defined.contains(name) {
                continue;
            }
            if self.weak.get(name).is_some_and(|p| p.search == ANTI && !p.slot(name)) {
                request.extend_from_slice(b"__imp_");
                request.extend_from_slice(name);
                request.push(0);
            }
            request.extend_from_slice(name);
            request.push(0);
        }
        Some(request)
    }

    // Match the final COFF walk: consider all optional roots together,
    // after ordinary extraction. Only a still-lazy definition is pulled
    // in by /includeoptional. A glob also keeps a plain object definition.
    fn optional(&mut self, units: &[Unit], mut options: Includes) {
        if !options.globs.is_empty() {
            let matches = |name: &&Name| options.globs.iter().any(|p| p.matches(name));
            self.external.extend(self.defined.iter().filter(matches).cloned());
            let lazy = units.iter().filter(|u| !u.eager).flat_map(|u| &u.defines);
            options.names.extend(lazy.filter(matches).cloned());
        }
        for name in options.names {
            if !self.defined.contains(&name)
                && let Some(i) = self.lookup(&name)
            {
                if units[i].ir || units[i].offset == 0 || units[i].size == 0 {
                    self.retained.push(name.clone());
                }
                self.reference(name, true, true);
            }
        }
    }

    pub fn select(&mut self, i: usize, unit: &Unit) -> Result<()> {
        self.selected[i] = true;
        if unit.deferred {
            if self.deferred.is_empty() {
                self.deferred.push(b'P');
            }
            for word in [unit.input, unit.offset, unit.size] {
                self.deferred.extend(word.to_le_bytes());
            }
        }
        self.defined.extend(unit.defines.iter().cloned());
        if !unit.ir {
            // A native COMDAT can also have a definition in IR. Its callers
            // refer to a defined symbol, not an undefined external. C2 must
            // preserve their ABI and cannot specialize for the IR calls alone.
            self.external.extend(unit.defines.iter().cloned());
        }
        self.native(unit)
    }

    fn native(&mut self, unit: &Unit) -> Result<()> {
        for directive in &unit.libraries {
            self.library(directive.clone());
        }
        for (name, search) in &unit.weak {
            self.weak_reference(name.clone(), *search, None);
        }
        for option in &unit.options {
            let i = option.iter().position(|&b| b == b':').context("missing C2 option value")?;
            self.image_option(&option[..i], &option[i + 1..])?;
        }
        for rule in &unit.alternates {
            self.alternate(rule)?;
        }
        for name in &unit.references {
            self.reference(name.clone(), true, true);
        }
        Ok(())
    }

    pub fn ir_reference(&mut self, name: Name) {
        self.reference(name, false, true);
    }
    fn reference(&mut self, name: Name, native: bool, strong: bool) {
        if native {
            self.external.insert(name.clone());
        }
        if let Some(old) = self.requested.get_mut(&name) {
            if strong && !*old {
                *old = true;
                if self.alternates.contains_key(&name) {
                    self.pending.push_back(name);
                }
            }
        } else {
            self.changed = true;
            self.requested.insert(name.clone(), strong);
            self.needed.push_back(name);
        }
    }

    fn alternate(&mut self, mapping: &[u8]) -> Result<()> {
        let i = mapping.iter().position(|&b| b == b'=').context("invalid /alternatename")?;
        ensure!(i > 0 && i + 1 < mapping.len(), "invalid /alternatename");
        let name = Name::from(&mapping[..i]);
        let target = Name::from(&mapping[i + 1..]);
        if let Some(old) = self.alternates.get(&name) {
            ensure!(*old == target, "conflicting /alternatename");
        } else {
            if self.requested.contains_key(&name) {
                self.pending.push_back(name.clone());
            }
            self.alternates.insert(name, target);
        }
        Ok(())
    }

    pub fn weak_reference(&mut self, name: Name, search: u8, target: Option<Name>) {
        self.external.insert(name.clone());
        if let Some(old) = self.weak.get_mut(&name) {
            if old.search == ANTI && search == ALIAS {
                *old = Weak { search, prior: false, target: None };
            }
            return;
        }
        let prior = self.requested.get(&name) == Some(&true);
        self.weak.insert(name.clone(), Weak { search, prior, target });
        if search == LIBRARY {
            self.reference(name, false, false);
        }
    }

    fn image_option(&mut self, key: &[u8], value: &[u8]) -> Result<()> {
        if key.eq_ignore_ascii_case(b"export") {
            if let Some(local) = bald_pe_symbol_plan::coff_local_export_target(value) {
                // Unlike command-line exports these are COFF spellings.
                self.reference(Name::from(local), true, true);
            }
        } else if key.eq_ignore_ascii_case(b"entry") {
            ensure!(!value.is_empty(), "empty LTCG entry point");
            // Match the native lld-link driver. Even an overridden entry
            // directive keeps its symbol live, but the command line wins.
            self.startup = None;
            let name = if self.i386 && value[0] != b'?' {
                Name::from([b"_".as_slice(), value].concat())
            } else {
                Name::from(value)
            };
            self.reference(name, true, true);
        } else if key.eq_ignore_ascii_case(b"subsystem")
            && matches!(self.startup, Some(Startup::Infer | Startup::Gui | Startup::Console))
        {
            let name = value.split(|&b| b == b',').next().unwrap_or_default();
            self.startup = Some(if name.eq_ignore_ascii_case(b"windows") {
                Startup::Gui
            } else if name.eq_ignore_ascii_case(b"default") {
                Startup::Infer
            } else {
                Startup::Console
            });
        } else if key.eq_ignore_ascii_case(b"throwingnew") {
            self.throwing_new = true;
        }
        Ok(())
    }

    pub fn directives(&mut self, text: &[u8]) -> Result<()> {
        let mut quoted = false;
        let mut token = Vec::new();
        for ch in text.iter().copied().chain([0]) {
            if ch == b'"' {
                quoted = !quoted;
            } else if ch != 0 && (quoted || !ch.is_ascii_whitespace()) {
                token.push(ch);
            } else {
                if matches!(token.first(), Some(b'/' | b'-')) {
                    let mut option = token[1..].splitn(2, |&b| b == b':');
                    let key = option.next().unwrap_or_default();
                    let value = option.next().unwrap_or_default();
                    if key.eq_ignore_ascii_case(b"alternatename") {
                        self.alternate(value)?;
                    } else if key.eq_ignore_ascii_case(b"include") {
                        self.reference(Name::from(value), true, true);
                    } else if self.discover
                        && [b"defaultlib".as_slice(), b"nodefaultlib", b"disallowlib"]
                            .iter()
                            .any(|name| key.eq_ignore_ascii_case(name))
                    {
                        self.library(Name::from(token.as_slice()));
                    } else {
                        self.image_option(key, value)?;
                    }
                }
                token.clear();
            }
        }
        Ok(())
    }

    // LINK infers the subsystem and wide spelling from live definitions.
    // An unused wmain in a library must not change the startup routine.
    // Follow the CRT member's own reference to pull main from a library.
    fn start(&mut self, choice: Startup) {
        let candidates: [&[u8]; 4] = if self.i386 {
            [b"_main", b"_wmain", b"_WinMain@16", b"_wWinMain@16"]
        } else {
            [b"main", b"wmain", b"WinMain", b"wWinMain"]
        };
        let [main, wide, win, wwin] = candidates.map(|name| self.defined.contains(name));
        let gui = match choice {
            Startup::Dll => {
                let name = if self.i386 { "__DllMainCRTStartup@12" } else { "_DllMainCRTStartup" };
                self.reference(Name::from(name.as_bytes()), true, true);
                return;
            }
            Startup::Console => false,
            Startup::Gui => true,
            Startup::Infer if main || wide => false,
            Startup::Infer if win || wwin => true,
            Startup::Infer => return,
        };
        let name = if gui {
            if wwin && !win { "wWinMainCRTStartup" } else { "WinMainCRTStartup" }
        } else if wide && !main {
            "wmainCRTStartup"
        } else {
            "mainCRTStartup"
        };
        let name = if self.i386 { Name::from(format!("_{name}").into_bytes()) } else { Name::from(name.as_bytes()) };
        self.reference(name, true, true);
    }

    fn lookup(&self, name: &[u8]) -> Option<usize> {
        self.index.get(name).copied().filter(|&i| !self.selected[i])
    }

    /// Drain primary requests before fallbacks, including requests made by
    /// newly selected members. Only independent references enable a second alias.
    pub fn next_member(&mut self, units: &[Unit]) -> Option<usize> {
        loop {
            while let Some(name) = self.needed.pop_front() {
                if self.defined.contains(&name) {
                    continue;
                }
                let policy = self.weak.get(&name);
                let strong = self.requested[&name];
                if policy.is_none_or(|p| p.search_library(self.legacy, strong)) {
                    if let Some(i) = self.lookup(&name) {
                        // LINK can satisfy the startup member's new reference
                        // within the same archive, before revisiting earlier
                        // lazy libraries. An independent reference (including
                        // /INCLUDE) has already established its own order.
                        if !units[i].ir
                            && let Some(callback) = dll_callback(&name)
                            && !self.requested.contains_key(callback)
                            && !self.defined.contains(callback)
                            && let Some(peer) = units.iter().position(|u| {
                                u.input == units[i].input
                                    && !u.eager
                                    && !u.ir
                                    && u.defines.iter().any(|n| &**n == callback)
                            })
                        {
                            self.index.insert(Name::from(callback), peer);
                        }
                        if let Some(p) = policy
                            && !units[i].ir
                        {
                            if units[i].code_import && p.slot(&name) {
                                let base = &name[6..];
                                if let Some(local) = self.lookup(base)
                                    && units[local].ir
                                    && self.requested.contains_key(base)
                                    && !self.defined.contains(base)
                                {
                                    self.needed.push_front(name);
                                    return Some(local);
                                }
                            }
                            self.forced.push(i);
                        }
                        return Some(i);
                    }
                } else if policy.is_some_and(|p| p.search == ANTI)
                    && strong
                    && !name.starts_with(b"__imp_")
                    && let Some(i) = self.lookup(&[b"__imp_".as_slice(), &name].concat())
                    && units[i].code_import
                {
                    self.forced.push(i);
                    return Some(i);
                }
                if self.discover {
                    self.missed.push_back(name.clone());
                }
                if policy.is_some_and(|p| p.target.is_some()) || self.alternates.contains_key(&name) {
                    self.pending.push_back(name);
                }
            }
            if self.deferred.is_empty()
                && let Some(choice) = self.startup.take()
            {
                self.start(choice);
                continue;
            }
            // Resolve newly discovered libraries before accepting weak
            // fallbacks or following /alternatename.
            if self.needs_search() || !self.deferred.is_empty() {
                return None;
            }
            let Some(name) = self.pending.pop_front() else {
                let includes = self.includes.take()?;
                self.optional(units, *includes);
                continue;
            };
            if self.defined.contains(&name) {
                continue;
            }
            let policy = self.weak.get(&name);
            if let Some(target) = policy.and_then(|p| p.target.clone()) {
                self.reference(target, true, true);
            } else if self.requested[&name]
                && policy.is_none_or(|p| p.search != ALIAS)
                && let Some(target) = self.alternates.get(&name)
            {
                self.reference(target.clone(), true, false);
            }
        }
    }

    /// Encode selected native members and unresolved names for the final
    /// default-library search. See bald-pe-msvc-inputs::archive::promote.
    pub fn selection(&self, units: &[Unit]) -> Result<Vec<u8>> {
        let mut out = Vec::new();
        for &i in &self.forced {
            out.extend(units[i].input.to_le_bytes());
            out.extend(units[i].offset.to_le_bytes());
        }
        // By the native walk an extracted /GL member is a plain object.
        // Report its optional GC roots before the archive index disappears.
        for name in self.retained.iter().filter(|n| self.defined.contains(*n)) {
            out.extend((u32::MAX - 2).to_le_bytes());
            out.extend(u32::try_from(name.len())?.to_le_bytes());
            out.extend_from_slice(name);
        }
        let mut require = |name: &[u8], thunk: bool| -> Result<()> {
            out.extend((u32::MAX - u32::from(thunk)).to_le_bytes());
            out.extend(u32::try_from(name.len())?.to_le_bytes());
            out.extend(name);
            Ok(())
        };
        for (name, p) in &self.weak {
            if p.search == ALIAS
                || p.target.is_some()
                || (p.slot(name) && (!p.prior || self.defined.contains(&name[6..])))
            {
                continue;
            }
            if self.requested.get(name) == Some(&true)
                && !self.defined.contains(name)
                && !self.alternates.contains_key(name)
            {
                require(name, p.search == ANTI && !p.slot(name))?;
            }
        }
        for (name, target) in &self.alternates {
            if self.requested.get(name) == Some(&true)
                && !self.defined.contains(name)
                && !self.weak.contains_key(name)
                && self.requested.get(target) == Some(&false)
                && self.alternates.contains_key(target)
                && !self.defined.contains(target)
                && !self.weak.contains_key(target)
            {
                require(name, false)?;
            }
        }
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::{Graph, Inputs, Name, Unit};

    fn parse(records: &[u8]) -> anyhow::Result<Inputs> {
        Inputs::parse(&[b"BC25\x64\x86\x00\x03".as_slice(), records].concat())
    }

    #[test]
    fn reject_invalid_or_truncated_manifests() {
        for data in [b"".as_slice(), b"!extra", b"Wname\0\x05!", b"N\x00!", b"R\0!", b"Aunterminated!", b"?!"] {
            assert!(parse(data).is_err());
        }
        assert!(Inputs::parse(b"BC24\x64\x86\x00\x03!").is_err());
        assert!(Inputs::parse(b"BC25\x64\x86\x00\x04!").is_err());
    }

    #[test]
    fn archive_selection_drains_new_references_before_fallbacks() {
        let mut inputs = parse(b"Rfirst\0Afirst=second\0!").unwrap();
        for name in ["first", "second", "third"] {
            inputs.units.push(Unit { ir: true, defines: vec![Name::from(name.as_bytes())], ..Unit::default() });
        }
        let mut graph = Graph::new(&inputs, false).unwrap();
        assert_eq!(graph.next_member(&inputs.units), Some(0));
        graph.select(0, &inputs.units[0]).unwrap();
        graph.directives(br#" /INCLUDE:"third" "#).unwrap();
        assert_eq!(graph.next_member(&inputs.units), Some(2));
        graph.select(2, &inputs.units[2]).unwrap();
        assert!(graph.next_member(&inputs.units).is_none());
        assert!(graph.selection(&inputs.units).unwrap().is_empty());
    }

    #[test]
    fn search_selected_directives_before_applying_weak_fallbacks() {
        let mut inputs = Inputs::parse(b"BC26\x64\x86\x00\x01Rfoo\0Afoo=alternate\0!").unwrap();
        let mut graph = Graph::new(&inputs, false).unwrap();
        graph.directives(br#" /DEFAULTLIB:"foo lib" "#).unwrap();
        assert!(graph.next_member(&inputs.units).is_none());
        assert_eq!(&graph.take_libraries().unwrap()[9..], b"/DEFAULTLIB:foo lib\0foo\0");
        let extra = parse(b"G\0\x01\0\0\0\x40\0\0\0\x30\0\0\0Dfoo\0!").unwrap();
        graph.extend(&extra.units);
        inputs.units.extend(extra.units);
        assert_eq!(graph.next_member(&inputs.units), Some(0));
        graph.select(0, &inputs.units[0]).unwrap();
        assert!(graph.next_member(&inputs.units).is_none());
        assert!(!graph.external.contains(b"alternate".as_slice()));
    }

    #[test]
    fn image_directives_work_with_library_search_disabled() {
        let inputs =
            Inputs::parse(b"BC26\x4c\x01\x00\x14Tentry:custom\0Texport:public=_internal,DATA\0Tthrowingnew:\0!")
                .unwrap();
        let mut graph = Graph::new(&inputs, false).unwrap();
        assert!(graph.throwing_new && !inputs.discover);
        assert!(graph.external.contains(b"_custom".as_slice()));
        assert!(graph.external.contains(b"_internal".as_slice()));
        graph.directives(b"/DEFAULTLIB:unused /EXPORT:fwd=other.func").unwrap();
        assert!(graph.next_member(&inputs.units).is_none());
        assert!(graph.take_libraries().is_none());
        assert!(!graph.external.contains(b"other.func".as_slice()));
        assert!(parse(b"Tentry:custom\0!").is_err());
        assert!(Inputs::parse(b"BC26\x64\x86\0\x14L/defaultlib:x\0!").is_err());
    }

    #[test]
    fn dll_startup_prefers_its_own_callback_unless_already_requested() {
        for force in [false, true] {
            let mut inputs = Inputs::parse(b"BC26\x64\x86\x01\x04!").unwrap();
            for (input, ir, name) in [(0, true, "DllMain"), (1, false, "_DllMainCRTStartup"), (1, false, "DllMain")] {
                inputs.units.push(Unit { input, ir, defines: vec![Name::from(name.as_bytes())], ..Unit::default() });
            }
            inputs.units[1].references.push(Name::from(b"DllMain".as_slice()));
            let mut graph = Graph::new(&inputs, false).unwrap();
            if force {
                graph.directives(b"/include:DllMain").unwrap();
            }
            let mut selected = Vec::new();
            while let Some(i) = graph.next_member(&inputs.units) {
                selected.push(i);
                graph.select(i, &inputs.units[i]).unwrap();
            }
            assert_eq!(selected, if force { [0, 1] } else { [1, 2] });
        }
    }

    #[test]
    fn only_legacy_link_searches_after_a_late_strong_reference() {
        let inputs = parse(b"Whook\0\x01Ihook\0G\x00\x01\0\0\0\x40\0\0\0\x30\0\0\0Dhook\0!").unwrap();
        assert!(inputs.incremental && inputs.gc && !inputs.dll);
        assert_eq!(inputs.units[0].offset, 64);
        let mut old = Graph::new(&inputs, true).unwrap();
        assert_eq!(old.next_member(&inputs.units), Some(0));
        let mut new = Graph::new(&inputs, false).unwrap();
        assert_eq!(new.next_member(&inputs.units), None);
        assert_eq!(new.selection(&inputs.units).unwrap(), b"\xff\xff\xff\xff\x04\0\0\0hook");
    }
}
