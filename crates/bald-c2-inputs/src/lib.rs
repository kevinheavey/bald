//! Input graph shared by the native C2 backend and the Windows executable
//! used under Wine. Symbols are byte strings, never file names.
use anyhow::{Context, Result, ensure};
use rustc_hash::{FxHashMap as Map, FxHashSet as Set};
use std::collections::VecDeque;
use std::rc::Rc;

mod producer;

type Name = Rc<[u8]>;

#[derive(Default)]
pub struct Unit {
    pub ir: bool,
    pub eager: bool,
    pub code_import: bool,
    pub input: u32,
    pub offset: u32,
    pub size: u32,
    pub defines: Vec<Name>,
    references: Vec<Name>,
    alternates: Vec<Name>,
    weak: Vec<(Name, u8)>,
}

pub struct Inputs {
    pub machine: u16,
    pub dll: bool,
    pub gc: bool,
    pub incremental: bool,
    pub units: Vec<Unit>,
    command: Unit,
    roots: Vec<Name>,
}

impl Inputs {
    /// See bald-pe-msvc-ltcg::manifest. The helper must also reject malformed
    /// files when launched independently of the linker.
    pub fn parse(mut data: &[u8]) -> Result<Self> {
        let header = data.split_off(..8).context("truncated C2 header")?;
        ensure!(&header[..4] == b"BC25" && header[6] <= 1 && header[7] <= 3, "invalid input manifest");
        let mut inputs = Self {
            machine: u16::from_le_bytes([header[4], header[5]]),
            dll: header[6] != 0,
            gc: header[7] & 1 != 0,
            incremental: header[7] & 2 != 0,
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
                b'G' | b'M' | b'N' => {
                    let eager = *data.split_off_first().context("missing input flags")?;
                    ensure!(eager <= 1, "invalid input flags");
                    let mut field = || {
                        data.split_off(..4)
                            .and_then(|s| s.try_into().ok())
                            .map(u32::from_le_bytes)
                            .context("truncated input record")
                    };
                    inputs.units.push(Unit {
                        ir: tag == b'G',
                        code_import: tag == b'M',
                        eager: eager != 0,
                        input: field()?,
                        offset: field()?,
                        size: field()?,
                        ..Unit::default()
                    });
                }
                b'D' | b'R' | b'W' | b'A' | b'I' => {
                    let end = data.iter().position(|&b| b == 0).context("unterminated symbol")?;
                    ensure!(end != 0, "empty input symbol");
                    let name = Name::from(&data[..end]);
                    data = &data[end + 1..];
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
}

impl Graph {
    pub fn new(inputs: &Inputs, legacy: bool) -> Result<Self> {
        let mut g = Self { legacy, selected: vec![false; inputs.units.len()], ..Self::default() };
        g.native(&inputs.command)?;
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
        for (i, unit) in inputs.units.iter().enumerate().filter(|(_, u)| !u.eager) {
            for name in &unit.defines {
                g.index.entry(name.clone()).or_insert(i);
            }
        }
        Ok(g)
    }

    pub fn select(&mut self, i: usize, unit: &Unit) -> Result<()> {
        self.selected[i] = true;
        self.defined.extend(unit.defines.iter().cloned());
        self.native(unit)
    }

    fn native(&mut self, unit: &Unit) -> Result<()> {
        for (name, search) in &unit.weak {
            self.weak_reference(name.clone(), *search, None);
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

    pub fn directives(&mut self, text: &[u8]) -> Result<()> {
        let mut quoted = false;
        let mut token = Vec::new();
        for ch in text.iter().copied().chain([0]) {
            if ch == b'"' {
                quoted = !quoted;
            } else if ch != 0 && (quoted || !ch.is_ascii_whitespace()) {
                token.push(ch);
            } else {
                if matches!(token.first(), Some(b'/' | b'-'))
                    && let Some(i) = token.iter().position(|&b| b == b':')
                {
                    let key = &token[1..i];
                    let value = &token[i + 1..];
                    if key.eq_ignore_ascii_case(b"alternatename") {
                        self.alternate(value)?;
                    } else if key.eq_ignore_ascii_case(b"include") {
                        self.reference(Name::from(value), true, true);
                    }
                }
                token.clear();
            }
        }
        Ok(())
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
                if policy.is_some_and(|p| p.target.is_some()) || self.alternates.contains_key(&name) {
                    self.pending.push_back(name);
                }
            }
            let name = self.pending.pop_front()?;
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
    /// default-library search. See bald-pe-msvc-ltcg::archive::promote.
    pub fn selection(&self, units: &[Unit]) -> Result<Vec<u8>> {
        let mut out = Vec::new();
        for &i in &self.forced {
            out.extend(units[i].input.to_le_bytes());
            out.extend(units[i].offset.to_le_bytes());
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
