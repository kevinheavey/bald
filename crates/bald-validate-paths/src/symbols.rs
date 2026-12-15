//! Input-side symbol requests. A wrap rewrites undefined references only,
//! before both archive selection and relocation checks. It never renames a definition.
use bald_validate_elf::{Elf, ReadError, ReadError::Unsupported, is_identifier};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Default, Debug, Eq, PartialEq)]
pub struct Rules {
    pub roots: Vec<Vec<u8>>,
    required: BTreeSet<Vec<u8>>,
    redirects: BTreeMap<Vec<u8>, Vec<u8>>,
    pub no_undefined: bool,
    pub dynamic_weak: Option<bool>,
    pub retpoline: bool,
}

impl Rules {
    pub fn force(&mut self, name: &str, require: bool) -> Result<(), String> {
        if !is_identifier(name.as_bytes()) {
            return Err(format!("unsupported forced symbol {name:?}"));
        }
        self.roots.push(name.as_bytes().to_vec());
        if require {
            self.required.insert(name.as_bytes().to_vec());
        }
        Ok(())
    }

    pub fn wrap(&mut self, name: &str) -> Result<(), String> {
        if !is_identifier(name.as_bytes()) || name.starts_with("__real_") || name.starts_with("__wrap_") {
            return Err(format!("unsupported wrapper name {name:?}"));
        }
        self.redirects.insert(name.as_bytes().to_vec(), format!("__wrap_{name}").into_bytes());
        self.redirects.insert(format!("__real_{name}").into_bytes(), name.as_bytes().to_vec());
        Ok(())
    }

    pub fn wrappers(&self) -> impl Iterator<Item = (&[u8], &[u8])> {
        self.redirects.iter().filter(|(key, _)| !key.starts_with(b"__real_")).map(|(a, b)| (a.as_slice(), b.as_slice()))
    }

    pub fn redirected<'a>(&'a self, name: &'a [u8]) -> &'a [u8] {
        self.redirects.get(name).map_or(name, Vec::as_slice)
    }

    pub fn standalone(&self, shared: bool, pie: bool, dsos: bool, partial: bool, retained: bool) -> Result<(), String> {
        let hosted = dsos && !partial && !retained;
        let base = Self { no_undefined: hosted && self.no_undefined, ..Self::default() };
        if *self == base || hosted && !shared && *self == (Self { retpoline: true, ..base }) {
            return Ok(());
        }
        if hosted
            && !shared
            && (self.roots.is_empty() != self.redirects.is_empty())
            && self.dynamic_weak.is_none()
            && !self.retpoline
        {
            return Ok(());
        }
        if partial
            || dsos
            || (shared || pie)
                && (!self.roots.is_empty()
                    || !self.redirects.is_empty()
                    || shared && self.dynamic_weak.is_some()
                    || self.retpoline)
            || retained && !self.redirects.is_empty()
        {
            return Err("symbol options outside the standalone link profile".into());
        }
        if self.roots.iter().any(|name| self.redirects.contains_key(name)) {
            return Err("forced reference to a wrapped symbol".into());
        }
        Ok(())
    }

    pub fn redirect<'a>(&'a self, objects: &mut [Elf<'a>], lld: bool, executable: bool) -> Result<(), ReadError> {
        if self.redirects.is_empty() && !(executable && lld) {
            return Ok(());
        }
        // LLD rewrites references through a definition without changing
        // that definition. Model each such use as a separate undefined
        // symbol so that GC and relocation checks resolve the wrapper.
        if lld && !self.redirects.is_empty() {
            for obj in objects.iter_mut() {
                let mut refs = BTreeMap::new();
                for r in &mut obj.relas {
                    let s = obj.symbols[r.symbol];
                    if s.bind != 0 && s.section != 0 && self.redirects.contains_key(s.name) {
                        if (s.bind, s.kind, s.vis) != (1, 2, 0) || s.name.starts_with(b"__real_") {
                            return Err(Unsupported("unsupported LLD reference to a wrapped definition".into()));
                        }
                        r.symbol = *refs.entry(r.symbol).or_insert_with(|| {
                            obj.symbols.push(bald_validate_elf::Symbol { section: 0, value: 0, size: 0, ..s });
                            obj.symbols.len() - 1
                        });
                    }
                }
            }
        }
        for sym in objects.iter_mut().flat_map(|o| &mut o.symbols) {
            if let Some(at) = sym.name.iter().position(|&b| b == b'@')
                && self.redirects.contains_key(&sym.name[..at])
            {
                return Err(Unsupported("versioned reference to a wrapped symbol".into()));
            }
            // Selection proved these default aliases have no versioned
            // demands or competing providers. LLD prints their plain names.
            if lld
                && executable
                && sym.section != 0
                && sym.bind == 1
                && let Some(at) = sym.name.windows(2).position(|p| p == b"@@")
            {
                sym.name = &sym.name[..at];
            }
            if sym.section == 0
                && let Some(name) = self.redirects.get(sym.name)
            {
                if sym.bind != 1 || sym.vis != 0 || sym.kind == 6 {
                    return Err(Unsupported("unsupported wrapped symbol binding".into()));
                }
                sym.name = name;
            }
        }
        Ok(())
    }

    /// Hosted links establish -z defs through client::providers::resolve:
    /// each live strong import needs a retained provider of the right
    /// version. An object-only check here would reject every such import.
    pub fn check_defined(&self, objects: &[Elf<'_>], hosted: bool) -> Result<(), ReadError> {
        if !self.no_undefined || hosted {
            return Ok(());
        }
        let defined: BTreeSet<_> =
            objects.iter().flat_map(|o| &o.symbols).filter(|s| s.section != 0 && s.bind != 0).map(|s| s.name).collect();
        for object in objects {
            for r in &object.relas {
                let sym = object.symbols.get(r.symbol).ok_or("missing input relocation symbol")?;
                if sym.section == 0 && sym.bind == 1 && !defined.contains(sym.name) {
                    return Err(Unsupported(format!(
                        "cannot establish --no-undefined for {:?}",
                        String::from_utf8_lossy(sym.name)
                    )));
                }
            }
        }
        Ok(())
    }

    pub fn live_roots(
        &self,
        objects: &[Elf<'_>],
        winners: impl Iterator<Item = (usize, usize)>,
    ) -> Result<Vec<(usize, usize)>, ReadError> {
        if self.roots.is_empty() {
            return Ok(Vec::new());
        }
        let mut pending: BTreeSet<_> = self.roots.iter().map(Vec::as_slice).collect();
        let mut live = Vec::new();
        for (file, row) in winners {
            let s = objects[file].symbols[row];
            if pending.remove(s.name) {
                if !objects[file].sections.get(s.section).is_some_and(|s| s.flags & 2 != 0) {
                    return Err(Unsupported("special forced definition".into()));
                }
                live.push((file, s.section));
            }
        }
        if let Some(name) = pending.iter().find(|&&n| self.required.contains(n)) {
            return Err(format!("missing required definition {:?}", String::from_utf8_lossy(name)).into());
        }
        if !pending.is_empty() {
            return Err(Unsupported("unresolved forced reference".into()));
        }
        Ok(live)
    }
}
