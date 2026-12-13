//! Reachability for a console image without exports, TLS or forced symbols.
use crate::{Id, Inputs, Target};
use anyhow::{Context, Result, ensure};
use std::collections::{BTreeMap, BTreeSet};

impl Inputs<'_> {
    /// LLD packs byte-aligned, narrow string COMDATs after ordinary
    /// read-only data. In reverse lexicographic order each shared suffix
    /// is adjacent to a longer string containing it.
    pub fn pool_strings(&mut self) -> Result<()> {
        let strings: BTreeSet<_> =
            self.definitions.iter().filter_map(|(k, &(id, _))| k.starts_with("??_C@_0").then_some(id)).collect();
        let mut pieces: Vec<_> = self.parts.iter_mut().filter(|p| strings.contains(&p.id)).collect();
        pieces.sort_by(|a, b| b.data.iter().rev().cmp(a.data.iter().rev()));
        let mut previous: &[u8] = &[];
        for p in pieces {
            ensure!(
                p.comdat
                    && p.name == ".rdata"
                    && p.fields.is_empty()
                    && p.alignment == 1
                    && p.data.last() == Some(&0)
                    && !p.data[..p.len - 1].contains(&0),
                "unsupported string COMDAT"
            );
            if !previous.ends_with(&p.data) {
                self.pool_size += p.len;
            }
            p.pooled = Some(self.pool_size - p.len);
            previous = &p.data;
        }
        Ok(())
    }

    pub fn optimize(&mut self, icf: bool) -> Result<(usize, usize)> {
        ensure!(!self.definitions.contains_key("_tls_used"), "TLS roots unsupported with --ref");
        let mut todo = vec![self.definitions.get("mainCRTStartup").context("missing entry")?.0];
        let mut children = BTreeMap::<Id, Vec<Id>>::new();
        let mut parts = BTreeMap::new();
        for p in &self.parts {
            parts.insert(p.id, p);
            if let Some(parent) = p.parent {
                children.entry(parent).or_default().push(p.id);
            } else if !p.comdat {
                todo.push(p.id);
            }
        }
        // Walk the COFF edges, including unwind records owned by COMDAT
        // leaders. Cycles alone never give a section a reason to survive.
        let mut live = BTreeSet::new();
        while let Some(id) = todo.pop() {
            if !live.insert(id) {
                continue;
            }
            let p = parts.get(&id).context("missing live contribution")?;
            todo.extend(children.get(&id).into_iter().flatten());
            for f in &p.fields {
                match f.target {
                    Target::Local(id, _) => todo.push(id),
                    Target::Global(name) => {
                        if let Some(&(id, _)) = self.definitions.get(name) {
                            todo.push(id);
                        }
                    }
                }
            }
        }
        for p in &self.parts {
            if let Some(parent) = p.parent {
                ensure!(live.contains(&p.id) == live.contains(&parent), "independent associative reference");
            }
        }
        let dead = self.parts.len() - live.len();
        self.parts.retain(|p| live.contains(&p.id));
        self.definitions.retain(|_, (id, _)| live.contains(id));
        if !icf {
            return Ok((dead, 0));
        }
        // Exact byte equality is sufficient only for standalone leaf code or unwind data
        // with no relocations or associated records. Never infer equivalence
        // from an output address, an instruction hash or a matching PDB.
        let mut classes = BTreeMap::new();
        let mut folded = BTreeMap::new();
        for p in &self.parts {
            if p.comdat
                && ((p.name == ".text" && p.parent.is_none()) || p.name == ".xdata")
                && p.fields.is_empty()
                && !children.contains_key(&p.id)
            {
                let first = *classes.entry((p.name, p.alignment, p.data.as_ref())).or_insert(p.id);
                if first != p.id {
                    folded.insert(p.id, first);
                }
            }
        }
        self.parts.retain(|p| !folded.contains_key(&p.id));
        for (id, _) in self.definitions.values_mut() {
            if let Some(&first) = folded.get(id) {
                *id = first;
            }
        }
        for f in self.parts.iter_mut().flat_map(|p| &mut p.fields) {
            if let Target::Local(id, _) = &mut f.target
                && let Some(&first) = folded.get(id)
            {
                *id = first;
            }
        }
        Ok((dead, folded.len()))
    }
}
