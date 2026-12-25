//! The versions that the output defines, and their numbers.
use bald_elf_hash::elf_hash;
use bald_elf_types::{VER_FLG_BASE, VER_NDX_GLOBAL, VERSYM_HIDDEN};
use bald_layout_types::VerDef;
use rustc_hash::FxHashMap;

use crate::base::append_string;
use crate::needs::Name;

/// The record with number `n` is at `n - 1`: the first one is that of the file.
pub(crate) struct Own<N> {
    pub(crate) records: Vec<VerDef>,
    numbers: FxHashMap<N, u16>,
}

impl<N: Name> Own<N> {
    pub(crate) fn new() -> Self {
        Self { records: Vec::new(), numbers: FxHashMap::default() }
    }

    /// The record of the file, before any other.
    pub(crate) fn define_file(&mut self, dynstr: &mut Vec<u8>, name: &[u8]) {
        self.push(dynstr, name, VER_FLG_BASE);
    }

    fn push(&mut self, dynstr: &mut Vec<u8>, name: &[u8], flags: u16) -> u16 {
        let ndx = self.records.len() as u16 + 1;
        self.records.push(VerDef {
            ndx,
            flags,
            name_off: append_string(dynstr, name),
            hash: elf_hash(name),
            parent_name_offsets: Vec::new(),
        });
        ndx
    }

    /// If a name comes twice, the last one counts.
    fn define(&mut self, dynstr: &mut Vec<u8>, name: N) -> u16 {
        let ndx = self.push(dynstr, name.as_ref(), 0);
        self.numbers.insert(name, ndx);
        ndx
    }

    pub(crate) fn define_all(&mut self, dynstr: &mut Vec<u8>, names: &[N]) {
        for &name in names {
            self.define(dynstr, name);
        }
    }

    /// The number of each node of a version script. GNU ld gives an anonymous node's globals the
    /// --default-symver version (always node 0), if any.
    pub(crate) fn define_nodes(
        &mut self,
        dynstr: &mut Vec<u8>,
        names: impl Iterator<Item = Option<N>>,
        default: Option<usize>,
    ) -> Vec<u16> {
        let mut nodes = Vec::new();
        for name in names {
            let number = match name {
                Some(name) => self.define(dynstr, name),
                None => node_number(&nodes, default),
            };
            nodes.push(number);
        }
        nodes
    }

    pub(crate) fn is_defined(&self, name: N) -> bool {
        self.numbers.contains_key(&name)
    }

    /// Of a version other than the file's.
    pub(crate) fn describe(&mut self, number: u16, flags: u16, parents: impl Iterator<Item = N>) {
        let mut offsets = Vec::new();
        for parent in parents {
            if let Some(&number) = self.numbers.get(&parent) {
                offsets.push(self.records[number as usize - 1].name_off);
            }
        }
        let record = &mut self.records[number as usize - 1];
        record.flags = flags;
        record.parent_name_offsets = offsets;
    }

    /// The number for a symbol that `.symver` gives this version, if that decides it. `foo@` has the version of the file,
    /// hidden from lookups without a version.
    pub(crate) fn explicit(&self, name: N, default: bool) -> Option<u16> {
        if !name.as_ref().is_empty() {
            return self.bound(name, default);
        }
        if default { None } else { Some(VER_NDX_GLOBAL | VERSYM_HIDDEN) }
    }

    /// The number for a symbol with this version. A single `@` hides it from lookups without a version.
    fn bound(&self, name: N, default: bool) -> Option<u16> {
        let &number = self.numbers.get(&name)?;
        Some(if default { number } else { number | VERSYM_HIDDEN })
    }
}

/// The number of a node, or that of the file.
pub(crate) fn node_number(nodes: &[u16], node: Option<usize>) -> u16 {
    if let Some(node) = node
        && let Some(&number) = nodes.get(node)
    {
        return number;
    }
    VER_NDX_GLOBAL
}
