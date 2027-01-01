use super::{Contribution, Discovery, Forest, Node};
use anyhow::{Context, Result};
use bald_binary_read::endian::Endian;
use bald_failure::Failure;
use bald_output_gdb_units::Unit;
use bald_output_gdb_units::pubnames::{self, finish, header};
use gimli::DwTag;
use rustc_hash::FxHashMap;

/// GDB name-index kind; `Some(None)` is a known non-indexed DIE.
pub(super) fn kind(tag: DwTag) -> Option<Option<u8>> {
    Some(match tag {
        gimli::DW_TAG_array_type
        | gimli::DW_TAG_class_type
        | gimli::DW_TAG_enumeration_type
        | gimli::DW_TAG_pointer_type
        | gimli::DW_TAG_reference_type
        | gimli::DW_TAG_string_type
        | gimli::DW_TAG_structure_type
        | gimli::DW_TAG_subroutine_type
        | gimli::DW_TAG_typedef
        | gimli::DW_TAG_union_type
        | gimli::DW_TAG_ptr_to_member_type
        | gimli::DW_TAG_set_type
        | gimli::DW_TAG_subrange_type
        | gimli::DW_TAG_base_type
        | gimli::DW_TAG_const_type
        | gimli::DW_TAG_file_type
        | gimli::DW_TAG_packed_type
        | gimli::DW_TAG_thrown_type
        | gimli::DW_TAG_volatile_type
        | gimli::DW_TAG_restrict_type
        | gimli::DW_TAG_interface_type
        | gimli::DW_TAG_unspecified_type
        | gimli::DW_TAG_shared_type
        | gimli::DW_TAG_rvalue_reference_type
        | gimli::DW_TAG_coarray_type
        | gimli::DW_TAG_dynamic_type
        | gimli::DW_TAG_atomic_type
        | gimli::DW_TAG_immutable_type => Some(1),
        gimli::DW_TAG_variable | gimli::DW_TAG_member | gimli::DW_TAG_constant | gimli::DW_TAG_enumerator => Some(2),
        gimli::DW_TAG_subprogram | gimli::DW_TAG_entry_point => Some(3),
        // GDB treats namespaces as types, with global scope independent of
        // DW_AT_external. Modules use the other kind with the same visibility.
        gimli::DW_TAG_namespace => Some(1),
        gimli::DW_TAG_module => Some(4),
        gimli::DW_TAG_compile_unit
        | gimli::DW_TAG_formal_parameter
        | gimli::DW_TAG_label
        | gimli::DW_TAG_lexical_block
        | gimli::DW_TAG_unspecified_parameters
        | gimli::DW_TAG_inlined_subroutine
        | gimli::DW_TAG_variant
        | gimli::DW_TAG_variant_part
        | gimli::DW_TAG_template_type_parameter
        | gimli::DW_TAG_template_value_parameter
        | gimli::DW_TAG_call_site
        | gimli::DW_TAG_call_site_parameter => None,
        _ => return None,
    })
}

#[derive(Clone, Copy)]
struct Effective<'a> {
    name: Option<&'a [u8]>,
    linkage: Option<&'a [u8]>,
    parent: Option<usize>,
    external: bool,
}

/// Only allocate a full value for a DIE the resolver actually reaches.
/// A foreign origin can fall outside this CU, in either direction.
struct Cache<'a> {
    start: usize,
    // One-based indices into values. The zero sentinel wraps past the
    // end of the vector on lookup, so an untouched slot is a miss.
    slots: Vec<usize>,
    values: Vec<Effective<'a>>,
    foreign: FxHashMap<usize, Effective<'a>>,
}

impl<'a> Cache<'a> {
    fn new(start: usize, len: usize) -> Self {
        Self { start, slots: vec![0; len], values: Vec::new(), foreign: FxHashMap::default() }
    }

    fn get(&self, index: usize) -> Option<Effective<'a>> {
        match self.slots.get(index.wrapping_sub(self.start)) {
            Some(&slot) => self.values.get(slot.wrapping_sub(1)).copied(),
            None => self.foreign.get(&index).copied(),
        }
    }

    fn set(&mut self, index: usize, value: Effective<'a>) {
        if let Some(slot) = self.slots.get_mut(index.wrapping_sub(self.start)) {
            self.values.push(value);
            *slot = self.values.len();
        } else {
            self.foreign.insert(index, value);
        }
    }
}

struct Resolver<'nodes, 'data> {
    nodes: &'nodes Forest<'data>,
    // Most parents, scopes and origins stay inside the current CU. A
    // global reference can still point into any other batch.
    start: usize,
    local: &'nodes [Node<'data>],
    cache: Cache<'data>,
    origins: Vec<usize>,
}

impl<'nodes, 'data> Resolver<'nodes, 'data> {
    fn locate(&self, index: usize) -> (usize, &'nodes Node<'data>) {
        if let Some(node) = self.local.get(index.wrapping_sub(self.start)) {
            (self.start, node)
        } else {
            self.nodes.locate(index)
        }
    }

    fn get(&mut self, index: usize) -> Option<Effective<'data>> {
        if let Some(found) = self.cache.get(index) {
            return Some(found);
        }
        // Limit the depth of the proof for this supplement.
        if self.origins.len() == 128 || self.origins.contains(&index) {
            return None;
        }
        self.origins.push(index);
        let (start, node) = self.locate(index);
        let inherited = match node.has_origin.then_some(node.origin) {
            Some(origin) => Some(self.get(self.nodes.index_of(origin)?)?),
            None => None,
        };
        self.origins.pop();
        let effective = Effective {
            name: node
                .name
                .or(inherited.and_then(|value| value.name))
                .or_else(|| node.namespace.then_some(b"(anonymous namespace)".as_slice())),
            linkage: node.linkage.or(inherited.and_then(|value| value.linkage)),
            parent: inherited.map_or_else(|| node.parent.map(|local| start + (local.get() - 1)), |value| value.parent),
            external: node.external || inherited.is_some_and(|value| value.external),
        };
        self.cache.set(index, effective);
        Some(effective)
    }

    fn prefix(&mut self, parent: Option<usize>, chain: &mut Vec<usize>, name: &mut Vec<u8>) -> Result<(), Failure> {
        let Some(index) = parent else { return Ok(()) };
        if chain.len() == 128 || chain.contains(&index) || name.len() > 65_536 {
            return Err(Failure::Malformed);
        }
        chain.push(index);
        let value = self.get(index).ok_or(Failure::Malformed)?;
        self.prefix(value.parent, chain, name)?;
        if self.locate(index).1.scope
            && let Some(part) = value.name.filter(|name| !name.is_empty())
        {
            name.extend_from_slice(part);
            name.extend_from_slice(b"::");
        }
        chain.pop();
        Ok(())
    }
}

fn entry(output: &mut Vec<u8>, die: u64, flags: u8, name: &[u8], endian: Endian) {
    if !name.is_empty() {
        pubnames::entry(output, die, flags, name, endian);
    }
}

pub(super) fn encode(par: &bald_par::Par, nodes: &Forest<'_>, missing: &[Unit], endian: Endian) -> Result<Discovery> {
    // Each batch comes from the unit at the same index. Duplicate units
    // have already failed Forest's check for duplicate DIE offsets.
    // Retry serially if a cold per-unit cache hits the origin depth limit,
    // preserving the serial pass's acceptance and diagnostics.
    use rayon::prelude::*;
    let parallel: Option<Vec<Contribution>> =
        (par.iter(missing).enumerate()).map(|pair| encode_unit(nodes, pair, endian)).collect();
    if let Some(contributions) = parallel {
        return Ok(Discovery::Complete(contributions));
    }
    encode_serial(nodes, missing, endian)
}

/// One unit's contribution from its own DIEs, or `None` for the serial pass.
fn encode_unit(nodes: &Forest<'_>, (unit_index, unit): (usize, &Unit), endian: Endian) -> Option<Contribution> {
    let mut resolver = Resolver {
        nodes,
        start: nodes.starts[unit_index],
        local: &nodes.batches[unit_index],
        cache: Cache::new(nodes.starts[unit_index], nodes.batches[unit_index].len()),
        origins: Vec::new(),
    };
    let (mut scopes, mut qualified) = (Vec::new(), Vec::new());
    let mut contribution =
        Contribution { unit_offset: unit.offset, names: header(unit, endian), types: header(unit, endian), main: None };
    let start = nodes.starts[unit_index];
    for (local, node) in nodes.batches[unit_index].iter().enumerate() {
        let Some(kind) = node.kind else { continue };
        let value = resolver.get(start + local)?;
        let flags = kind << 4 | if value.external { 0 } else { 0x80 };
        let die = node.offset.checked_sub(unit.offset).filter(|&offset| offset != 0)?;
        if let Some(name) = value.name {
            qualified.clear();
            resolver.prefix(value.parent, &mut scopes, &mut qualified).ok()?;
            qualified.extend_from_slice(name);
            if node.main {
                contribution.main = Some(qualified.clone());
            }
            let output = if kind == 1 { &mut contribution.types } else { &mut contribution.names };
            entry(output, die, flags, &qualified, endian);
        }
        if let Some(linkage) = value.linkage {
            let output = if kind == 1 { &mut contribution.types } else { &mut contribution.names };
            entry(output, die, flags, linkage, endian)
        }
    }
    finish(&mut contribution.names, endian);
    finish(&mut contribution.types, endian);
    Some(contribution)
}

fn encode_serial(nodes: &Forest<'_>, missing: &[Unit], endian: Endian) -> Result<Discovery> {
    // Resolve only names that can enter the index and their referenced
    // ancestors/origins. Function-local graphs need no global analysis unless
    // an indexed DIE explicitly reaches them. Reuse traversal/name buffers.
    let mut resolver = Resolver { nodes, start: 0, local: &[], cache: Cache::new(0, nodes.len()), origins: Vec::new() };
    let mut scopes = Vec::new();
    let mut qualified = Vec::new();
    let mut contributions: Vec<_> = missing
        .iter()
        .map(|unit| Contribution {
            unit_offset: unit.offset,
            names: header(unit, endian),
            types: header(unit, endian),
            main: None,
        })
        .collect();
    for (unit, batch) in nodes.batches.iter().enumerate() {
        for (local, node) in batch.iter().enumerate() {
            let index = nodes.starts[unit] + local;
            let Some(kind) = node.kind else { continue };
            let Some(value) = resolver.get(index) else {
                return Ok(Discovery::Unsupported(format!(
                    "Rust DIE {:#x}: unresolved or cyclic name origin {:?}",
                    node.offset,
                    node.has_origin.then_some(node.origin)
                )));
            };
            let flags = kind << 4 | if value.external { 0 } else { 0x80 };
            let die = node
                .offset
                .checked_sub(missing[unit].offset)
                .filter(|&offset| offset != 0)
                .context("invalid Rust DIE offset")?;
            if let Some(name) = value.name {
                qualified.clear();
                if resolver.prefix(value.parent, &mut scopes, &mut qualified).is_err() {
                    return Ok(Discovery::Unsupported(format!(
                        "Rust DIE {:#x}: cyclic or over-budget scope",
                        node.offset
                    )));
                }
                qualified.extend_from_slice(name);
                if node.main {
                    contributions[unit].main = Some(qualified.clone());
                }
                let output = if kind == 1 { &mut contributions[unit].types } else { &mut contributions[unit].names };
                entry(output, die, flags, &qualified, endian);
                // Rust namespace members have only their qualified source name.
                // An unqualified `main` entry makes GDB select the C shim rather
                // than the Rust main when resolving `start`.
            }
            if let Some(linkage) = value.linkage {
                let output = if kind == 1 { &mut contributions[unit].types } else { &mut contributions[unit].names };
                entry(output, die, flags, linkage, endian)
            }
        }
    }
    for unit in &mut contributions {
        finish(&mut unit.names, endian);
        finish(&mut unit.types, endian);
    }
    Ok(Discovery::Complete(contributions))
}
