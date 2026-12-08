//! C++ names that GCC leaves out of `.debug_gnu_pubtypes`.
//!
//! GCC lists a type in its GNU pubtypes only when the type's parent is the
//! compilation unit or a namespace (`add_pubtype` in `dwarf2out.cc`), so a
//! class's nested types, and the enumerators of its nested enumerations,
//! never reach a `.gdb_index` built from them. GDB trusts a nonempty index,
//! so it then shows `Outer::Inner` as an incomplete type (Mold #1103; gold and
//! LLD share the omission). GDB's own index writer, which `gdb-add-index`
//! runs, walks the DIEs instead. This walks the same scopes of GCC-produced
//! C++ units and names the missing entries as that writer does:
//!
//! - classes, structures, unions and enumerations are global types;
//! - other named types (typedefs, `using` aliases) are static types;
//! - enumerators are global variables qualified by their enumeration's
//!   enclosing scope, also for `enum class` (GDB's historical index naming).
//!
//! Only entries with a class, structure or union in their scope are added:
//! GCC already lists those scoped by namespaces alone, and other producers
//! (Clang) qualify nested types themselves. Function-local types are not
//! global names and are never visited. A unit this cannot read contributes
//! nothing rather than failing the link: the additions only refine an index
//! that is already complete for GDB's purposes.

use anyhow::Result;
use bald_binary_read::endian::Endian;
use bald_output_gdb_units::{DebugSections, Unit, units};
use gimli::{
    AttributeSpecification, AttributeValue, DwTag, EndianSlice, EntriesRaw, RunTimeEndian, UnitOffset, UnitType,
};
use rayon::prelude::*;
use rustc_hash::FxHashMap;

#[cfg(test)]
mod tests;

/// The string sections DIE names can live in, and the line table a unit's
/// header is read with.
#[derive(Default)]
pub struct Strings<'a> {
    pub strings: &'a [u8],
    pub offsets: &'a [u8],
    pub line_strings: &'a [u8],
    pub lines: &'a [u8],
}

/// One synthetic GNU pubtypes unit (64-bit DWARF format) for a compilation
/// unit that has nested names to add.
pub struct Contribution {
    pub unit_offset: u64,
    pub types: Vec<u8>,
}

type Read<'a> = EndianSlice<'a, RunTimeEndian>;
type Dwarf<'a> = gimli::Dwarf<Read<'a>>;

/// The deepest scope nesting followed; real code nests a handful deep.
const MAX_DEPTH: usize = 64;

/// Nested names for every GCC C++ compilation unit that has any, in unit
/// order.
#[expect(clippy::wildcard_enum_match_arm)]
pub fn discover(sections: &DebugSections<'_>, strings: &Strings<'_>) -> Result<Vec<Contribution>> {
    if sections.info.is_empty() {
        return Ok(Vec::new());
    }
    let endian = match sections.endian {
        Endian::Little => RunTimeEndian::Little,
        Endian::Big => RunTimeEndian::Big,
    };
    let dwarf = gimli::Dwarf::load(|id| -> Result<Read<'_>> {
        let bytes = match id {
            gimli::SectionId::DebugInfo => sections.info,
            gimli::SectionId::DebugAbbrev => sections.abbrev,
            gimli::SectionId::DebugStr => strings.strings,
            gimli::SectionId::DebugStrOffsets => strings.offsets,
            gimli::SectionId::DebugLineStr => strings.line_strings,
            gimli::SectionId::DebugLine => strings.lines,
            gimli::SectionId::DebugAddr => sections.addr,
            _ => &[],
        };
        Ok(EndianSlice::new(bytes, endian))
    })?;
    let units = units(sections.info, false, sections.endian)?;
    Ok(units
        .par_iter()
        .with_max_len(1)
        .filter(|unit| unit.type_signature.is_none())
        .filter_map(|unit| unit_names(&dwarf, unit, sections.endian).ok().flatten())
        .collect())
}

/// What a DIE is to this walk.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Role {
    /// A namespace: a scope that is not itself named here.
    Namespace,
    /// A class, structure or union: a scope and a global type.
    Class,
    /// An enumeration: a global type whose enumerators take its scope.
    Enumeration,
    /// Another named type, which GDB indexes as static.
    StaticType,
    Enumerator,
}

fn role(tag: DwTag) -> Option<Role> {
    Some(match tag {
        gimli::DW_TAG_namespace => Role::Namespace,
        gimli::DW_TAG_class_type
        | gimli::DW_TAG_structure_type
        | gimli::DW_TAG_union_type
        | gimli::DW_TAG_interface_type => Role::Class,
        gimli::DW_TAG_enumeration_type => Role::Enumeration,
        gimli::DW_TAG_typedef
        | gimli::DW_TAG_base_type
        | gimli::DW_TAG_subrange_type
        | gimli::DW_TAG_unspecified_type => Role::StaticType,
        gimli::DW_TAG_enumerator => Role::Enumerator,
        _ => return None,
    })
}

#[derive(Clone, Copy)]
enum Spec {
    None,
    Local(UnitOffset),
    /// A reference outside this unit: not followed, so not named.
    Foreign,
}

struct Node<'a> {
    offset: UnitOffset,
    /// `None` only for the unit's root DIE.
    role: Option<Role>,
    parent: Option<usize>,
    name: Option<&'a [u8]>,
    spec: Spec,
    declaration: bool,
}

fn is_cplus_plus(language: gimli::DwLang) -> bool {
    matches!(
        language,
        gimli::DW_LANG_C_plus_plus
            | gimli::DW_LANG_C_plus_plus_03
            | gimli::DW_LANG_C_plus_plus_11
            | gimli::DW_LANG_C_plus_plus_14
            | gimli::DW_LANG_ObjC_plus_plus
    )
}

fn unit_names(dwarf: &Dwarf<'_>, requested: &Unit, endian: Endian) -> Result<Option<Contribution>> {
    let header = dwarf.unit_header(gimli::DebugInfoOffset(usize::try_from(requested.offset)?))?;
    if header.type_() != UnitType::Compilation || !(2..=5).contains(&header.version()) {
        return Ok(None);
    }
    let unit = dwarf.unit(header)?;
    if unit.dwo_id.is_some() {
        return Ok(None);
    }
    let mut tree = unit.entries_tree(None)?;
    let root = tree.root()?;
    let entry = root.entry();
    let language = entry.attr_value(gimli::DW_AT_language);
    let producer = match entry.attr_value(gimli::DW_AT_producer) {
        Some(value) => dwarf.attr_string(&unit, value)?.slice(),
        None => &[],
    };
    if entry.tag() != gimli::DW_TAG_compile_unit
        || !matches!(language, Some(AttributeValue::Language(language)) if is_cplus_plus(language))
        || !producer.starts_with(b"GNU ")
    {
        return Ok(None);
    }
    let mut nodes = vec![Node {
        offset: entry.offset(),
        role: None,
        parent: None,
        name: None,
        spec: Spec::None,
        declaration: false,
    }];
    let mut offsets = FxHashMap::default();
    let root_offset = entry.offset();
    drop(tree);
    collect(dwarf, &unit, root_offset, (&mut nodes, &mut offsets))?;
    let mut types = header_bytes(requested, endian);
    let start = types.len();
    let mut resolver = Resolver { nodes: &nodes, offsets: &offsets, states: Vec::new() };
    resolver.states.resize_with(nodes.len(), || State::Unknown);
    let mut qualified = Vec::new();
    for (index, node) in nodes.iter().enumerate().skip(1) {
        let flags = match node.role {
            Some(Role::Class | Role::Enumeration) => 0x10,
            Some(Role::StaticType) => 0x90,
            Some(Role::Enumerator) => 0x20,
            Some(Role::Namespace) | None => continue,
        };
        if node.declaration {
            continue;
        }
        let resolved = if node.role == Some(Role::Enumerator) {
            node.parent.map(|parent| (node.name, parent))
        } else {
            resolver.resolve(index)
        };
        let Some((Some(name), parent)) = resolved else { continue };
        if name.is_empty() || !resolver.scope(parent, 0) {
            continue;
        }
        let State::Done { prefix, class: true } = &resolver.states[parent] else { continue };
        qualified.clear();
        qualified.extend_from_slice(prefix);
        qualified.extend_from_slice(name);
        entry_bytes(&mut types, node.offset.0 as u64, flags, &qualified, endian);
    }
    if types.len() == start {
        return Ok(None);
    }
    finish(&mut types, endian);
    Ok(Some(Contribution { unit_offset: requested.offset, types }))
}

/// Record the DIEs of the scopes below the unit's root that can be named or
/// can name others, without descending into functions or other non-scopes.
///
/// A raw scan: a DIE the walk has no use for costs its abbreviation and,
/// when it has children, its `DW_AT_sibling`; everything else in it is
/// skipped undecoded. Most DIEs below a scope are members, methods and
/// template parameters, so decoding them all dominated the walk.
#[expect(clippy::wildcard_enum_match_arm)]
fn collect<'a>(
    dwarf: &Dwarf<'a>,
    unit: &gimli::Unit<Read<'a>>,
    root: UnitOffset,
    (nodes, offsets): (&mut Vec<Node<'a>>, &mut FxHashMap<UnitOffset, usize>),
) -> Result<()> {
    let mut raw = unit.entries_raw(Some(root))?;
    let Some(abbrev) = raw.read_abbreviation()? else { return Ok(()) };
    raw.skip_attributes(abbrev.attributes())?;
    if !abbrev.has_children() {
        return Ok(());
    }
    // `scopes[d - 1]` is the node whose children are read at depth `d`. A
    // re-opened cursor counts depth from zero again: `base` restores it.
    let mut scopes = vec![0usize];
    let mut base = 0isize;
    while !raw.is_empty() {
        let depth = base + raw.next_depth();
        let offset = raw.next_offset();
        let Some(abbrev) = raw.read_abbreviation()? else {
            if depth <= 1 {
                break;
            }
            continue;
        };
        let Ok(level) = usize::try_from(depth) else { break };
        if level == 0 || level > scopes.len() {
            break;
        }
        scopes.truncate(level);
        let parent = scopes[level - 1];
        let specs = abbrev.attributes();
        let mut sibling = None;
        let Some(role) = role(abbrev.tag()) else {
            if abbrev.has_children() {
                sibling = read_sibling(&mut raw, specs)?;
                skip_children(unit, &mut raw, &mut base, depth, sibling)?;
            } else {
                raw.skip_attributes(specs)?;
            }
            continue;
        };
        let mut node =
            Node { offset, role: Some(role), parent: Some(parent), name: None, spec: Spec::None, declaration: false };
        for spec in specs {
            match spec.name() {
                gimli::DW_AT_name => {
                    node.name = Some(dwarf.attr_string(unit, raw.read_attribute(*spec)?.value())?.slice());
                }
                gimli::DW_AT_declaration => {
                    node.declaration |= raw.read_attribute(*spec)?.value() == AttributeValue::Flag(true);
                }
                // A type-unit stub: the type unit holds the definition.
                gimli::DW_AT_signature => {
                    raw.skip_attributes(std::slice::from_ref(spec))?;
                    node.declaration = true;
                }
                gimli::DW_AT_specification => {
                    node.spec = match raw.read_attribute(*spec)?.value() {
                        AttributeValue::UnitRef(offset) => Spec::Local(offset),
                        _ => Spec::Foreign,
                    }
                }
                gimli::DW_AT_sibling => {
                    if let AttributeValue::UnitRef(offset) = raw.read_attribute(*spec)?.value() {
                        sibling = Some(offset);
                    }
                }
                _ => raw.skip_attributes(std::slice::from_ref(spec))?,
            }
        }
        let index = nodes.len();
        offsets.insert(node.offset, index);
        nodes.push(node);
        if abbrev.has_children() {
            if matches!(role, Role::Namespace | Role::Class | Role::Enumeration) && level <= MAX_DEPTH {
                scopes.push(index);
            } else {
                skip_children(unit, &mut raw, &mut base, depth, sibling)?;
            }
        }
    }
    Ok(())
}

/// Read a DIE's attributes, keeping only its `DW_AT_sibling`.
#[expect(clippy::wildcard_enum_match_arm)]
fn read_sibling(raw: &mut EntriesRaw<'_, Read<'_>>, specs: &[AttributeSpecification]) -> Result<Option<UnitOffset>> {
    let Some(at) = specs.iter().position(|spec| spec.name() == gimli::DW_AT_sibling) else {
        raw.skip_attributes(specs)?;
        return Ok(None);
    };
    raw.skip_attributes(&specs[..at])?;
    let sibling = match raw.read_attribute(specs[at])?.value() {
        AttributeValue::UnitRef(offset) => Some(offset),
        _ => None,
    };
    raw.skip_attributes(&specs[at + 1..])?;
    Ok(sibling)
}

/// Move past the children of the DIE just read at `depth`: to its sibling
/// when it names one ahead, else by reading through them.
fn skip_children<'a, 'u>(
    unit: &'u gimli::Unit<Read<'a>>,
    raw: &mut EntriesRaw<'u, Read<'a>>,
    base: &mut isize,
    depth: isize,
    sibling: Option<UnitOffset>,
) -> Result<()> {
    if let Some(sibling) = sibling
        && sibling.0 > raw.next_offset().0
    {
        *raw = unit.entries_raw(Some(sibling))?;
        *base = depth;
        return Ok(());
    }
    while !raw.is_empty() {
        let next = *base + raw.next_depth();
        match raw.read_abbreviation()? {
            // The null entry closing this DIE's children.
            None if next == depth + 1 => return Ok(()),
            None => {}
            Some(abbrev) => raw.skip_attributes(abbrev.attributes())?,
        }
    }
    Ok(())
}

enum State {
    Unknown,
    Visiting,
    Failed,
    /// The qualifier for the DIE's members, and whether a class, structure
    /// or union is part of it.
    Done {
        prefix: Vec<u8>,
        class: bool,
    },
}

struct Resolver<'n, 'a> {
    nodes: &'n [Node<'a>],
    offsets: &'n FxHashMap<UnitOffset, usize>,
    states: Vec<State>,
}

impl<'a> Resolver<'_, 'a> {
    /// A DIE's name and its parent after following `DW_AT_specification`: an
    /// out-of-line definition (`struct Outer::Later {}`) lives where its
    /// declaration does.
    fn resolve(&self, index: usize) -> Option<(Option<&'a [u8]>, usize)> {
        let mut at = index;
        let mut name = None;
        for _ in 0..16 {
            let node = &self.nodes[at];
            name = name.or(node.name);
            match node.spec {
                Spec::None => return Some((name, node.parent?)),
                Spec::Local(offset) => at = *self.offsets.get(&offset)?,
                Spec::Foreign => return None,
            }
        }
        None
    }

    /// Whether `index` names its members; the result is in `states`.
    fn scope(&mut self, index: usize, depth: usize) -> bool {
        match self.states[index] {
            State::Done { .. } => return true,
            State::Visiting | State::Failed => return false,
            State::Unknown => {}
        }
        self.states[index] = State::Visiting;
        self.states[index] = match self.compute(index, depth) {
            Some((prefix, class)) => State::Done { prefix, class },
            None => State::Failed,
        };
        matches!(self.states[index], State::Done { .. })
    }

    fn compute(&mut self, index: usize, depth: usize) -> Option<(Vec<u8>, bool)> {
        let role = self.nodes[index].role;
        let Some(role) = role else { return Some((Vec::new(), false)) };
        if depth > 4 * MAX_DEPTH {
            return None;
        }
        let (name, parent) = self.resolve(index)?;
        if !self.scope(parent, depth + 1) {
            return None;
        }
        let State::Done { prefix, class } = &self.states[parent] else { return None };
        let name = name.filter(|name| !name.is_empty());
        let (name, class) = match role {
            // Enumerators are named in the enumeration's enclosing scope.
            Role::Enumeration => return Some((prefix.clone(), *class)),
            Role::Namespace => (name.unwrap_or(b"(anonymous namespace)"), *class),
            Role::Class => (name?, true),
            Role::StaticType | Role::Enumerator => return None,
        };
        let mut qualified = Vec::with_capacity(prefix.len() + name.len() + 2);
        qualified.extend_from_slice(prefix);
        qualified.extend_from_slice(name);
        qualified.extend_from_slice(b"::");
        Some((qualified, class))
    }
}

fn word(output: &mut Vec<u8>, value: u64, size: usize, endian: Endian) {
    match endian {
        Endian::Little => output.extend_from_slice(&value.to_le_bytes()[..size]),
        Endian::Big => output.extend_from_slice(&value.to_be_bytes()[8 - size..]),
    }
}

fn header_bytes(unit: &Unit, endian: Endian) -> Vec<u8> {
    let mut output = Vec::new();
    word(&mut output, u64::from(u32::MAX), 4, endian);
    word(&mut output, 0, 8, endian);
    word(&mut output, 2, 2, endian);
    word(&mut output, unit.offset, 8, endian);
    word(&mut output, unit.length, 8, endian);
    output
}

fn entry_bytes(output: &mut Vec<u8>, die: u64, flags: u8, name: &[u8], endian: Endian) {
    word(output, die, 8, endian);
    output.push(flags);
    output.extend_from_slice(name);
    output.push(0);
}

fn finish(output: &mut Vec<u8>, endian: Endian) {
    word(output, 0, 8, endian);
    let length = (output.len() - 12) as u64;
    let encoded = match endian {
        Endian::Little => length.to_le_bytes(),
        Endian::Big => length.to_be_bytes(),
    };
    output[4..12].copy_from_slice(&encoded);
}
