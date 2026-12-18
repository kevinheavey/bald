//! Check proposed folding of code and read-only objects in x86-64 ELF images.
//! Discover candidate classes from the emitted symbol addresses. A fold
//! must satisfy every check, but no particular pair is required to fold.
//!
//! The caller checks all ordinary placements, loaded bytes, every input
//! relocation at its returned location, and the complete symbol table.
#![forbid(unsafe_code)]

mod data;
mod relation;
mod significance;
mod stripped;

use bald_validate_bindings::{Bindings, Error as BindingError, gc::Discarded};
use bald_validate_elf::{
    Elf, ReadError as Error,
    ReadError::{Malformed as Bad, Unsupported},
    Section,
};
use bald_validate_invocation::Icf;
use bald_validate_placement::{
    Location,
    ordinary::{code_alignment_padding, reserved_size},
};
use bald_validate_section_family::{family, special_text_rank};
use std::collections::BTreeMap;

type Input = (usize, usize);
type Locations = BTreeMap<Input, Location>;

#[derive(Default, Debug)]
pub struct ResultMap {
    pub locations: Locations,
    data_outputs: BTreeMap<usize, &'static [u8]>,
    /// GNU omits the local symbols of folded nonrepresentatives.
    /// The fields and global symbols of these members still count.
    pub folded: Discarded,
    pub raised: BTreeMap<Input, u64>,
}

fn resolved(
    objects: &[Elf<'_>],
    bindings: &Bindings<'_>,
    file: usize,
    row: usize,
) -> Result<Option<(Input, u64)>, Error> {
    let s = *objects[file].symbols.get(row).ok_or("invalid input symbol index")?;
    let def = bindings.target(file, row, s).map_err(|e| match e {
        BindingError::Unsupported(s) => Unsupported(s),
        BindingError::Contradiction(s) => Bad(s),
    })?;
    Ok(def.map(|(owner, id)| {
        let d = objects[owner].symbols[id];
        ((owner, d.section), d.value)
    }))
}

/// Outside folding mode, validate the table before treating it as
/// inert metadata. This does not allow any storage sharing.
pub fn check_addrsig(obj: &Elf<'_>) -> Result<(), Error> {
    significance::significant(obj, false).map(|_| ())
}

pub fn code(s: &Section<'_>) -> bool {
    s.flags & 2 != 0 && (family(s.name) == Some(b".text") || special_text_rank(s.name).is_some())
}

#[derive(Default)]
struct Class {
    size: u64,
    align: u64,
    retained: bool,
    members: Vec<Input>,
}

fn check_layout(
    output: &Section<'_>,
    classes: &BTreeMap<u64, Class>,
    mut empty: BTreeMap<u64, usize>,
    reserved: bool,
) -> Result<(), Error> {
    let mut cursor = 0;
    for (&address, class) in classes {
        let start = address - output.addr;
        let aligned = |&align: &u64| (output.addr + cursor).checked_next_multiple_of(align) == Some(address);
        if cursor > start {
            return Err(Bad("partially overlapping function classes".into()));
        }
        // Empty .text inputs may be discarded, or contribute alignment
        // once apiece. Consume a matching input for each extra gap.
        if !aligned(&class.align) {
            let count = empty
                .iter_mut()
                .find(|(align, n)| **n != 0 && aligned(align))
                .ok_or("unexplained gap between function classes")?
                .1;
            *count -= 1;
        }
        if !code_alignment_padding(&output.data[cursor as usize..start as usize]) {
            return Err(Bad("invalid padding between function classes".into()));
        }
        cursor = start + class.size;
        if reserved {
            // One slot per emitted body, regardless of the number of
            // aliases. Padding belongs to that slot even for the last body.
            let size = reserved_size(class.size).map_err(|_| Unsupported("fold reservation overflow".into()))?;
            let end = start.checked_add(size).filter(|&n| n <= output.size).ok_or("truncated fold slot")?;
            if !code_alignment_padding(&output.data[cursor as usize..end as usize]) {
                return Err(Bad("invalid fold slot padding".into()));
            }
            cursor = end;
        }
    }
    if cursor != output.size {
        return Err(Bad("unowned trailing code after function classes".into()));
    }
    Ok(())
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Layout {
    Packed,
    /// A reduced --emit-relocs symbol table cannot stand in for full anchors.
    Stripped,
    Reserved,
    /// Caller must check each representative with locate_accounted,
    /// including all gaps, old forwarding jumps and extension bytes.
    Replaced,
    /// Only shared whole functions use symbol proposals. The caller
    /// reconstructs the packed layout of all remaining CRT contributions.
    Crt,
    /// Also check private read-only objects and references to frozen DSOs.
    Hosted,
}

impl Layout {
    pub fn new(reserved: bool, replaced: bool, stripped: bool) -> Self {
        if replaced {
            Self::Replaced
        } else if reserved {
            Self::Reserved
        } else if stripped {
            Self::Stripped
        } else {
            Self::Packed
        }
    }
}

impl ResultMap {
    pub fn representatives(&self) -> impl Iterator<Item = (Input, &'static [u8])> {
        self.locations
            .iter()
            .filter(|(id, _)| !self.folded.contains(id))
            .map(|(&id, loc)| (id, self.data_outputs.get(&loc.output).copied().unwrap_or(b".text")))
    }

    pub fn check_placements(&self, locations: &Locations) -> Result<(), Error> {
        for (id, _) in self.representatives() {
            if locations.get(&id) != self.locations.get(&id) {
                return Err(Bad("fold representative changed placement".into()));
            }
        }
        Ok(())
    }
}

pub fn locate(
    objects: &[Elf<'_>],
    image: &Elf<'_>,
    bindings: &Bindings<'_>,
    dead: &Discarded,
    mode: Icf,
    keep_unique: &[&[u8]],
    layout: Layout,
) -> Result<ResultMap, Error> {
    let ordinary = matches!(layout, Layout::Crt | Layout::Hosted);
    // The ordinary placement check requires a live retained input for
    // any propagated output flag.
    let retain = if layout == Layout::Hosted { bald_validate_bindings::gc::RETAIN } else { 0 };
    let mut text = image.sections.iter().enumerate().filter(|(_, s)| s.flags & 2 != 0 && s.name == b".text");
    let (output, dest) = text.next().ok_or("missing .text")?;
    if text.next().is_some()
        || dest.kind != 1
        || dest.flags & !retain != 6
        || dest.size != dest.data.len() as u64
        || dest.addr.checked_add(dest.size).is_none()
    {
        return Err(Bad("invalid .text section".into()));
    }
    let mut symbols = BTreeMap::new();
    for s in image.symbols.iter().filter(|s| s.bind != 0) {
        if symbols.insert(s.name, s).is_some() {
            return Err(Bad("duplicate output symbol".into()));
        }
    }
    // A hosted version script can also localize a visible definition.
    // Distinct translation units can use the same local name. Index
    // proposals by function extent and LLD visibility as well.
    let key = |name, size, hidden| (name, size, layout == Layout::Hosted && hidden);
    let mut localized: BTreeMap<_, &bald_validate_elf::Symbol<'_>> = BTreeMap::new();
    let mut ambiguous = std::collections::BTreeSet::new();
    let mut repeated = BTreeMap::new();
    if ordinary || image.kind == 3 && image.entry == 0 {
        for s in image.symbols.iter().filter(|s| s.bind == 0 && s.kind == 2 && s.section == output) {
            let k = key(s.name, s.size, s.vis == 2);
            if let Some(candidate) = localized.get_mut(&k) {
                if layout == Layout::Hosted && !k.2 && !bindings.defines(s.name) {
                    repeated.entry(k).or_insert_with(|| std::collections::VecDeque::from([*candidate])).push_back(s);
                }
                if candidate.value != s.value {
                    ambiguous.insert(k);
                }
            } else {
                localized.insert(k, s);
            }
        }
    }
    if ordinary && image.symbols.is_empty() {
        return Err(Unsupported("packed folding requires a named image".into()));
    }
    let inferred = if layout == Layout::Stripped || image.symbols.is_empty() {
        Some(stripped::discover(objects, image, bindings, dest)?)
    } else {
        None
    };
    let mut classes = BTreeMap::<u64, Class>::new();
    let mut empty = BTreeMap::new();
    let mut locations = Locations::new();
    for (file, obj) in objects.iter().enumerate() {
        let mut anchors = BTreeMap::new();
        for (row, &s) in obj.symbols.iter().enumerate() {
            // For standalone folding, a winning label at the section start also
            // proposes a PC. The section supplies the extent, even for sizeless labels.
            let label = !ordinary && matches!(s.kind, 0 | 2) && s.size == 0;
            if s.bind != 0
                && (s.kind == 2 || label)
                && s.value == 0
                && s.section != 0
                && !dead.contains(&(file, s.section))
                && obj.sections.get(s.section).is_some_and(|t| (label || t.size == s.size) && code(t))
                && resolved(objects, bindings, file, row)? == Some(((file, s.section), 0))
            {
                anchors.entry(s.section).or_insert(s);
            }
        }
        // A weak alias may lose to a CRT fragment while its local
        // function still owns the shared body. Only propose a location
        // for a local output symbol with the full function extent.
        let mut proposed = BTreeMap::new();
        if ordinary {
            for &s in &obj.symbols {
                if (s.bind, s.kind, s.value) == (0, 2, 0)
                    && !s.name.is_empty()
                    && obj.sections.get(s.section).is_some_and(|t| t.size == s.size && code(t))
                    && !dead.contains(&(file, s.section))
                {
                    let k = key(s.name, s.size, false);
                    // For file-local rows without a competing global, try
                    // their symbol-table occurrence order. This proposes
                    // only addresses. Each folded pair, its fields, all
                    // representative placements and the full local symbol
                    // multiset are still checked independently.
                    let candidate = if ambiguous.contains(&k) {
                        repeated.get_mut(&k).and_then(|rows| rows.pop_front())
                    } else {
                        localized.get(&k).copied()
                    };
                    if let Some(out) = candidate
                        && let std::collections::btree_map::Entry::Vacant(entry) = anchors.entry(s.section)
                    {
                        entry.insert(s);
                        proposed.insert(s.section, out);
                    }
                }
            }
        }
        for (idx, s) in obj.sections.iter().enumerate().filter(|(_, s)| code(s)) {
            let id = (file, idx);
            if dead.contains(&id) {
                continue;
            }
            // COMDAT selection and the GC walk already established the live members.
            let align = s.align.max(1);
            if s.flags & !(0x200 | retain) != 6
                || s.kind != 1
                || !align.is_power_of_two()
                || s.size != s.data.len() as u64
            {
                return Err(Unsupported(format!(
                    "nonordinary code in folding profile at {id:?}, flags {:#x}",
                    s.flags
                )));
            }
            if s.size == 0 {
                *empty.entry(align).or_default() += 1;
                continue;
            }
            if ordinary && !anchors.contains_key(&idx) {
                continue;
            }
            let anchor =
                anchors.get(&idx).ok_or_else(|| Unsupported(format!("input {id:?}: expected section-start anchor")))?;
            let name = anchor.name;
            let (output, address) = if let Some(proposals) = &inferred {
                let pc = *proposals
                    .get(&id)
                    .ok_or_else(|| Unsupported(format!("input {id:?}: no stripped code witness")))?;
                (output, pc)
            } else {
                let candidate = if anchor.bind == 0 {
                    proposed.get(&idx)
                } else if let Some(global) = symbols.get(name) {
                    Some(global)
                } else {
                    let k = key(name, anchor.size, bindings.hidden_winner(name));
                    if ambiguous.contains(&k) {
                        return Err(Unsupported(format!("ambiguous ICF anchor {:?}", String::from_utf8_lossy(name))));
                    }
                    localized.get(&k).filter(|_| anchor.vis == 2 || layout == Layout::Hosted)
                };
                candidate
                    .map(|s| (s.section, s.value))
                    .ok_or_else(|| Bad(format!("missing ICF anchor {:?}", String::from_utf8_lossy(name))))?
            };
            let dest = image
                .sections
                .get(output)
                .filter(|s| {
                    (s.name == b".text" || matches!(layout, Layout::Replaced | Layout::Crt) && s.name == b".bald.text")
                        && s.kind == 1
                        && s.flags & !retain == 6
                        && s.size == s.data.len() as u64
                })
                .ok_or("invalid ICF output section")?;
            let offset = address.wrapping_sub(dest.addr);
            if offset > dest.size || s.size > dest.size - offset || !address.is_multiple_of(align) {
                return Err(Bad(format!("invalid ICF placement for {id:?}")));
            }
            let class = classes.entry(address).or_default();
            if class.size != 0 && class.size != s.size {
                return Err(Bad("function class has unequal sizes".into()));
            }
            // SHF_GNU_RETAIN roots its owner independently of references.
            // The LLD fold relation keeps that distinction after GC.
            let retained = s.flags & retain != 0;
            if class.size != 0 && class.retained != retained {
                return Err(Bad("function class mixes retained and unretained members".into()));
            }
            class.retained = retained;
            class.size = s.size;
            class.align = class.align.max(align);
            class.members.push(id);
            locations.insert(id, Location { output, address });
        }
    }
    if layout == Layout::Hosted && mode == Icf::All {
        data::propose(objects, image, bindings, dead, &mut classes, &mut locations)?;
    }
    let pins = significance::pins(objects, bindings, dead, mode, keep_unique, image, &locations)?;
    if ordinary {
        // Singletons may use CRT-specific fields. Ordinary placement and
        // relocation checks own them, including code with no function name.
        locations.retain(|_, loc| classes[&loc.address].members.len() > 1);
    }
    let fields = relation::fields(objects, bindings, &locations, layout == Layout::Hosted)?;
    let mut folded = Discarded::new();
    let mut raised = BTreeMap::new();
    for class in classes.values().filter(|c| c.members.len() > 1) {
        pins.check(&class.members, objects, locations[&class.members[0]].address)?;
        relation::check(objects, &fields, &class.members)?;
        // Hosted LLD keeps the first member and raises its alignment.
        if layout == Layout::Hosted {
            let (f, i) = class.members[0];
            if objects[f].sections[i].align < class.align {
                raised.insert((f, i), class.align);
            }
            folded.extend(&class.members[1..]);
            continue;
        }
        let leader = class.members.iter().find(|&&(f, i)| objects[f].sections[i].align.max(1) == class.align);
        folded.extend(class.members.iter().filter(|&m| Some(m) != leader).copied());
    }
    if !ordinary && layout != Layout::Replaced {
        check_layout(dest, &classes, empty, layout == Layout::Reserved)?;
    }
    let data_outputs = image.sections.iter().enumerate().filter_map(|(i, s)| Some((i, family(s.name)?))).collect();
    Ok(ResultMap { folded, locations, data_outputs, raised })
}

/// Map displacement offsets to direct call/jump targets in the linked
/// contribution. Require matching instructions decoded from the function
/// start in both the original and the relocated bytes.
pub fn direct_targets(base: u64, before: &[u8], after: &[u8]) -> BTreeMap<u64, u64> {
    significance::branches(before)
        .intersection(&significance::branches(after))
        .filter_map(|&offset| {
            let i = usize::try_from(offset).ok()?;
            if before[i - 1] != after[i - 1] {
                return None;
            }
            let disp = i32::from_le_bytes(*after.get(i..)?.first_chunk()?);
            let target = base.checked_add(offset)?.checked_add(4)?.checked_add_signed(disp.into())?;
            Some((offset, target))
        })
        .collect()
}

#[test]
fn direct_targets_require_real_instruction_boundaries_in_both_images() {
    let call = [0x90, 0xe8, 0xfa, 0xff, 0xff, 0xff];
    let embedded = [0xb8, 0xe8, 0xfa, 0xff, 0xff, 0xff];
    let jump = [0x90, 0xe9, 0xfa, 0xff, 0xff, 0xff];
    assert_eq!(direct_targets(10, &call, &call), BTreeMap::from([(2, 10)]));
    assert_eq!(direct_targets(12, &jump, &jump), BTreeMap::from([(2, 12)]));
    assert!(direct_targets(10, &call, &embedded).is_empty());
    assert!(direct_targets(10, &embedded, &call).is_empty());
    assert!(direct_targets(10, &call, &jump).is_empty());
    assert!(direct_targets(0, &call, &[0x90, 0xe8, 0xf9, 0xff, 0xff, 0xff]).is_empty());
}
