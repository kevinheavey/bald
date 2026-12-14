//! ELF COMDAT selection precedes binding and garbage collection. Use the
//! ordered inputs and their section indices, never output symbol winners.
#![forbid(unsafe_code)]

use bald_validate_elf::{Elf, ReadError, Section};
use object::elf;
use std::collections::{BTreeMap, BTreeSet};

type Id = (usize, usize);
pub const PATCHABLE: &[u8] = b"__patchable_function_entries";
const GROUP: u64 = elf::SHF_GROUP as u64;
const ORDERED: u64 = elf::SHF_LINK_ORDER as u64;
const ALLOC: u64 = elf::SHF_ALLOC as u64;

#[derive(Default, Debug)]
pub struct Selection {
    /// Input occurrence and section index. Includes relocation tables for
    /// discarded members, even though only allocated sections enter GC.
    pub discarded: BTreeSet<Id>,
    edges: BTreeMap<Id, Vec<Id>>,
    ordered: Vec<(Id, Id, bool)>,
}

impl Selection {
    /// Extra edges for the live-set walk. A winning group is indivisible,
    /// while an ordered section follows the section that it describes.
    pub fn associated(&self, id: Id) -> impl Iterator<Item = Id> + '_ {
        self.edges.get(&id).into_iter().flatten().copied()
    }

    /// Check the output metadata and ordering after ordinary placements
    /// have been verified. A location is (output section index, address).
    pub fn check_output(&self, image: &Elf<'_>, locate: impl Fn(Id) -> Option<(usize, u64)>) -> Result<(), ReadError> {
        if let Some(id) = self.discarded.iter().find(|&&id| locate(id).is_some()) {
            return Err(format!("discarded group contribution {id:?} has a placement").into());
        }
        let mut linked = BTreeSet::new();
        let mut order = Vec::new();
        for &(id, owner, patchable) in &self.ordered {
            let (output, address, text, target) = match (locate(id), locate(owner)) {
                (Some((output, address)), Some((text, target))) => (output, address, text, target),
                (None, None) => continue,
                _ => return Err(format!("inconsistent liveness of associated section {id:?}").into()),
            };
            let (name, flags) =
                if patchable { (PATCHABLE, ALLOC | ORDERED | 1) } else { (b".rodata".as_slice(), ALLOC | ORDERED) };
            if !image
                .sections
                .get(output)
                .is_some_and(|s| s.name == name && s.flags == flags && s.link == text && s.info == 0)
                || !image.sections.get(text).is_some_and(|s| s.name == b".text")
            {
                return Err(format!("wrong output SHF_LINK_ORDER for section {id:?}").into());
            }
            linked.insert(output);
            order.push((output, address, target));
        }
        order.sort_unstable();
        if order.windows(2).any(|p| p[0].0 == p[1].0 && (p[0].1 == p[1].1 || p[0].2 > p[1].2)) {
            return Err("associated sections do not follow their targets in address order".into());
        }
        for (index, s) in image.sections.iter().enumerate() {
            if s.kind == elf::SHT_GROUP || s.flags & GROUP != 0 || s.flags & ORDERED != 0 && !linked.contains(&index) {
                return Err(format!("unexpected output group or association in section {index}").into());
            }
        }
        Ok(())
    }
}

/// COMDAT signature controlling each input section, including an ordered
/// section that follows a grouped owner. Archive lookup can compare the
/// exported names before the selected population is known.
pub fn signatures<'a>(obj: &Elf<'a>) -> Result<Vec<Option<&'a [u8]>>, ReadError> {
    let mut member_of = vec![None; obj.sections.len()];
    let mut seen = BTreeSet::new();
    let mut repeated = BTreeSet::new();
    for (index, group) in obj.sections.iter().enumerate().filter(|(_, s)| s.kind == elf::SHT_GROUP) {
        members(obj, index, group, &mut member_of)?;
        let name = signature(obj, group);
        if !seen.insert(name) {
            repeated.insert(index);
        }
    }
    // Include ordered metadata that follows a discarded member. A
    // public definition in either would need separate demand rules.
    let mut lost = BTreeSet::new();
    let mut result = Vec::with_capacity(obj.sections.len());
    for (index, s) in obj.sections.iter().enumerate() {
        let mut group = member_of[index];
        if (s.flags & GROUP != 0) != group.is_some() {
            return Err(format!("SHF_GROUP mismatch in section {index}").into());
        }
        if s.flags & ORDERED != 0 {
            let owner = obj.sections.get(s.link).ok_or("invalid SHF_LINK_ORDER index")?;
            check_ordered(s, owner, group, member_of[s.link])?;
            group = member_of[s.link];
        }
        if group.is_some_and(|id| repeated.contains(&id)) {
            lost.insert(index);
        }
        result.push(group.map(|id| signature(obj, &obj.sections[id])));
    }
    if !lost.is_empty() && obj.symbols.iter().any(|s| s.bind != elf::STB_LOCAL && lost.contains(&s.section)) {
        return Err(ReadError::Unsupported("public definition in a repeated COMDAT copy".into()));
    }
    Ok(result)
}

/// Select the first group with each byte-string signature. Validate every
/// group, including those a previous occurrence will cause us to discard.
pub fn select(objects: &[Elf<'_>]) -> Result<Selection, ReadError> {
    select_for(objects, false)
}

/// GNU final links deduplicate .gnu.linkonce.t.KEY both against the
/// same legacy section and against a single-member COMDAT signed KEY.
/// Multiple-member groups only compete with other COMDATs.
pub fn select_for(objects: &[Elf<'_>], gnu: bool) -> Result<Selection, ReadError> {
    let mut signatures = BTreeSet::new();
    let mut single = BTreeSet::new();
    let mut result = Selection::default();
    for (file, obj) in objects.iter().enumerate() {
        let mut member_of = vec![None; obj.sections.len()];
        for (index, group) in obj.sections.iter().enumerate().filter(|(_, s)| s.kind == elf::SHT_GROUP) {
            let members = members(obj, index, group, &mut member_of)?;
            let key = signature(obj, group);
            if !signatures.insert(key) || gnu && members.len() == 1 && !single.insert(key) {
                result.discarded.extend(members.into_iter().map(|idx| (file, idx)));
                continue;
            }
            // Connect allocated members in a star, avoiding quadratic
            // storage or visits when a large group becomes reachable.
            let mut allocated = members.into_iter().filter(|&idx| obj.sections[idx].flags & ALLOC != 0);
            let first = allocated.next().ok_or("group has no allocated member")?;
            for other in allocated {
                result.edges.entry((file, first)).or_default().push((file, other));
                result.edges.entry((file, other)).or_default().push((file, first));
            }
        }
        for (index, s) in obj.sections.iter().enumerate() {
            if let Some(key) = s.name.strip_prefix(b".gnu.linkonce.t.") {
                if !gnu
                    || key.is_empty()
                    || s.kind != elf::SHT_PROGBITS
                    || s.flags != ALLOC | u64::from(elf::SHF_EXECINSTR)
                {
                    return Err(ReadError::Unsupported("expected legacy ungrouped text".into()));
                }
                if !single.insert(key) {
                    result.discarded.insert((file, index));
                }
            }
            if (s.flags & GROUP != 0) != member_of[index].is_some() {
                return Err(format!("input {file}: SHF_GROUP mismatch in section {index}").into());
            }
            if s.flags & ORDERED != 0 {
                let owner = obj.sections.get(s.link).ok_or("invalid SHF_LINK_ORDER index")?;
                check_ordered(s, owner, member_of[index], member_of[s.link])?;
                if result.discarded.contains(&(file, s.link)) {
                    result.discarded.insert((file, index));
                } else {
                    result.edges.entry((file, s.link)).or_default().push((file, index));
                    result.ordered.push(((file, index), (file, s.link), s.name == PATCHABLE));
                }
            }
        }
        // A relocation table is a group member precisely when its target
        // is. Check both directions after all memberships are known.
        for (index, s) in obj.sections.iter().enumerate().filter(|(_, s)| s.kind == elf::SHT_RELA) {
            if member_of.get(s.info) != Some(&member_of[index]) {
                return Err(format!("input {file}: group mismatch for RELA section {index}").into());
            }
            if result.discarded.contains(&(file, s.info)) {
                result.discarded.insert((file, index));
            }
        }
        for (row, symbol) in obj.symbols.iter().enumerate() {
            if let Some(group) = obj.sections.get(symbol.section)
                && group.kind == elf::SHT_GROUP
                && row != group.info
            {
                return Err("unexpected symbol defined in a group header".into());
            }
        }
    }
    Ok(result)
}

// An assembler can use an unnamed STT_SECTION as its group
// signature. In that case the signature is the member section name.
// Called only for a group already checked by members().
fn signature<'a>(obj: &Elf<'a>, group: &Section<'_>) -> &'a [u8] {
    let sig = obj.symbols[group.info];
    if sig.kind == elf::STT_SECTION { obj.sections[sig.section].name } else { sig.name }
}

fn members(
    obj: &Elf<'_>,
    index: usize,
    group: &Section<'_>,
    member_of: &mut [Option<usize>],
) -> Result<Vec<usize>, ReadError> {
    if obj.kind != elf::ET_REL
        || group.flags != 0
        || group.align != 4
        || group.entsize != 4
        || group.size != group.data.len() as u64
        || !group.size.is_multiple_of(4)
        || group.size < 8
        || !obj.sections.get(group.link).is_some_and(|s| s.kind == elf::SHT_SYMTAB)
    {
        return Err(format!("invalid SHT_GROUP header {index}").into());
    }
    let mut words = group.data.as_chunks::<4>().0.iter().copied().map(u32::from_le_bytes);
    if words.next() != Some(elf::GRP_COMDAT) {
        return Err(ReadError::Unsupported("expected GRP_COMDAT".into()));
    }
    let mut members = Vec::new();
    for word in words {
        let id = word as usize;
        let s = obj.sections.get(id).ok_or("invalid group member index")?;
        if id <= index || s.flags & GROUP == 0 || member_of[id].replace(index).is_some() {
            return Err(format!("invalid or repeated group member {id}").into());
        }
        match s.kind {
            elf::SHT_RELA if s.flags & !(GROUP | u64::from(elf::SHF_INFO_LINK)) == 0 && s.link == group.link => {
                if !obj.sections.get(s.info).is_some_and(|target| target.flags & ALLOC != 0) {
                    return Err("invalid grouped relocation target".into());
                }
            }
            elf::SHT_PROGBITS
            | elf::SHT_NOBITS
            | elf::SHT_PREINIT_ARRAY
            | elf::SHT_INIT_ARRAY
            | elf::SHT_FINI_ARRAY
                if s.flags & ALLOC != 0 && s.name != b".eh_frame" => {}
            _ => return Err(ReadError::Unsupported(format!("unexpected group member {id}"))),
        }
        members.push(id);
    }
    let sig = obj.symbols.get(group.info).ok_or("invalid group signature index")?;
    // GNU as and Clang also use local, zero-size labels defined on the
    // group header itself when its signature has no separate definition.
    let marker = sig.section == index
        && sig.bind == elf::STB_LOCAL
        && sig.kind == elf::STT_NOTYPE
        && sig.value == 0
        && sig.size == 0;
    let named_section = sig.kind == elf::STT_SECTION
        && sig.name.is_empty()
        && sig.bind == elf::STB_LOCAL
        && sig.value == 0
        && sig.size == 0
        && obj.sections.get(sig.section).is_some_and(|s| !s.name.is_empty());
    let unique = sig.bind == elf::STB_GNU_UNIQUE && sig.kind == elf::STT_OBJECT;
    if group.info == 0
        || !named_section && (sig.name.is_empty() || sig.kind > elf::STT_FUNC)
        || sig.bind > elf::STB_WEAK && !unique
        || !marker && !(members.contains(&sig.section) && obj.sections[sig.section].flags & ALLOC != 0)
    {
        return Err(format!("invalid signature for group {index}").into());
    }
    Ok(members)
}

fn check_ordered(
    section: &Section<'_>,
    owner: &Section<'_>,
    group: Option<usize>,
    owner_group: Option<usize>,
) -> Result<(), ReadError> {
    if section.link == 0 || section.info != 0 || owner.flags & ORDERED != 0 || group.is_some() && group != owner_group {
        return Err("invalid SHF_LINK_ORDER association".into());
    }
    let metadata = if section.name == PATCHABLE {
        section.flags == ALLOC | ORDERED | 1
    } else {
        section.flags & !GROUP == ALLOC | ORDERED
            && (section.name == b".rodata" || section.name.starts_with(b".rodata."))
    };
    if section.kind != elf::SHT_PROGBITS
        || !metadata
        || section.size == 0
        || owner.kind != elf::SHT_PROGBITS
        || owner.flags & !GROUP != ALLOC | u64::from(elf::SHF_EXECINSTR)
        || owner.size == 0
        || !(owner.name == b".text" || owner.name.starts_with(b".text."))
    {
        return Err(ReadError::Unsupported("expected metadata associated with code".into()));
    }
    Ok(())
}
