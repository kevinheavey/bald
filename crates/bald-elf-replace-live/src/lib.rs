//! The sections of an object a patch lays out under `--gc-sections`, and
//! their unwind records.
use bald_elf_replace_eh::Selected;
use bald_elf_replace_object::Object;
use bald_elf_types::SHF_LINK_ORDER;

/// The sections a `--gc-sections` link keeps, from `roots`: each kept
/// section keeps every section its relocations reach, other than those
/// `skip` names (`.eh_frame`, whose records follow their functions, and
/// sections a discarded group holds), through the symbols `follows` takes:
/// a reference to a global whose definition here lost to another's keeps
/// that other, not this one.
pub fn live(
    par: &bald_par::Par,
    object: &Object<'_>,
    roots: impl IntoIterator<Item = usize>,
    skip: &dyn Fn(usize) -> bool,
    follows: &dyn Fn(usize) -> bool,
) -> Vec<bool> {
    // Index reverse sh_link edges once, rather than scanning all headers
    // for every newly marked section.
    let mut dependents = vec![Vec::new(); object.elf.sections.len()];
    for (i, header) in object.elf.sections.iter().enumerate() {
        if header.flags & SHF_LINK_ORDER != 0
            && let Some(targets) = dependents.get_mut(header.link as usize)
        {
            targets.push(i);
        }
    }
    let mut expanded_groups = vec![false; object.groups.len()];
    let mut live = vec![false; object.elf.sections.len()];
    let mut mark = |section| live.get_mut(section).is_some_and(|slot| !std::mem::replace(slot, true));
    let pending: Vec<_> = roots.into_iter().filter(|&root| mark(root)).collect();
    let Ok(()) = bald_gc_edges::walk::drain(pending, mark, |section, visit| {
        let siblings = object.group_of[section].filter(|&group| !std::mem::replace(&mut expanded_groups[group], true));
        let relocations = object.relocations_of(par, section);
        let targets = relocations.iter().filter(|rela| follows(rela.sym as usize)).filter_map(|rela| {
            object.symbols.get(rela.sym as usize).filter(|s| s.in_section()).map(|s| s.shndx as usize)
        });
        for target in dependents[section]
            .iter()
            .copied()
            .chain(siblings.into_iter().flat_map(|group| object.groups[group].members.iter().copied()))
            .chain(targets)
        {
            if !skip(target) {
                visit(target);
            }
        }
        Ok::<_, std::convert::Infallible>(())
    });
    live
}

/// Live sections from `roots` (through what `follows` takes), their
/// unwind records and the exception tables those reach. `present` names
/// the sections the image has already, which are not laid out.
pub fn with_unwind(
    par: &bald_par::Par,
    object: &Object<'_>,
    (discarded, present): (&[bool], &dyn Fn(usize) -> bool),
    roots: Vec<usize>,
    follows: &dyn Fn(usize) -> bool,
    pic: bool,
) -> Result<(Vec<bool>, Option<Selected>), String> {
    let sections = object.elf.sections.len();
    let eh_section = object.elf.find(b".eh_frame");
    let skip = |section: usize| discarded[section] || Some(section) == eh_section || present(section);
    let mut live = live(par, object, roots, &skip, follows);
    let Some(eh_index) = eh_section else {
        return Ok((live, None));
    };
    loop {
        let selected = select(par, object, eh_index, &|section| live.get(section) == Some(&true), pic)?;
        let missing: Vec<usize> = (selected.lsdas.iter().copied()).filter(|&lsda| !live[lsda]).collect();
        if missing.is_empty() {
            return Ok((live, Some(selected)));
        }
        let roots: Vec<usize> = (0..sections).filter(|&i| live[i]).chain(missing).collect();
        live = self::live(par, object, roots, &skip, follows);
    }
}

/// The object's unwind records for the functions of the sections `live` takes.
pub fn select(
    par: &bald_par::Par,
    object: &Object<'_>,
    eh_index: usize,
    live: &dyn Fn(usize) -> bool,
    pic: bool,
) -> Result<Selected, String> {
    let data = object.elf.bytes(eh_index).ok_or("a bad .eh_frame")?;
    let section_of = |rela: &bald_elf_replace_elf::Rela| {
        let symbol = object.symbols.get(rela.sym as usize)?;
        symbol.in_section().then_some(symbol.shndx as usize)
    };
    bald_elf_replace_eh::select(data, &object.relocations_of(par, eh_index), &section_of, live, pic)
}
