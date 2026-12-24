//! What LLD places among the orphans although a script describes it: an
//! `INSERT` may name an orphan as its anchor, and `OVERWRITE_SECTIONS` a
//! section no script places.
use bald_elf_types::{Arch, SHF_ALLOC, SHF_WRITE};
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_script_claim::Claim;
use bald_script_sections::{Place, Sections};

/// One of LLD's commands: a description in its place, an output section
/// placed as an orphan, or a description so placed that makes none.
#[derive(Clone, Copy)]
pub enum Entry {
    Command(usize),
    Orphan(OutputSectionId),
    Empty(usize),
}

/// The place of a section LLD makes itself among those (`createSyntheticSections`).
pub fn synthetic_order(name: &[u8]) -> u8 {
    match name {
        b".comment" => 1,
        b".dynsym" => 2,
        b".gnu.version" => 3,
        b".gnu.version_d" => 4,
        b".gnu.version_r" => 5,
        b".gnu.hash" => 6,
        b".hash" => 7,
        b".dynamic" => 8,
        b".dynstr" => 9,
        b".rela.dyn" | b".rel.dyn" => 10,
        b".relr.dyn" | b".relr.auth.dyn" => 11,
        b".eh_frame_hdr" => 12,
        b".eh_frame" => 13,
        b".got" => 14,
        b".got.plt" => 15,
        _ => 16,
    }
}

/// Put what an INSERT names beside its anchor among `orphans`, which LLD
/// does before it sorts those by rank. What comes to be before the first
/// orphan is the end of the script's own `list`, which it does not sort.
#[cold]
pub fn insert_among(
    sc: &Sections,
    outsecs: &[OutputSection],
    orphans: &mut Vec<Entry>,
    list: &mut Vec<Entry>,
    made_order: impl Fn(Entry) -> u8,
) {
    let name = |entry: Entry| match entry {
        Entry::Orphan(oi) => outsecs[oi].name.as_ref(),
        Entry::Command(ci) | Entry::Empty(ci) => {
            sc.commands()[ci].output().map_or(&[][..], |output| output.name.as_bytes())
        }
    };
    let order = |entry: Option<Entry>, name: &[u8]| entry.map_or_else(|| synthetic_order(name), &made_order);
    // LLD makes these of every link, if only to drop them.
    let mut places: Vec<(&[u8], Option<Entry>)> = orphans.drain(..).map(|entry| (name(entry), Some(entry))).collect();
    for made in [&b".comment"[..], b".got"] {
        let described = || sc.commands().iter().any(|c| c.output().is_some_and(|o| o.name.as_bytes() == made));
        if places.iter().all(|place| place.0 != made) && !described() && sc.claim_linker_made(made).is_none() {
            let at = places.iter().rposition(|&(name, entry)| order(entry, name) <= synthetic_order(made));
            places.insert(at.map_or(0, |at| at + 1), (made, None));
        }
    }
    let mut inserted = Vec::new();
    for insert in &sc.orphan_inserts {
        let mut moved = Vec::new();
        for output in &insert.outputs {
            inserted.push(output.as_bytes());
            if let Some(at) = places.iter().position(|place| place.0 == output.as_bytes()) {
                moved.push(places.remove(at));
            }
        }
        let anchor = insert.anchor.as_bytes();
        let at = match places.iter().position(|place| place.0 == anchor) {
            Some(at) => at + usize::from(insert.after),
            None => {
                let before = places.iter().rposition(|&(name, entry)| order(entry, name) <= synthetic_order(anchor));
                before.map_or(0, |at| at + 1)
            }
        };
        places.splice(at..at, moved);
    }
    let first = places.iter().position(|place| !inserted.contains(&place.0)).unwrap_or(places.len());
    list.extend(places.drain(..first).filter_map(|place| place.1));
    orphans.extend(places.into_iter().filter_map(|place| place.1));
}

/// The ranks of the descriptions placed as orphans that hold nothing: they
/// retain their assignments and inherit the flags of the description before
/// them in `order`, even though they contribute no section header. An
/// unmatched description with no inputs of its own does the same.
pub fn inherited_ranks(
    sc: &Sections,
    outsecs: &[OutputSection],
    fed: &[bool],
    by_command: &[Option<OutputSectionId>],
    order: impl Iterator<Item = Entry>,
) -> Vec<Option<u32>> {
    let mut inherited = (1 << 27) | (1 << 9) | (1 << 11);
    let mut ranks = vec![None; sc.commands().len()];
    for entry in order {
        let (ci, section) = match entry {
            Entry::Orphan(oi) => (outsecs[oi].script_index(), Some(oi)),
            Entry::Command(ci) | Entry::Empty(ci) => (Some(ci), by_command[ci]),
        };
        let output = ci.and_then(|ci| sc.commands()[ci].output());
        let holds = |oi: OutputSectionId| {
            output.is_none()
                || fed.get(oi.index()).copied().unwrap_or(false)
                || outsecs[oi].backend_metadata.produced()
                || outsecs[oi].inputs.merged()
        };
        match (section, ci, output) {
            (Some(oi), ..) if holds(oi) => {
                let flags = outsecs[oi].flags;
                inherited = if flags & SHF_WRITE != 0 {
                    (1 << 27) | (1 << 14) | (1 << 8) | (1 << 7)
                } else {
                    (1 << 27) | (1 << 9) | (1 << 11)
                };
                if flags & SHF_ALLOC == 0 {
                    inherited |= 1 << 26;
                }
            }
            (None, Some(ci), Some(output)) if output.overwrite_orphan => {
                ranks[ci] = Some(if output.nonalloc { (1 << 27) | (1 << 26) } else { inherited });
            }
            (Some(_), Some(ci), Some(output)) if output.overwrite_orphan && !output.nonalloc => {
                ranks[ci] = Some(inherited);
            }
            _ => {}
        }
    }
    ranks
}

/// LLD's INSERT names an orphan where no script describes its anchor.
pub fn require_orphans(sc: &Sections, arch: Arch, outsecs: &[OutputSection]) -> anyhow::Result<()> {
    for insert in &sc.orphan_inserts {
        let anchor = insert.anchor.as_bytes();
        // (A pattern may put the one LLD makes in another section.)
        let flags = bald_script_linker_made::input_flags(anchor).unwrap_or(SHF_ALLOC | SHF_WRITE);
        let elsewhere = match sc.place(sc.linker_file(), anchor, flags) {
            Some(Place::Into { name, .. }) => name != anchor,
            Some(Place::Discard) => true,
            None => false,
        };
        if bald_layout_insert_contract::lld_synthetic(arch, anchor) && !elsewhere
            || outsecs.iter().any(|output| output.name.as_ref() == anchor)
            || sc.commands().iter().any(|c| c.output().is_some_and(|output| output.name.as_bytes() == anchor))
        {
            continue;
        }
        let outputs = insert.outputs.first().map_or_else(String::new, |name| format!(" {name}"));
        let side = if insert.after { "after" } else { "before" };
        anyhow::bail!("unable to INSERT{outputs} {side} {}: section not found", insert.anchor);
    }
    Ok(())
}
