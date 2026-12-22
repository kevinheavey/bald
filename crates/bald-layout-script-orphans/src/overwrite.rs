//! LLD orphan placement, including unmatched OVERWRITE_SECTIONS.
//! Keep the descriptions as commands so their bodies are replayed, while
//! finding their physical position by LLD's rank-proximity rule.
use crate::OrphanAnchor;
use bald_elf_types::{SHF_ALLOC, SHF_WRITE, SHT_NOBITS, SHT_PROGBITS, SHT_RELA};
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_script_flags::lld_rank::{GOT_PLT, rank};
use bald_script_claim::Claim;
use bald_script_empty_policy::Retention;
use bald_script_sections::{Command, SecCommand, Sections};
const ALWAYS_MADE: [(&[u8], u32, u64); 5] = [
    (b".rela.plt", SHT_RELA, SHF_ALLOC),
    (b".rela.dyn", SHT_RELA, SHF_ALLOC),
    (b".got", SHT_PROGBITS, SHF_ALLOC | SHF_WRITE),
    (b".got.plt", SHT_PROGBITS, SHF_ALLOC | SHF_WRITE),
    (b".bss.rel.ro", SHT_NOBITS, SHF_ALLOC | SHF_WRITE),
];
/// Also made for every link, but dropped when unused: a retained host with no
/// other input keeps their SHF_ALLOC and SHF_WRITE.
const DROPPED: [(&[u8], u32, u64); 4] = [
    (b".plt", SHT_PROGBITS, SHF_ALLOC),
    (b".iplt", SHT_PROGBITS, SHF_ALLOC),
    (b".eh_frame", SHT_PROGBITS, SHF_ALLOC),
    (b".bss", SHT_NOBITS, SHF_ALLOC | SHF_WRITE),
];
/// Made for every link (some for one target only) without ranking their host here.
const UNRANKED: [&[u8]; 8] =
    [b".comment", b".symtab", b".strtab", b".shstrtab", b".ARM.exidx", b".branch_lt", b".glink", b".got2"];
/// Never empty in LLD, so a description claiming one stays even when no input
/// file has such a section.
fn present_in_output(sc: &Sections, name: &[u8]) -> bool {
    matches!(name, b".comment" | b".shstrtab") || matches!(name, b".symtab" | b".strtab") && !sc.strip_all
}
#[derive(Clone, Copy)]
enum Entry {
    Command(usize),
    Orphan(OutputSectionId),
    Empty(usize, u32),
}
pub(super) fn positions(
    sc: &Sections,
    outsecs: &[OutputSection],
    fed: &[bool],
    by_command: &[Option<OutputSectionId>],
    retention: Option<&Retention>,
    arch: bald_elf_types::Arch,
) -> Vec<Option<(i64, u32)>> {
    let mut positions = vec![None; outsecs.len()];
    let (mut command, mut ordinal) = (-1, 0);
    let (entries, generated) = plan(sc, outsecs, fed, by_command, retention, arch);
    for entry in entries {
        match entry {
            Entry::Command(ci) => {
                if let Some(retention) = retention
                    && generated[ci].is_none()
                    && matches!(&sc.commands()[ci], Command::Output(o)
                    if !retention.keeps(sc, ci) && o.body.iter().all(|c| matches!(c, SecCommand::Input(_)))
                    && by_command[ci].is_none_or(|oi| !fed[oi.index()] && !outsecs[oi].backend_metadata.produced() && !outsecs[oi].inputs.any()))
                {
                    continue;
                }
                command = ci as i64;
                ordinal = 0;
            }
            Entry::Orphan(oi) => {
                positions[oi.index()] = Some((command, ordinal));
                ordinal += 1;
            }
            Entry::Empty(_, _) => {}
        }
    }
    positions
}
pub(crate) fn empty_positions(
    arch: bald_elf_types::Arch,
    sc: &Sections,
    outsecs: &[OutputSection],
    fed: &[bool],
    by_command: &[Option<OutputSectionId>],
) -> Vec<(usize, Option<OrphanAnchor>)> {
    let (mut previous, mut result) = (None, Vec::new());
    for entry in plan(sc, outsecs, fed, by_command, None, arch).0 {
        match entry {
            Entry::Orphan(oi) => previous = Some(OrphanAnchor::Section(oi)),
            Entry::Command(ci) => {
                previous = Some(match by_command[ci] {
                    Some(oi) => OrphanAnchor::Section(oi),
                    None => OrphanAnchor::Command(ci),
                });
            }
            Entry::Empty(ci, _) => result.push((ci, previous)),
        }
    }
    result
}

fn plan(
    sc: &Sections,
    outsecs: &[OutputSection],
    fed: &[bool],
    by_command: &[Option<OutputSectionId>],
    retention: Option<&Retention>,
    arch: bald_elf_types::Arch,
) -> (Vec<Entry>, Vec<Option<u32>>) {
    let lld = retention.is_some();
    let marked = |ci: usize| matches!(&sc.commands()[ci], Command::Output(o) if o.overwrite_orphan);
    let mut list: Vec<Entry> = (0..sc.commands().len()).filter(|&ci| !marked(ci)).map(Entry::Command).collect();
    let mut orphans: Vec<Entry> = outsecs
        .iter()
        .enumerate()
        .filter_map(|(oi, output)| match output.script_index() {
            Some(ci) if marked(ci) => Some(Entry::Orphan(OutputSectionId::from_usize_unchecked(oi))),
            Some(_) => None,
            None if sc.claim_linker_made(&output.name).is_none()
                && (!output.backend_metadata.produced()
                    || sc.default_precedes
                    || !outsecs.iter().any(|host| host.name == output.name && host.script_index().is_some())) =>
            {
                Some(Entry::Orphan(OutputSectionId::from_usize_unchecked(oi)))
            }
            None => None,
        })
        .collect();
    // Empty descriptions retain their assignments and inherit the previous
    // description's flags even though they contribute no section header.
    // An unmatched description with no inputs of its own does the same.
    let mut inherited = (1 << 27) | (1 << 9) | (1 << 11);
    let mut inherits = Vec::new();
    for (ci, command) in sc.commands().iter().enumerate() {
        if let Command::Output(output) = command {
            if let Some(oi) = by_command[ci] {
                if output.overwrite_orphan
                    && !output.nonalloc
                    && !fed.get(oi.index()).copied().unwrap_or(false)
                    && !outsecs[oi].backend_metadata.produced()
                    && !outsecs[oi].inputs.merged()
                {
                    inherits.push((oi, inherited));
                } else if fed.get(oi.index()).copied().unwrap_or(false)
                    || outsecs[oi].backend_metadata.produced()
                    || outsecs[oi].inputs.merged()
                {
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
            } else if output.overwrite_orphan {
                let value = if output.nonalloc { (1 << 27) | (1 << 26) } else { inherited };
                orphans.push(Entry::Empty(ci, value));
            }
        }
    }
    // Cache generated-input ranks by command, including mixed and renamed hosts.
    // LLD makes `ALWAYS_MADE` for every link: even unused they rank a retained host.
    let kept = |ci: usize, output: &bald_script_sections::OutputSection| {
        retention.is_some_and(|retention| retention.keeps(sc, ci))
            || output.body.iter().any(|c| c.input().is_none() && c.assign().is_none_or(|a| a.is_dot()))
    };
    let claimant = |name: &[u8], flags: u64| {
        let spec = sc.claim_linker_made(name).or_else(|| sc.place(sc.linker_file(), name, flags));
        sc.commands().iter().enumerate().position(|(ci, command)| {
            command.output().is_some_and(|output| match spec {
                Some(bald_script_sections::Place::Into { rank: spec, .. }) => {
                    output.body.iter().any(|c| matches!(c, SecCommand::Input(i) if i.rank == spec))
                }
                Some(bald_script_sections::Place::Discard) => false,
                None => output.name.as_bytes() == name && !sc.dropped(ci),
            })
        })
    };
    let mut generated = vec![None; sc.commands().len()];
    let made = outsecs.iter().filter(|s| s.backend_metadata.produced() && s.size != 0);
    let made = made.map(|s| (s.name.as_ref(), s.sh_type, s.flags, false));
    let always = ALWAYS_MADE.iter().filter(|_| lld).map(|&(name, sh_type, flags)| (name, sh_type, flags, true));
    for (name, sh_type, flags, unused) in made.chain(always) {
        let Some(ci) = claimant(name, flags) else {
            continue;
        };
        let Some(output) = sc.commands()[ci].output().filter(|output| !unused || kept(ci, output)) else {
            continue;
        };
        let mut flags = flags | by_command[ci].map_or(0, |oi| outsecs[oi].flags);
        if output.nonalloc {
            flags &= !SHF_ALLOC;
        }
        if output.readonly {
            flags &= !SHF_WRITE;
        }
        // LLD knows the GOT's host, but tells other RELRO data by the host's name.
        let ranked = if matches!(name, b".bss.rel.ro" | b".dynamic") { output.name.as_bytes() } else { name };
        // Its last place among equal orphans does not matter to an anchor.
        let value = rank(ranked, sh_type, arch, sc, false, flags) & !GOT_PLT;
        generated[ci] = Some(generated[ci].map_or(value, |old: u32| old.min(value)));
    }
    let mut unranked = vec![false; sc.commands().len()];
    let mut present = vec![false; sc.commands().len()];
    if lld {
        let holds = |oi: OutputSectionId| {
            fed.get(oi.index()).copied().unwrap_or(false)
                || outsecs[oi].backend_metadata.produced()
                || outsecs[oi].inputs.merged()
        };
        for (name, sh_type, flags) in DROPPED {
            if let Some(ci) = claimant(name, flags)
                && let Some(output) = sc.commands()[ci].output().filter(|output| kept(ci, output))
                && generated[ci].is_none()
                && !by_command[ci].is_some_and(holds)
            {
                let flags = if output.nonalloc { flags & !SHF_ALLOC } else { flags };
                generated[ci] = Some(rank(output.name.as_bytes(), sh_type, arch, sc, false, flags));
            }
        }
        for name in UNRANKED.into_iter().filter(|name| bald_layout_insert_contract::lld_synthetic(arch, name)) {
            if let Some(ci) = claimant(name, 0) {
                unranked[ci] = true;
                present[ci] |= present_in_output(sc, name);
            }
        }
    }
    let section_rank = |section: &OutputSection| {
        let addressed = lld && sc.overrides().section(&section.name).is_some();
        rank(&section.name, section.sh_type, arch, sc, addressed, section.flags)
    };
    let rank_of = |entry: Entry| match entry {
        Entry::Orphan(oi) => inherits
            .iter()
            .find_map(|&(at, value)| (at == oi).then_some(value))
            .unwrap_or_else(|| section_rank(&outsecs[oi])),
        Entry::Empty(_, value) => value,
        Entry::Command(_) => unreachable!(),
    };
    let input_order = lld
        && !sc.commands().iter().any(|command| matches!(command, Command::Output(output) if !output.overwrite_orphan));
    orphans.sort_by_cached_key(|&entry| {
        let ci = match entry {
            Entry::Orphan(_) if input_order => usize::MAX,
            Entry::Orphan(oi) => outsecs[oi].script_index().unwrap_or(usize::MAX),
            Entry::Empty(ci, _) => ci,
            Entry::Command(_) => unreachable!(),
        };
        let synthetic = match entry {
            Entry::Orphan(oi) if outsecs[oi].backend_metadata.produced() => {
                // LLD's createSyntheticSections order breaks equal-rank
                // ties. Ordinary input orphans keep their input order.
                match outsecs[oi].name.as_ref() {
                    b".dynsym" => 1,
                    b".gnu.version" => 2,
                    b".gnu.version_d" => 3,
                    b".gnu.version_r" => 4,
                    b".gnu.hash" => 5,
                    b".hash" => 6,
                    b".dynamic" => 7,
                    b".dynstr" => 8,
                    b".rela.dyn" | b".rel.dyn" => 9,
                    b".relr.dyn" | b".relr.auth.dyn" => 10,
                    b".eh_frame_hdr" => 11,
                    b".eh_frame" => 12,
                    b".got" => 13,
                    b".got.plt" => 14,
                    _ => 15,
                }
            }
            Entry::Command(_) | Entry::Orphan(_) | Entry::Empty(..) => 0,
        };
        let address = match entry {
            Entry::Orphan(oi) if lld => sc.overrides().section(&outsecs[oi].name),
            Entry::Command(_) | Entry::Orphan(_) | Entry::Empty(..) => None,
        };
        (address.is_none(), address.unwrap_or(0), rank_of(entry), ci, synthetic)
    });
    let output_of = |entry: Entry| match entry {
        Entry::Orphan(oi) => Some(oi),
        Entry::Command(ci) if !sc.dropped(ci) && matches!(&sc.commands()[ci], Command::Output(_)) => {
            by_command.get(ci).copied().flatten()
        }
        Entry::Command(_) | Entry::Empty(_, _) => None,
    };
    // LLD's caller marks the output that did receive commons as fed.
    let common = sc.common_place().filter(|_| !lld).and_then(|place| match place {
        bald_script_sections::Place::Into { name, .. } => Some(name),
        bald_script_sections::Place::Discard => None,
    });
    let anchor_rank = |entry: Entry| {
        let oi = output_of(entry)?;
        let output = &outsecs[oi];
        if let Some(value) = output.script_index().and_then(|ci| generated[ci]) {
            return Some(value);
        }
        (fed.get(oi.index()).copied().unwrap_or(false)
            || output.backend_metadata.produced()
            || output.inputs.merged()
            || lld && output.inputs.boundary() && output.script_index().is_some_and(|index| matches!(&sc.commands()[index], Command::Output(description) if description.class_reference))
            || common == Some(output.name.as_ref()))
        .then(|| section_rank(output))
    };
    // LLD remembers that a retained description hosted a synthetic input it
    // then dropped. Patterns that matched nothing never made it a host.
    let live_description = |entry: Entry| {
        anchor_rank(entry).is_some()
            || matches!(entry, Entry::Command(ci) if present[ci])
            || retention.is_some_and(|retention| {
                matches!(entry, Entry::Command(ci) if !sc.dropped(ci)
                && sc.commands()[ci].output().is_some_and(|output| {
                    (retention.has_statements(output) || retention.keeps(sc, ci)
                        || by_command[ci].is_some_and(|oi| outsecs[oi].inputs.any()))
                        && (unranked[ci]
                            || by_command[ci].is_some_and(|oi| outsecs[oi].inputs.any())
                            || bald_layout_insert_contract::lld_synthetic(arch, output.name.as_bytes()))
                }))
            })
    };
    // LLD keeps its image-start assignment ahead of orphans, /DISCARD/ and empties removed.
    let begin = list
        .iter()
        .position(|&entry| match entry {
            Entry::Command(ci) => !match &sc.commands()[ci] {
                Command::Assign(a) => !a.is_dot(),
                Command::Discard(_) | Command::Output(_) => lld && output_of(entry).is_none(),
                Command::Assert(..) => false,
            },
            Entry::Orphan(_) | Entry::Empty(_, _) => true,
        })
        .map_or(0, |at| {
            at + usize::from(matches!(list[at], Entry::Command(ci) if matches!(&sc.commands()[ci], Command::Assign(_))))
        });
    let must_after = !sc.phdrs().is_empty() || !sc.regions().is_empty();
    let mut next = 0;
    while next < orphans.len() {
        let value = rank_of(orphans[next]);
        let end = next + orphans[next..].partition_point(|&entry| rank_of(entry) == value);
        let mut at = list.len();
        if value & (1 << 26) == 0 {
            let mut closest = None;
            let mut max_proximity = 0;
            for (index, &entry) in list.iter().enumerate().skip(begin) {
                let Some(other) = anchor_rank(entry) else {
                    continue;
                };
                let proximity = (value ^ other).leading_zeros();
                if proximity > max_proximity || proximity == max_proximity && other <= value {
                    closest = Some((index, other));
                    max_proximity = proximity;
                }
            }
            if let Some((index, other)) = closest {
                at = index;
                if other <= value || must_after {
                    at += 1;
                    for (index, &entry) in list.iter().enumerate().skip(at) {
                        let Some(other) = anchor_rank(entry) else {
                            continue;
                        };
                        if (value ^ other).leading_zeros() != max_proximity {
                            break;
                        }
                        at = index + 1;
                    }
                } else {
                    while at > begin && anchor_rank(list[at - 1]).is_none() {
                        at -= 1;
                    }
                }
                // ld.lld has removed empty descriptions nothing keeps (a lone copy-relocation `.bss`):
                // neither KEEP nor an unreferenced PROVIDE does.
                let removed = |ci: usize| {
                    !present[ci]
                        && retention.is_some_and(|retention| !retention.keeps(sc, ci))
                        && by_command[ci]
                            .is_none_or(|oi| anchor_rank(Entry::Command(ci)).is_none() && outsecs[oi].size == 0)
                        && matches!(&sc.commands()[ci], Command::Output(o) if !o.overwrite_orphan
                        && o.body.iter().all(|c| match c {
                            SecCommand::Input(_) => true,
                            SecCommand::Assign(a) => a.provide && !a.is_dot(),
                            SecCommand::Data(_) | SecCommand::Fill(_) => false,
                        }))
                };
                if !list[at..].iter().any(|&entry| {
                    matches!(entry, Entry::Orphan(_))
                        || matches!(entry, Entry::Command(ci) if live_description(entry) && !removed(ci))
                }) {
                    at = list
                        .iter()
                        .enumerate()
                        .skip(at)
                        .find_map(|(index, entry)| matches!(entry, Entry::Orphan(_)).then_some(index))
                        .unwrap_or(list.len());
                } else {
                    // The trailing assignments behind a removed one are skipped too.
                    while at < list.len()
                        && matches!(list[at], Entry::Command(ci) if removed(ci) || matches!(&sc.commands()[ci], Command::Assign(a) if !a.is_dot()))
                    {
                        at += 1;
                    }
                }
            }
        }
        // LLD inserts equal-rank orphans together, including descriptions
        // containing only data commands and thus ineligible as anchors.
        list.splice(at..at, orphans[next..end].iter().copied());
        next = end;
    }
    (list, generated)
}
