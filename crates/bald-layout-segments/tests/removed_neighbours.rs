use bald_elf_types::{SHF_ALLOC, SHF_EXECINSTR, SHF_TLS, SHF_WRITE, SHT_NOBITS, SHT_PROGBITS};
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_segments::RemovedNeighbours;
use bald_script_sections::{Command, Sections};

/// A walk over the script and the output order for one symbol.
fn walk(
    outsecs: &[OutputSection],
    order: &[OutputSectionId],
    script: &Sections,
    name: &[u8],
    addr: u64,
) -> Option<OutputSectionId> {
    let command = script.names().position(|other| other == name)?;
    let allocated = |id: &&OutputSectionId| outsecs[**id].flags & SHF_ALLOC != 0;
    let after = |id: &OutputSectionId| outsecs[*id].script_index().is_some_and(|index| index > command);
    let reached = |id: &OutputSectionId| allocated(&id) && outsecs[*id].addr >= addr;
    let split = if script.insert().is_some() { order.iter().position(reached) } else { order.iter().position(after) };
    let split = split.unwrap_or(order.len());
    let previous = order[..split].iter().rfind(allocated).copied();
    let next = order[split..].iter().find(allocated).copied();
    let (Some(previous), Some(next)) = (previous, next) else { return previous.or(next) };
    let (p, n) = (&outsecs[previous], &outsecs[next]);
    let differ = |flag: u64| (p.flags ^ n.flags) & flag != 0;
    let earlier = if (p.sh_type == SHT_NOBITS) != (n.sh_type == SHT_NOBITS) || differ(SHF_TLS) {
        true
    } else if differ(SHF_WRITE) {
        n.flags & SHF_WRITE == 0
    } else if differ(SHF_EXECINSTR) {
        n.flags & SHF_EXECINSTR != 0
    } else {
        addr < n.addr
    };
    Some(if earlier { previous } else { next })
}

#[test]
fn removed_descriptions_find_the_neighbours_a_walk_does() {
    let mut seed = 1u32;
    let mut random = |limit: usize| {
        seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12_345);
        (seed >> 16) as usize % limit
    };
    let mut found = 0;
    for _ in 0..5_000 {
        // Some descriptions share a name.
        let names: Vec<_> = (0..1 + random(8)).map(|_| format!(".s{}", random(8))).collect();
        let output = |name: &String| {
            Command::Output(Box::new(bald_script_sections::OutputSection {
                name: name.clone().into(),
                ..Default::default()
            }))
        };
        let commands: Vec<_> = names.iter().map(output).collect();
        let inserts = if random(3) == 0 { vec![bald_script_decls::Insert::after_last(0..1)] } else { vec![] };
        let script = Sections::from_parsed(commands, vec![], inserts, vec![], vec![], vec![]);
        let mut outsecs = Vec::new();
        for index in 0..random(8) {
            let flags =
                [SHF_ALLOC, 0, SHF_ALLOC | SHF_WRITE, SHF_ALLOC | SHF_EXECINSTR, SHF_ALLOC | SHF_TLS][random(5)];
            let kind = if random(4) == 0 { SHT_NOBITS } else { SHT_PROGBITS };
            let address = 16 * index as u64;
            let mut section = bald_test_support_output_section::section(b".o", flags, kind, 16, 1, address);
            // The output order need not follow the script.
            if random(4) != 0 {
                section.set_script_index(random(names.len()));
            }
            outsecs.push(section);
        }
        let mut order: Vec<_> = (0..outsecs.len()).map(OutputSectionId::from_usize_unchecked).collect();
        for at in 0..order.len() {
            if random(3) == 0 {
                order.swap(at, 0);
            }
        }
        order.truncate(8 - random(3));
        let neighbours = RemovedNeighbours::new(&outsecs, &order, &script);
        for name in 0..8 {
            let name = format!(".s{name}").into_bytes();
            for addr in [0, 24, 48, 200] {
                let expected = walk(&outsecs, &order, &script, &name, addr);
                assert_eq!(neighbours.of(&name, addr), expected);
                found += usize::from(expected.is_some());
            }
        }
    }
    assert!(found > 10_000);
}
