use bald_binary_read::endian::{ByteOrder, Le};
use bald_macho_ids::AtomId;
use bald_macho_ids::InputSectionId;
use bald_macho_input::{MachoSection, parse_bytes};
use bald_macho_live::{compute, compute_with_edges, unwind_edges};
use bald_macho_live_state::index::names as index_names;
use bald_macho_types::{
    CPU_TYPE_ARM64, MH_MAGIC_64, MH_OBJECT, MH_SUBSECTIONS_VIA_SYMBOLS, N_EXT, N_SECT, Nlist64, RelocationInfo,
};

#[test]
fn reached_names_expand_once_without_consuming_unreached_names() {
    let mut data = [0u8; 64];
    Le::put_at::<u32>(&mut data, 0, MH_MAGIC_64);
    Le::put_at(&mut data, 4, CPU_TYPE_ARM64);
    Le::put_at::<u32>(&mut data, 12, MH_OBJECT);
    Le::put_at(&mut data, 24, MH_SUBSECTIONS_VIA_SYMBOLS);
    let strings = b"\0shared\0unused\0entry\0";
    data[32..32 + strings.len()].copy_from_slice(strings);
    let mut object = parse_bytes("shared-definitions.o".into(), &data).unwrap();
    object.strtab_off = 32;
    object.strtab_len = strings.len();
    object.sections = (0..6)
        .map(|index| MachoSection {
            alignment_offset: 0,
            input_section: InputSectionId::from_usize_unchecked(index),
            segname: bald_macho_section_name::SectionName::literal("__TEXT"),
            sectname: bald_macho_section_name::SectionName::literal("__text"),
            addr: 0,
            size: 4,
            offset: 0,
            align_pow2: 2,
            flags: 0,
            relocs: vec![],
            extras: None,
        })
        .collect();
    object.symbols = [(1, 0), (1, 3), (1, 4), (15, 2), (8, 6)]
        .into_iter()
        .map(|(n_strx, n_sect)| Nlist64 {
            n_strx,
            n_type: N_EXT | if n_sect == 0 { 0 } else { N_SECT },
            n_sect,
            n_desc: 0,
            n_value: 0,
        })
        .collect();
    object.sym_sect = [0, 3, 2, 1, 5].map(InputSectionId::from_usize_unchecked).to_vec();
    let named = |symbol: u32| RelocationInfo { r_address: 0, r_info: (1 << 27) | symbol };
    let local = |ordinal| RelocationInfo { r_address: 0, r_info: ordinal };
    // The first section is dead. Its references must neither keep their
    // targets alive nor consume the shared name before a live reference.
    object.sections[0].relocs = vec![named(0), named(4)];
    object.sections[1].relocs = vec![named(0), named(0), local(5)];
    object.sections[3].relocs = vec![local(2)]; // cycle back to the entry
    object.sections[4].relocs = vec![named(0)]; // same name, another source
    // Symbol indices are object-local: index zero names "shared" above
    // but "unused" here. Only the second section shares a live name.
    let mut other = parse_bytes("other-definitions.o".into(), &data).unwrap();
    other.strtab_off = 32;
    other.strtab_len = strings.len();
    other.sections = (0..2)
        .map(|index| MachoSection {
            alignment_offset: 0,
            input_section: InputSectionId::from_usize_unchecked(index),
            segname: bald_macho_section_name::SectionName::literal("__TEXT"),
            sectname: bald_macho_section_name::SectionName::literal("__text"),
            addr: 0,
            size: 4,
            offset: 0,
            align_pow2: 2,
            flags: 0,
            relocs: vec![],
            extras: None,
        })
        .collect();
    other.symbols = vec![object.symbols[4], object.symbols[1]];
    other.symbols[0].n_sect = 1;
    other.symbols[1].n_sect = 2;
    other.sym_sect = [0, 1].map(InputSectionId::from_usize_unchecked).to_vec();
    let objects = [object, other];
    let (mut names, object_names) = index_names(&objects);
    // The shared index also contains names with no object definition,
    // such as dylib exports. They must not introduce any roots.
    names.intern_unchecked(b"imported_only");
    for root in [b"entry".as_slice(), b"shared".as_slice()] {
        let live = bald_test_support_par::par(|par| {
            compute_with_edges(
                par,
                &objects,
                &[root],
                false,
                (&names, &object_names),
                bald_test_support_par::par(|par| unwind_edges(par, &objects)),
            )
        });
        // "shared" is defined in sections 3 and 2 here and once in the
        // other object; only the definition resolution chooses, the
        // first (section 3), is reached through the name.
        for (section, expected) in [false, true, false, true, true, false].into_iter().enumerate() {
            assert_eq!(live.get(AtomId::from_indices_unchecked(0, section)), Some(expected));
        }
        let taken_name = |name: &[u8]| live.name_is_referenced(names.find(name).unwrap());
        assert!(taken_name(b"shared"));
        assert!(!taken_name(b"unused"));
        assert_eq!(live.sections[1], [false, false]);
    }
    let live = bald_test_support_par::par(|par| compute(par, &objects, &[], false));
    assert!(live.sections.iter().flatten().all(|&value| !value));
    let live = bald_test_support_par::par(|par| {
        compute_with_edges(
            par,
            &objects,
            &[b"imported_only"],
            false,
            (&names, &object_names),
            bald_test_support_par::par(|par| unwind_edges(par, &objects)),
        )
    });
    assert!(live.sections.iter().flatten().all(|&value| !value));
}

#[test]
fn wide_cycles_and_live_support_match_the_breadth_first_walk() {
    use bald_macho_live::compute_rooted;
    use bald_macho_live_roots::Globals;
    use bald_macho_types::{S_ATTR_LIVE_SUPPORT, S_ATTR_NO_DEAD_STRIP};
    use rayon::ThreadPoolBuilder;

    let mut data = [0u8; 32];
    Le::put_at::<u32>(&mut data, 0, MH_MAGIC_64);
    Le::put_at(&mut data, 4, CPU_TYPE_ARM64);
    Le::put_at::<u32>(&mut data, 12, MH_OBJECT);
    Le::put_at(&mut data, 24, MH_SUBSECTIONS_VIA_SYMBOLS);
    let mut object = parse_bytes("fanout.o".into(), &data).unwrap();
    let local = |index: usize| RelocationInfo { r_address: 0, r_info: index as u32 + 1 };
    // One root fans out beyond the split threshold. Its children share
    // a tail and cycle back. The last two support atoms activate in
    // successive rounds, while the isolated cycle stays dead.
    object.sections = (0..1030)
        .map(|index| {
            let (flags, relocs) = match index {
                0 => (S_ATTR_NO_DEAD_STRIP, (1..=512).map(local).collect()),
                1..=512 => (0, vec![local(index + 512), local(1025), local(0)]),
                513..=1024 => (0, vec![local(index - 512), local(1025)]),
                1025 => (0, vec![local(0)]),
                1026 | 1027 => (S_ATTR_LIVE_SUPPORT, vec![local(index - 1)]),
                1028 => (0, vec![local(1029)]),
                _ => (0, vec![local(1028)]),
            };
            MachoSection {
                alignment_offset: 0,
                input_section: InputSectionId::from_usize_unchecked(index),
                segname: bald_macho_section_name::SectionName::literal("__TEXT"),
                sectname: bald_macho_section_name::SectionName::literal("__text"),
                addr: 0,
                size: 4,
                offset: 0,
                align_pow2: 2,
                flags,
                relocs,
                extras: None,
            }
        })
        .collect();
    let objects = [object];
    let (names, object_names) = index_names(&objects);
    for workers in [1, 4] {
        let pool = ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        bald_test_support_par::install(&pool, |par| {
            let run = |parents| {
                compute_rooted(
                    par,
                    &objects,
                    &[],
                    Globals { all: false, exported: None, auto_hidden: false },
                    (&names, &object_names),
                    unwind_edges(par, &objects),
                    parents,
                    &[],
                )
            };
            let diagnostic = run(true);
            let live = run(false);
            assert_eq!(live.sections[0], diagnostic.sections[0]);
            assert!(live.sections[0][..1028].iter().all(|&marked| marked));
            assert_eq!(live.sections[0][1028..], [false; 2]);
            assert!(live.parents.is_none());
            let parent = diagnostic.parent(AtomId::from_indices_unchecked(0, 1025)).unwrap();
            assert!((1..=512).contains(&parent.section().index()));
        });
    }
}

/// A chain of support atoms joins one link per round. Asked of every atom in
/// each round, a long one took minutes.
#[test]
fn chained_live_support_matches_the_rounds() {
    use bald_macho_live::compute_rooted;
    use bald_macho_live_roots::Globals;
    use bald_macho_types::{S_ATTR_LIVE_SUPPORT, S_ATTR_NO_DEAD_STRIP};

    let mut data = [0u8; 64];
    Le::put_at::<u32>(&mut data, 0, MH_MAGIC_64);
    Le::put_at(&mut data, 4, CPU_TYPE_ARM64);
    Le::put_at::<u32>(&mut data, 12, MH_OBJECT);
    Le::put_at(&mut data, 24, MH_SUBSECTIONS_VIA_SYMBOLS);
    let strings = b"\0first\0second\0";
    data[32..32 + strings.len()].copy_from_slice(strings);
    let local = |index: usize| RelocationInfo { r_address: 0, r_info: index as u32 + 1 };
    let named = |symbol: u32| RelocationInfo { r_address: 0, r_info: (1 << 27) | symbol };
    let live = |links: usize, parents: bool| {
        let mut object = parse_bytes("support.o".into(), &data).unwrap();
        object.strtab_off = 32;
        object.strtab_len = strings.len();
        // Two names no object defines.
        object.symbols =
            [1, 7].map(|n_strx| Nlist64 { n_strx, n_type: N_EXT, n_sect: 0, n_desc: 0, n_value: 0 }).to_vec();
        object.sym_sect = [0, 0].map(InputSectionId::from_usize_unchecked).to_vec();
        let support = S_ATTR_LIVE_SUPPORT;
        let mut sections = vec![(S_ATTR_NO_DEAD_STRIP, vec![])];
        // The chain runs both against and along the section order; its end
        // keeps an ordinary atom, which names `first`.
        sections.extend((1..links).map(|index| (support, vec![local(index + 1), local(index - 1)])));
        sections.push((support, vec![local(links - 1), local(links + 1)]));
        sections.push((0, vec![named(0)]));
        // Woken by name, in turn: the first by `first`, the second by `second`.
        sections.push((support, vec![named(1)]));
        sections.push((support, vec![named(0), named(1)]));
        // Support atoms that only refer to each other stay dead.
        sections.push((support, vec![local(links + 5)]));
        sections.push((support, vec![local(links + 4)]));
        object.sections = (sections.into_iter().enumerate())
            .map(|(index, (flags, relocs))| MachoSection {
                alignment_offset: 0,
                input_section: InputSectionId::from_usize_unchecked(index),
                segname: bald_macho_section_name::SectionName::literal("__DATA"),
                sectname: bald_macho_section_name::SectionName::literal("__support"),
                addr: 0,
                size: 4,
                offset: 0,
                align_pow2: 2,
                flags,
                relocs,
                extras: None,
            })
            .collect();
        let objects = [object];
        let (names, object_names) = index_names(&objects);
        let live = bald_test_support_par::par(|par| {
            compute_rooted(
                par,
                &objects,
                &[],
                Globals { all: false, exported: None, auto_hidden: false },
                (&names, &object_names),
                unwind_edges(par, &objects),
                parents,
                &[],
            )
        });
        live.sections[0].to_vec()
    };
    for links in [1, 2, 3, 4, 5, 60, 100_000] {
        let marks = live(links, false);
        assert!(marks[..links + 4].iter().all(|&marked| marked), "{links}");
        assert_eq!(marks[links + 4..], [false; 2]);
        assert_eq!(marks, live(links, true));
    }
}

/// The parents that `-why_live` prints are those of a walk that asks every
/// waiting support atom again in each round.
#[test]
fn support_atoms_that_wait_keep_the_parents_of_the_rounds() {
    use bald_macho_live::compute_rooted;
    use bald_macho_live_roots::Globals;
    use bald_macho_types::{S_ATTR_LIVE_SUPPORT, S_ATTR_NO_DEAD_STRIP};
    use rayon::ThreadPoolBuilder;

    let mut data = [0u8; 32];
    Le::put_at::<u32>(&mut data, 0, MH_MAGIC_64);
    Le::put_at(&mut data, 4, CPU_TYPE_ARM64);
    Le::put_at::<u32>(&mut data, 12, MH_OBJECT);
    Le::put_at(&mut data, 24, MH_SUBSECTIONS_VIA_SYMBOLS);
    let pool = ThreadPoolBuilder::new().num_threads(1).build().unwrap();
    let mut state = 1u64;
    let mut random = |below: usize| {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
        (state >> 33) as usize % below
    };
    let mut longest = 0;
    for case in 0..300 {
        let count = 2 + random(120);
        // Section 0 is the root. Most references of support atoms go to a neighbor, for long waits.
        let graph: Vec<(bool, Vec<usize>)> = (0..count)
            .map(|at| {
                let support = at != 0 && random(4) != 0;
                let targets = (0..1 + random(2)).map(|_| match random(8) {
                    0 => random(count),
                    _ => (at + 1 + 2 * random(2)).min(count - 1),
                });
                let targets = targets.collect();
                (support, if case % 2 == 0 && at == 0 { vec![count - 1] } else { targets })
            })
            .collect();
        let mut live = vec![false; count];
        let mut parents = vec![None; count];
        let mut frontier = vec![0];
        live[0] = true;
        let mut rounds = 0;
        while !frontier.is_empty() {
            rounds += 1;
            while !frontier.is_empty() {
                let mut next = Vec::new();
                for at in frontier {
                    for &target in &graph[at].1 {
                        if !std::mem::replace(&mut live[target], true) {
                            parents[target] = Some(at);
                            next.push(target);
                        }
                    }
                }
                frontier = next;
            }
            let waits = |at: &usize| !live[*at] && graph[*at].0 && graph[*at].1.iter().any(|&target| live[target]);
            frontier = (0..count).filter(waits).collect();
            frontier.iter().for_each(|&at| live[at] = true);
        }
        longest = longest.max(rounds);

        let mut object = parse_bytes("support.o".into(), &data).unwrap();
        object.sections = (graph.iter().enumerate())
            .map(|(index, (support, targets))| MachoSection {
                alignment_offset: 0,
                input_section: InputSectionId::from_usize_unchecked(index),
                segname: bald_macho_section_name::SectionName::literal("__DATA"),
                sectname: bald_macho_section_name::SectionName::literal("__support"),
                addr: 0,
                size: 4,
                offset: 0,
                align_pow2: 2,
                flags: match (index, support) {
                    (0, _) => S_ATTR_NO_DEAD_STRIP,
                    (_, true) => S_ATTR_LIVE_SUPPORT,
                    (_, false) => 0,
                },
                relocs: targets.iter().map(|&t| RelocationInfo { r_address: 0, r_info: t as u32 + 1 }).collect(),
                extras: None,
            })
            .collect();
        let objects = [object];
        let (names, object_names) = index_names(&objects);
        bald_test_support_par::install(&pool, |par| {
            let found = compute_rooted(
                par,
                &objects,
                &[],
                Globals { all: false, exported: None, auto_hidden: false },
                (&names, &object_names),
                unwind_edges(par, &objects),
                true,
                &[],
            );
            assert_eq!(found.sections[0], live[..], "{graph:?}");
            for (at, parent) in parents.iter().enumerate() {
                let found = found.parent(AtomId::from_indices_unchecked(0, at)).map(|atom| atom.section().index());
                assert_eq!(found, *parent, "{at} of {graph:?}");
            }
        });
    }
    assert!(longest > 8, "{longest}");
}
