// Inserted into a private build of bald-gc-mark. All helpers borrow state.
fn gc_id(s: InputSectionId) -> u64 {
    (u64::from(s.file().get()) << 32) | u64::from(s.section().get())
}

fn gc_graph(
    stage: usize,
    files: &[FileRef],
    (pre, targets, rings): (&GcPre, &[&[GcTarget]], &[GroupRing]),
    fdes: &ArmedFdes,
    live: &Live,
) {
    for (f, file) in files.iter().enumerate() {
        for s in 0..file.sections.len() {
            let from = InputSectionId::from_usize_unchecked(f, s);
            if live.get(from) {
                eprintln!("GC {stage} 2 {}", gc_id(from));
            }
            let graph = pre.per_file[f];
            let edges = &graph.edges()[graph.offsets()[s] as usize..graph.offsets()[s + 1] as usize];
            for edge in edges {
                let target = match edge.global_index() {
                    Some(i) => targets[f].get(i).and_then(|t| t.section()),
                    None => Some(InputSectionId::new(from.file(), SectionId::from_u32(edge.word()))),
                };
                if let Some(to) = target {
                    eprintln!("GC {stage} 1 {} {}", gc_id(from), gc_id(to));
                }
            }
            if let Some(next) = rings[f].next(from.section()) {
                let to = InputSectionId::new(from.file(), next);
                eprintln!("GC {stage} 1 {} {}", gc_id(from), gc_id(to));
            }
        }
    }
    for group in &fdes.groups {
        for fde in &group.fdes {
            let a = fde.lsda_start as usize;
            for &target in &group.lsdas[a..a + fde.lsda_len as usize] {
                eprintln!("GC {stage} 1 {} {}", gc_id(fde.func), gc_id(target));
            }
        }
    }
}

fn gc_discard(stage: usize, files: &[FileRef], masks: &[Option<Vec<bool>>], pre: &GcPre) {
    for (f, file) in files.iter().enumerate() {
        for (s, h) in file.sections.iter().enumerate() {
            let x = gc_id(InputSectionId::from_usize_unchecked(f, s));
            if stage == 0 {
                eprintln!("GC 2 0 {x}");
                if pre.collectable[f].get(s / 64).is_some_and(|w| w & (1 << (s % 64)) != 0) {
                    eprintln!("GC 2 1 {x}");
                }
                let p = h.sh_link as usize;
                if h.sh_flags & bald_elf_types::SHF_LINK_ORDER != 0 && p != 0 && p < file.sections.len() {
                    eprintln!("GC 2 2 {} {x}", gc_id(InputSectionId::from_usize_unchecked(f, p)));
                }
            }
            if masks[f].as_ref().is_some_and(|m| m[s]) {
                eprintln!("GC 3 {stage} {x}");
            }
        }
    }
}
