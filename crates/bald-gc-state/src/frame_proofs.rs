use bald_elf_types::{SHF_ALLOC, SHT_PROGBITS};
use bald_input_types::InputSectionId;

// One object, no relocations. Supply the same header, liveness and
// collectability fields read by the GNU sweep. No workers or global
// symbol resolution are needed for this fixture.
mod bald_par {
    pub struct Par;
}
mod bald_resolve_types {
    pub struct Resolution<'a>(pub std::marker::PhantomData<&'a ()>);
}
pub struct GcPre {
    collectable: [[u64; 1]; 1],
}
pub struct Live([bool; 4]);
impl Live {
    fn get(&self, id: InputSectionId) -> bool {
        assert_eq!(id.file().index(), 0);
        self.0[id.section().index()]
    }
}
#[derive(Clone, Copy)]
struct Header {
    sh_flags: u64,
    sh_type: u32,
    name: &'static [u8],
}
struct Named;
impl Named {
    fn named(&self) -> bool {
        true
    }
}
pub struct Object {
    sections: [Header; 4],
    sec_class: [Named; 4],
}
type FileRef<'a> = &'a Object;

impl Object {
    fn section_name(&self, header: &Header) -> &[u8] {
        header.name
    }
}
include!("script_frames.rs");

// With no incoming references the debug graph discards all candidates.
fn sweep_metadata(
    _: &bald_par::Par,
    pre: &GcPre,
    live: &Live,
    files: &[FileRef<'_>],
    _: &bald_resolve_types::Resolution<'_>,
    discarded: &mut [Option<Vec<bool>>],
) {
    let mut candidates = Vec::new();
    mark_debug_candidates(&files[0], 0, pre, live, discarded, &mut candidates);
    for section in candidates {
        assert_eq!(section.section().index(), 2);
        discarded[0].as_mut().unwrap()[2] = true;
    }
}

#[kani::proof]
#[kani::unwind(12)]
fn frame_pruning_precedes_debug_ownership() {
    let (prune, frame, code, debug, eligible): (bool, bool, bool, bool, bool) = kani::any();
    let (suffix, header, collect_header): (bool, bool, bool) = kani::any();
    let [old_frame, old_code, old_debug, old_header] = kani::any::<[bool; 4]>();
    let object = Object {
        sections: [
            Header {
                sh_flags: SHF_ALLOC,
                sh_type: SHT_PROGBITS,
                name: if suffix { b".eh_frame.foo" } else { b".eh_frame" },
            },
            Header { sh_flags: SHF_ALLOC, sh_type: SHT_PROGBITS, name: b".text" },
            Header { sh_flags: 0, sh_type: SHT_PROGBITS, name: b".debug_info" },
            Header { sh_flags: SHF_ALLOC, sh_type: SHT_PROGBITS, name: b".eh_frame_hdr" },
        ],
        sec_class: [Named, Named, Named, Named],
    };
    let policy = if prune { FramePolicy::PruneUnrooted } else { FramePolicy::Retain };
    let pre = GcPre { collectable: [[u64::from(eligible) << 1 | u64::from(collect_header) << 3]] };
    let mut discarded = [Some(vec![old_frame, old_code, old_debug, old_header])];
    sweep_gnu(
        &bald_par::Par,
        &pre,
        &Live([frame, code, debug, header]),
        &[&object],
        &bald_resolve_types::Resolution(std::marker::PhantomData),
        &mut discarded,
        policy,
    );
    let mask = discarded[0].as_ref().unwrap();
    let kept_frame = !old_frame && (!prune || frame);
    let kept_code = !old_code && (code || !eligible);
    // The header also shares the prefix but follows ordinary alloc liveness.
    let kept_header = !old_header && (header || !collect_header);
    let keep = !old_debug && (debug || kept_frame || kept_code || kept_header);
    assert!(mask[0] == !kept_frame);
    assert_eq!(mask[1], old_code);
    assert!(mask[2] == !keep);
    assert_eq!(mask[3], old_header);
    kani::cover!(prune && suffix && !frame && !old_frame && !keep, "suffixed frame loses ownership");
    kani::cover!(
        prune && !header && !debug && !kept_code && !kept_frame && keep,
        "unswept frame header is the sole owner"
    );
    kani::cover!(prune && !old_frame && !old_debug && !old_code && !keep, "lost frame was the only owner");
    kani::cover!(prune && frame && !kept_code && !kept_header && !debug && keep, "rooted frame retains debug info");
    kani::cover!(prune && !frame && !old_frame && !kept_header && !debug && keep, "live code still retains debug info");
    kani::cover!(!prune && !frame && !kept_code && !kept_header && !debug && keep, "ordinary script retains the frame");
}
