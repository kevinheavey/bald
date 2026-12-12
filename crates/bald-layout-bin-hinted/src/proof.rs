use super::{HintedName, HintedSections, NAMES, OutSecs, OutputSectionId};
// Model the one primary binding that populated the cache.
thread_local! {
    static KEY: std::cell::Cell<&'static [u8]> = const { std::cell::Cell::new(&[]) };
}
#[allow(dead_code, reason = "called through kani::stub")]
fn primary_binding(_: &OutSecs, name: &[u8]) -> Option<OutputSectionId> {
    std::ptr::eq(KEY.get(), name).then_some(OutputSectionId::from_u32(0))
}

#[kani::proof]
#[kani::stub(OutSecs::primary_section, primary_binding)]
#[kani::unwind(2)]
fn hinted_lookup_matches_ordinary_lookup() {
    let index = kani::any_where(|i: &usize| *i < NAMES.len());
    let name = HintedName::from_output(NAMES[index]).unwrap();
    KEY.set(name.bytes());
    let mut out = std::mem::ManuallyDrop::new(OutSecs::default());
    let id = OutputSectionId::from_u32(0);
    out.secs.push(bald_layout_section_init::empty_section(name.bytes(), 0, 1));
    let mut cache = HintedSections::new();
    cache.0[name.index()] = Some(id);
    let (previous, incoming, flags, occupied): (u32, u32, u64, bool) = kani::any();
    out.secs[id].sh_type = previous;
    out.secs[id].flags = flags;
    if occupied {
        out.secs[id].inputs.add_ordinary();
    }
    let hit = cache.hit(&out, name, incoming);
    assert_eq!(hit.is_some(), incoming == previous);
    kani::cover!(hit.is_some() && occupied, "a populated cached section can be reused");
    kani::cover!(hit.is_none() && occupied, "a type change can require ordinary lookup");
    if let Some(hit) = hit {
        let reference = out.get_sec_for(name.bytes(), kani::any(), incoming, true);
        assert_eq!(hit, reference);
        assert_eq!(out.secs.len(), 1);
        assert_eq!(out.secs[hit].sh_type, previous);
        assert_eq!(out.secs[hit].flags, flags);
        assert_eq!(out.secs[hit].inputs.any(), occupied);
    }
}
