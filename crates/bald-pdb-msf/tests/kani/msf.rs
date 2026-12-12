#[kani::proof]
#[kani::unwind(17)]
fn ownership_is_union_of_metadata_and_streams() {
    let map: u32 = kani::any();
    let dirs: [u32; 2] = kani::any();
    let streams: [u32; 3] = kani::any();
    let p = kani::any_where(|&i: &u32| i < 16);
    let owned = super::owned_pages(16, 8, map, &dirs, streams.iter());
    assert_eq!(owned.len(), 16);
    assert_eq!(
        owned[p as usize],
        matches!(p, 0 | 1 | 2 | 9 | 10) || map == p || dirs.contains(&p) || streams.contains(&p)
    );
    kani::cover!(p == 15 && streams[0] == p && dirs[1] == p, "aliased pages");
}
