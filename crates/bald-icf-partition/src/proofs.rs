#[kani::proof]
#[kani::unwind(5)]
fn collisions_preserve_earliest_class() {
    let keys: [u8; 4] = kani::any();
    let mask = u8::from(kani::any::<bool>());
    let mut heads = [u32::MAX; 2];
    let mut next = [u32::MAX; 4];
    let mut count = 0;
    let mut unique = 0;
    let mut classes = [0u32; 4];
    for i in 0..4 {
        let head = &mut heads[usize::from(keys[i] & mask)];
        let id = super::representative(i, head, &mut next, &mut count, &|a, b| keys[a] == keys[b]);
        classes[i] = id;
        let first = (0..=i).find(|&j| keys[j] == keys[i]).unwrap();
        assert_eq!(id as usize, first);
        unique += usize::from(first == i);
        for j in 0..i {
            assert_eq!(classes[j] == id, keys[j] == keys[i]);
        }
    }
    assert_eq!(count, unique);
    kani::cover!(mask == 0 && unique == 3 && classes[3] == 0, "third link in one bucket");
}
