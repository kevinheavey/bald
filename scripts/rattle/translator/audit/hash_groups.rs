// Compiled inside the real control module so the driver can exercise
// crate-private group and mask operations without changing their visibility.
#[repr(align(16))]
struct Block([Tag; 48]);

#[inline(never)]
fn lookup(source: *const Tag, key: u8) -> u16 {
    unsafe { Group::load(source).match_tag(Tag(key)).0 }
}

#[inline(never)]
fn convert(p: *const Tag, q: *mut Tag) {
    unsafe {
        let group = Group::load_aligned(p);
        group.convert_special_to_empty_and_full_to_deleted().store_aligned(q);
    }
}

pub(crate) fn check() {
    assert_eq!(Group::WIDTH, 16);
    let empty = Group::static_empty();
    assert_eq!(empty.as_ptr().align_offset(16), 0);
    assert_eq!(unsafe { Group::load_aligned(empty.as_ptr()) }.match_empty().0, 65535);
    let mut cases = 0usize;
    let mut source = Block([Tag::EMPTY; 48]);
    for x in 0..256usize {
        for i in 0..48usize {
            source.0[i] = Tag((x + i * 73) as u8);
        }
        let mut out = Block([Tag(31); 48]);
        let base = source.0.as_ptr();
        unsafe {
            convert(base.add(16), out.0.as_mut_ptr().add(16));
        }
        for i in 0..48usize {
            let expected = if i < 16 || i >= 32 {
                31
            } else if source.0[i].0 >= 128 {
                255
            } else {
                128
            };
            assert_eq!(out.0[i].0, expected);
        }
        for b in 0..256usize {
            let offset = b % 16;
            let p = unsafe { base.add(offset) };
            let group = unsafe { Group::load(p) };
            let mut matched = 0u16;
            let mut special = 0u16;
            let mut empty = 0u16;
            for lane in 0..16 {
                let tag = source.0[offset + lane].0;
                if tag == b as u8 {
                    matched |= 1 << lane;
                }
                if tag >= 128 {
                    special |= 1 << lane;
                }
                if tag == 255 {
                    empty |= 1 << lane;
                }
            }
            assert_eq!(lookup(p, b as u8), matched);
            assert_eq!(group.match_empty().0, empty);
            assert_eq!(group.match_empty_or_deleted().0, special);
            assert_eq!(group.match_full().0, !special);
            cases += 1;
        }
    }
    println!("{cases}");
}
