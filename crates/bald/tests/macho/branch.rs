use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_macho::image::read_at_vmaddr;

/// Where the branch at `at` ends up: through a `b`/`bl`, then through the
/// `adrp`/`add`/`br x16` thunk it lands on, if any.
pub fn arm64_branch_destination(image: &[u8], at: u64) -> u64 {
    let word = |at: u64| Le::get_at::<u32>(&read_at_vmaddr(image, at, 4).unwrap(), 0);
    let branch = word(at);
    assert_eq!(branch & 0x7c00_0000, 0x1400_0000, "no branch at {at:#x}");
    let target = at.wrapping_add_signed((i64::from(branch << 6) as i32 as i64) >> 4);
    let (adrp, add, br) = (word(target), word(target + 4), word(target + 8));
    if adrp & 0x9f00_001f != 0x9000_0010 || br != 0xd61f_0200 {
        return target;
    }
    let pages = (((adrp >> 5) & 0x7ffff) << 2 | (adrp >> 29) & 3) as i64;
    let page = (target & !0xfff).wrapping_add_signed((pages << 43) >> 31);
    page + u64::from((add >> 10) & 0xfff)
}
