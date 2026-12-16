/// GNU ld's `--enable-auto-image-base` for a 64-bit DLL: a hash of the
/// output name as the command line gave it, in 64 KiB steps above
/// 0x1c0000000 (or `start`, i386's `--enable-auto-image-base=VALUE`), so
/// DLLs built alike rarely ask for the same base.
pub fn auto_image_base(output: &str, i386: bool, start: Option<u64>) -> u64 {
    let mut hash: u64 = 0;
    let mut len: u64 = 0;
    for &c in output.as_bytes() {
        let c = u64::from(c);
        hash = hash.wrapping_add(c + (c << 17));
        hash ^= hash >> 2;
        len += 1;
    }
    hash = hash.wrapping_add(len + (len << 17));
    hash ^= hash >> 2;
    base_from_hash(hash, i386, start)
}

fn base_from_hash(hash: u64, i386: bool, start: Option<u64>) -> u64 {
    // PE32 ImageBase arithmetic wraps at the width of the output field.
    if i386 {
        let base = std::num::Wrapping(start.unwrap_or(0x6150_0000) as u32);
        u64::from((base + std::num::Wrapping((hash as u32) << 16 & 0x0ffc_0000)).0)
    } else {
        start.unwrap_or(0x1_c000_0000).wrapping_add((hash << 16) & 0x1_ffff_0000)
    }
}

/// Header-relative names are strong linker definitions, including weak uses.
pub fn is_symbol(name: &[u8]) -> bool {
    matches!(name, b"__ImageBase" | b"___ImageBase" | b"__image_base__")
}

#[cfg(test)]
mod tests {
    #[test]
    fn auto_image_base_matches_gnu_ld() {
        // Bases x86_64-w64-mingw32-ld 2.42 gave these output names.
        assert_eq!(super::auto_image_base("nd-ld.dll", false, None), 0x3_8404_0000);
        assert_eq!(super::auto_image_base("/tmp/mingw/sub-name.dll", false, None), 0x3_b4a6_0000);
        // i686-w64-mingw32-ld 2.42, without and with a start.
        assert_eq!(super::auto_image_base("a.dll", true, None), 0x6628_0000);
        assert_eq!(super::auto_image_base("a.dll", true, Some(0x6000_0000)), 0x64d8_0000);
        assert_eq!(super::auto_image_base("a.dll", true, Some(0xffff_f000)), 0x04d7_f000);
    }
}

// Treat the completed hash as unconstrained. Check the exact slot and
// field truncation independently of the name length or character set.
#[cfg(kani)]
#[kani::proof]
fn automatic_base_matches_every_final_hash() {
    let (hash, i386, start): (u64, bool, Option<u64>) = kani::any();
    let base = base_from_hash(hash, i386, start);
    let (origin, offset) = if i386 {
        (start.unwrap_or(0x6150_0000), (hash / 4 % 1024) * 262_144)
    } else {
        (start.unwrap_or(0x1_c000_0000), (hash % 131_072) * 65_536)
    };
    let exact = u128::from(origin) + u128::from(offset);
    let expected = if i386 { u64::from(exact as u32) } else { exact as u64 };
    assert!(base == expected);
    kani::cover!(i386 && exact > u128::from(u32::MAX) && offset == 0x0ffc_0000, "last PE32 slot wraps");
    kani::cover!(!i386 && exact > u128::from(u64::MAX), "PE32+ wraps");
}
