//! AMDGCN ELF code objects, their target IDs and relocation fields.

/// LDS declarations carry an alignment and a size, without file storage.
pub const SHN_AMDGPU_LDS: u16 = 0xff00;

macro_rules! relocations {
    ($($name:ident = $value:literal),+ $(,)?) => {
        $(pub const $name: u32 = $value;)+
        pub fn rtype_name(rtype: u32) -> String {
            match rtype {
                $($value => stringify!($name).to_owned(),)+
                _ => format!("R_AMDGPU_<{rtype}>"),
            }
        }
    };
}

relocations! {
    R_AMDGPU_NONE = 0,
    R_AMDGPU_ABS32_LO = 1,
    R_AMDGPU_ABS32_HI = 2,
    R_AMDGPU_ABS64 = 3,
    R_AMDGPU_REL32 = 4,
    R_AMDGPU_REL64 = 5,
    R_AMDGPU_ABS32 = 6,
    R_AMDGPU_GOTPCREL = 7,
    R_AMDGPU_GOTPCREL32_LO = 8,
    R_AMDGPU_GOTPCREL32_HI = 9,
    R_AMDGPU_REL32_LO = 10,
    R_AMDGPU_REL32_HI = 11,
    R_AMDGPU_RELATIVE64 = 13,
    R_AMDGPU_REL16 = 14,
}

/// How a static relocation obtains its target. RELATIVE64 is only an
/// output relocation for the loader.
#[derive(Clone, Copy)]
pub enum Expr {
    Absolute,
    Pc,
    GotPc,
}

pub const fn expression(kind: u32) -> Option<Expr> {
    match kind {
        R_AMDGPU_ABS32 | R_AMDGPU_ABS64 | R_AMDGPU_ABS32_LO | R_AMDGPU_ABS32_HI => Some(Expr::Absolute),
        R_AMDGPU_REL32 | R_AMDGPU_REL32_LO | R_AMDGPU_REL32_HI | R_AMDGPU_REL64 | R_AMDGPU_REL16 => Some(Expr::Pc),
        R_AMDGPU_GOTPCREL | R_AMDGPU_GOTPCREL32_LO | R_AMDGPU_GOTPCREL32_HI => Some(Expr::GotPc),
        _ => None,
    }
}

/// Relocations replace the whole field. A branch immediate occupies just
/// the first two bytes of a four-byte instruction.
pub const fn width(kind: u32) -> usize {
    match kind {
        R_AMDGPU_REL16 => 2,
        R_AMDGPU_ABS64 | R_AMDGPU_REL64 => 8,
        _ if expression(kind).is_some() => 4,
        _ => 0,
    }
}

const MACH: u32 = 0xff;
const XNACK: u32 = 0x300;
const SRAM_ECC: u32 = 0xc00;
const GENERIC_VERSION: u32 = 0xff00_0000;

/// Merge the target ID of the selected objects. The HSA ABI byte is the
/// code object version minus two. Before v4 the feature bits were booleans.
/// In v4+ a pair of bits encodes unsupported, any, off or on. Only "any"
/// can specialize to a different supported setting.
pub fn merge_flags<'a>(mut inputs: impl Iterator<Item = (&'a str, u8, u32)>) -> Result<(u8, u32), String> {
    let Some((first, abi, flags)) = inputs.next() else {
        return Ok((0, 0));
    };
    let mut flags = match abi {
        0 | 1 => flags,
        2 | 3 => flags & (MACH | XNACK | SRAM_ECC),
        4 => flags & (MACH | XNACK | SRAM_ECC | GENERIC_VERSION),
        _ => return Err(format!("unknown abi version: {abi} in {first}")),
    };
    for (name, version, next) in inputs {
        if version != abi {
            return Err(format!("incompatible ABI version: {name}"));
        }
        if next == flags {
            continue;
        }
        if abi < 2 {
            return Err(format!("incompatible e_flags: {name}"));
        }
        if (next ^ flags) & MACH != 0 {
            return Err(format!("incompatible mach: {name}"));
        }
        if abi == 4 && (next ^ flags) & GENERIC_VERSION != 0 {
            return Err(format!("incompatible generic version: {name}"));
        }
        for (mask, any, feature) in [(XNACK, 0x100, "xnack"), (SRAM_ECC, 0x400, "sramecc")] {
            let (left, right) = (flags & mask, next & mask);
            if left == right {
                continue;
            }
            if left == 0 || right == 0 || (left != any && right != any) {
                return Err(format!("incompatible {feature}: {name}"));
            }
            if left == any {
                flags = (flags & !mask) | right;
            }
        }
    }
    Ok((abi, flags))
}

#[cfg(test)]
mod tests {
    use super::merge_flags;

    #[test]
    fn pre_v4_flags_must_match_exactly() {
        for abi in 0..=1 {
            let first = ("a", abi, 0x32c);
            assert_eq!(merge_flags([first, first].into_iter()), Ok((abi, 0x32c)));
            assert_eq!(merge_flags([first, ("b", abi, 0x12c)].into_iter()).unwrap_err(), "incompatible e_flags: b");
        }
        assert_eq!(merge_flags([].into_iter()), Ok((0, 0)));
        assert!(merge_flags([("a", 5, 0)].into_iter()).unwrap_err().contains("unknown abi version"));
    }

    #[test]
    fn supported_features_specialize_independently_in_either_order() {
        for abi in 2..=4 {
            let a = ("off-xnack", abi, 0x63f);
            let b = ("on-ecc", abi, 0xd3f);
            let any = ("any", abi, 0x53f);
            for order in [[a, b, any], [any, a, b], [b, any, a]] {
                assert_eq!(merge_flags(order.into_iter()), Ok((abi, 0xe3f)));
            }
            for (file, flags, feature) in
                [(a, 0x73f, "xnack"), (b, 0x93f, "sramecc"), (any, 0x43f, "xnack"), (any, 0x13f, "sramecc")]
            {
                let other = ("other", abi, flags);
                for order in [[file, other], [other, file]] {
                    assert!(merge_flags(order.into_iter()).unwrap_err().contains(feature));
                }
            }
        }
    }

    #[test]
    fn only_v6_merges_the_generic_target_version() {
        let flags = 0x0200_053f;
        let inputs = |abi| [("a", abi, flags), ("b", abi, flags + (1 << 24))].into_iter();
        assert_eq!(merge_flags(inputs(3)), Ok((3, 0x53f)));
        assert_eq!(merge_flags(inputs(4)).unwrap_err(), "incompatible generic version: b");
        assert_eq!(merge_flags([("a", 4, flags | (1 << 16))].into_iter()), Ok((4, flags)));
    }
}
