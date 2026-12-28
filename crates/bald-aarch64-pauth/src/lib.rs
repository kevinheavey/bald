bald_indexed_names::define_relocations! {
    pub fn relocation_name;
    pub R_AARCH64_AUTH_ABS64 = 580,
    pub R_AARCH64_AUTH_MOVW_GOTOFF_G0 = 581,
    R_AARCH64_AUTH_MOVW_GOTOFF_G0_NC = 582,
    R_AARCH64_AUTH_MOVW_GOTOFF_G1 = 583,
    R_AARCH64_AUTH_MOVW_GOTOFF_G1_NC = 584,
    R_AARCH64_AUTH_MOVW_GOTOFF_G2 = 585,
    R_AARCH64_AUTH_MOVW_GOTOFF_G2_NC = 586,
    pub R_AARCH64_AUTH_MOVW_GOTOFF_G3 = 587,
    pub R_AARCH64_AUTH_GOT_LD_PREL19 = 588,
    pub R_AARCH64_AUTH_LD64_GOTOFF_LO15 = 589,
    pub R_AARCH64_AUTH_ADR_GOT_PAGE = 590,
    pub R_AARCH64_AUTH_LD64_GOT_LO12_NC = 591,
    pub R_AARCH64_AUTH_LD64_GOTPAGE_LO15 = 592,
    pub R_AARCH64_AUTH_GOT_ADD_LO12_NC = 593,
    pub R_AARCH64_AUTH_GOT_ADR_PREL_LO21 = 594,
    pub R_AARCH64_AUTH_TLSDESC_ADR_PAGE21 = 595,
    pub R_AARCH64_AUTH_TLSDESC_LD64_LO12 = 596,
    pub R_AARCH64_AUTH_TLSDESC_ADD_LO12 = 597,
    pub R_AARCH64_AUTH_TLSDESC_CALL = 598,
    pub R_AARCH64_AUTH_RELATIVE = 1041,
    pub R_AARCH64_AUTH_GLOB_DAT = 1042,
    pub R_AARCH64_AUTH_TLSDESC = 1043,
    pub R_AARCH64_AUTH_IRELATIVE = 1044,
}

pub const SHT_AARCH64_AUTH_RELR: u32 = 0x7000_0004;
pub const DT_AARCH64_AUTH_RELRSZ: i64 = 0x7000_0011;
pub const DT_AARCH64_AUTH_RELR: i64 = 0x7000_0012;
pub const DT_AARCH64_AUTH_RELRENT: i64 = 0x7000_0013;

/// The upper 32 bits of a PAuth place, including reserved producer bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Schema(u64);
impl Schema {
    pub const fn from_encoded(word: u64) -> Self {
        Self(word & 0xffff_ffff_0000_0000)
    }
    pub const fn encoded(self) -> u64 {
        self.0
    }
    #[cfg(test)]
    const fn with_addend(self, addend: u32) -> u64 {
        self.0 | addend as u64
    }
}

#[cfg(test)]
mod tests {
    use super::{Schema, relocation_name};

    #[test]
    fn relocation_names_cover_both_ranges_and_reject_gaps() {
        assert_eq!(relocation_name(579), None);
        assert_eq!(relocation_name(580), Some("R_AARCH64_AUTH_ABS64"));
        assert_eq!(relocation_name(582), Some("R_AARCH64_AUTH_MOVW_GOTOFF_G0_NC"));
        assert_eq!(relocation_name(598), Some("R_AARCH64_AUTH_TLSDESC_CALL"));
        assert_eq!(relocation_name(599), None);
        assert_eq!(relocation_name(1040), None);
        assert_eq!(relocation_name(1041), Some("R_AARCH64_AUTH_RELATIVE"));
        assert_eq!(relocation_name(1044), Some("R_AARCH64_AUTH_IRELATIVE"));
        assert_eq!(relocation_name(1045), None);
    }

    #[test]
    fn schemas_preserve_all_keys_diversifiers_and_reserved_bits() {
        for upper in [0, 0x8000_0000u32, 0x1234, 0xffff_ffff] {
            let schema = Schema::from_encoded((u64::from(upper) << 32) | 0xdead_beef);
            assert_eq!(schema.encoded(), u64::from(upper) << 32);
            assert_eq!(schema.with_addend(17), (u64::from(upper) << 32) | 17);
        }
    }
}
