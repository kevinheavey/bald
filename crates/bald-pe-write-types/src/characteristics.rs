/// Extended DLL characteristics controlled independently of the base /CETCOMPAT flag.
#[derive(Clone, Copy, Debug)]
#[repr(u32)]
pub enum ExtendedFlag {
    CetCompatStrict = 0x2,
    CetIpValidationRelaxed = 0x4,
    CetDynamicApisInProc = 0x8,
    HotpatchCompatible = 0x80,
}

/// Only named switches can change the debug-directory bits. The base CET bit
/// is supplied by its own option when the writer builds the record.
#[derive(Clone, Copy, Debug, Default, Hash, PartialEq, Eq)]
#[repr(transparent)]
pub struct ExtendedCharacteristics(u32);

impl ExtendedCharacteristics {
    #[inline]
    pub fn set(&mut self, flag: ExtendedFlag, enabled: bool) {
        if enabled {
            self.0 |= flag as u32;
        } else {
            self.0 &= !(flag as u32);
        }
    }

    #[inline]
    pub fn accepts_function_padding(self, bytes: u32) -> bool {
        self.0 & ExtendedFlag::HotpatchCompatible as u32 == 0 || bytes >= 6
    }

    #[inline]
    pub fn encoded(self, cet_compat: bool) -> u32 {
        self.0 | u32::from(cet_compat)
    }
}
