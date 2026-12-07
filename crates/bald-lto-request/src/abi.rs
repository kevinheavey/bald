//! ABI 6 and 7 share a request layout. Only ABI 7 interprets the flag for
//! LLVM's backend-default thread strategy.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
#[repr(u32)]
pub enum Version {
    V6 = 6,
    V7 = 7,
}

impl Version {
    pub fn reported(number: u32) -> Option<Self> {
        match number {
            6 => Some(Self::V6),
            7 => Some(Self::V7),
            _ => None,
        }
    }

    pub fn supports(self, required: Self) -> bool {
        self >= required
    }

    pub fn for_flags(flags: u32) -> Self {
        if flags & crate::BACKEND_DEFAULT_THREADS == 0 { Self::V6 } else { Self::V7 }
    }
}

#[cfg(kani)]
#[kani::proof]
fn abi_compatibility_depends_on_the_version_and_worker_flag() {
    let number: u32 = kani::any();
    let flags: u32 = kani::any();
    let accepts = Version::reported(number).is_some_and(|v| v.supports(Version::for_flags(flags)));
    assert_eq!(accepts, number == 7 || (number == 6 && flags & (1 << 19) == 0));
    kani::cover!(number == 6 && flags != 0 && accepts, "ABI 6 accepts existing request flags");
}
