#![forbid(unsafe_code)]
/// A global import's module in the dynamic-linking ABI: an address the
/// loader puts in the GOT.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GotModule {
    /// `GOT.mem`: a data address.
    Mem,
    /// `GOT.func`: a function's table index.
    Func,
}

impl GotModule {
    pub const fn name(self) -> &'static str {
        match self {
            Self::Mem => "GOT.mem",
            Self::Func => "GOT.func",
        }
    }
    /// The GOT module an import names, if it names one.
    pub fn of(module: &str) -> Option<Self> {
        match module {
            "GOT.mem" => Some(Self::Mem),
            "GOT.func" => Some(Self::Func),
            _ => None,
        }
    }
}
