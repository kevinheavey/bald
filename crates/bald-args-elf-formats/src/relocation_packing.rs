/// The last --pack-dyn-relocs argument, including values that LLD may ignore.
#[derive(Default)]
pub enum PackingFormat {
    #[default]
    None,
    Android,
    Relr,
    AndroidRelr,
    Invalid(String),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ResolvedPacking {
    None,
    Android,
    Relr,
    AndroidRelr,
    Glibc,
}
impl ResolvedPacking {
    pub fn relr(self) -> bool {
        matches!(self, Self::Relr | Self::AndroidRelr | Self::Glibc)
    }
    pub fn android(self) -> bool {
        matches!(self, Self::Android | Self::AndroidRelr)
    }
    pub fn glibc(self) -> bool {
        self == Self::Glibc
    }
}
impl PackingFormat {
    pub fn set<'a>(&mut self, mode: &'a str, lld: bool) -> Result<(), &'a str> {
        *self = match mode {
            "none" => Self::None,
            "android" => Self::Android,
            "relr" => Self::Relr,
            "android+relr" => Self::AndroidRelr,
            other if lld => Self::Invalid(other.to_owned()),
            other => return Err(other),
        };
        Ok(())
    }

    pub fn resolve(&self, glibc: bool) -> Result<ResolvedPacking, &str> {
        if glibc {
            return Ok(ResolvedPacking::Glibc);
        }
        Ok(match self {
            Self::None => ResolvedPacking::None,
            Self::Android => ResolvedPacking::Android,
            Self::Relr => ResolvedPacking::Relr,
            Self::AndroidRelr => ResolvedPacking::AndroidRelr,
            Self::Invalid(mode) => return Err(mode),
        })
    }
}
