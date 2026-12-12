use bald_script_env::{BaseEnv, SectionRef};

/// A single 16-byte section. If named, it owns both dot and a symbol at its start.
pub struct TextSection {
    pub lld: bool,
    pub vma: u64,
    pub dot: u64,
    pub owner: Option<&'static str>,
}

impl BaseEnv for TextSection {
    fn lld(&self) -> bool {
        self.lld
    }
    fn dot(&self) -> u64 {
        self.dot
    }
    fn dot_section(&self) -> Option<SectionRef> {
        self.owner.map(Into::into)
    }
    fn symbol(&self, _: &[u8]) -> Option<u64> {
        self.owner.map(|_| self.vma)
    }
    fn symbol_from_dot(&self, name: &[u8]) -> bool {
        self.owner.is_some() && name == b"dot_alias"
    }
    fn symbol_section(&self, _: &[u8]) -> Option<SectionRef> {
        self.dot_section()
    }
    fn section(&self, _: &[u8]) -> Option<(u64, u64)> {
        Some((self.vma, 16))
    }
    fn headers_size(&self) -> u64 {
        0
    }
    fn max_page_size(&self) -> u64 {
        0x1000
    }
    fn common_page_size(&self) -> u64 {
        0x1000
    }
}
