/// Disabled scans leave the 1 KiB table uninitialized.
pub struct ImportFilter(Option<ImportKeys>);

pub struct ImportKeys([u64; 128]);

impl ImportFilter {
    #[inline(always)]
    pub fn off() -> Self {
        Self(None)
    }

    #[inline(always)]
    pub fn enable(&mut self) {
        self.0 = Some(ImportKeys([u64::MAX; 128]));
    }

    #[inline(always)]
    pub fn keys(&mut self) -> Option<&mut ImportKeys> {
        self.0.as_mut()
    }
}

impl ImportKeys {
    #[inline(always)]
    pub fn seen_or_insert(&mut self, global: bald_input_types::GlobalId, kind: bald_layout_types::ImportKind) -> bool {
        let key = (u64::from(global.get()) << 4) | kind as u64;
        let slot = (key.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 57) as usize;
        self.insert_at(slot, key)
    }

    #[inline(always)]
    fn insert_at(&mut self, slot: usize, key: u64) -> bool {
        if self.0[slot] == key {
            true
        } else {
            self.0[slot] = key;
            false
        }
    }
}

#[cfg(kani)]
include!("../tests/kani/imports.rs");
