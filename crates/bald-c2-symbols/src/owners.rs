//! Full generation has no IPDB mapping generated code and data to
//! compilands, including when C2 declines reuse. Use C2's two output
//! buffers of packed (input token, one-based COFF section) pairs instead.
use super::{Definition, Map, Name};
use anyhow::{Context, Result, ensure};

/// The function that C2 specialized as `name`, for callers that give it
/// constants: the first copy of `walk` is the static `walk$s$0`.
fn original(name: &[u8]) -> Option<&[u8]> {
    let digits = name.iter().rev().take_while(|byte| byte.is_ascii_digit()).count();
    name[..name.len() - digits].strip_suffix(b"$s$").filter(|_| digits != 0)
}

#[derive(Default)]
pub struct Owners {
    modules: Vec<u64>,
    locals: Map<Name, u32>,
    definitions: Map<Name, Definition>,
    sections: Vec<u8>,
}

impl Owners {
    pub(super) fn new(modules: Vec<u64>, locals: Map<Name, u32>, definitions: Map<Name, Definition>) -> Self {
        Self { modules, locals, definitions, sections: Vec::new() }
    }

    pub fn needed(&self) -> bool {
        !self.modules.is_empty()
    }

    pub fn active(&self) -> bool {
        !self.sections.is_empty()
    }

    /// Publish just a dense table of one-based module numbers. Slot zero
    /// records the module count. No compiler pointers are serialized.
    pub fn collect(&mut self, count: u32, code: &[u8], data: &[u8]) -> Result<()> {
        let mut indices = Map::default();
        for (i, &token) in self.modules.iter().enumerate() {
            ensure!(indices.insert(token, u32::try_from(i + 1)?).is_none(), "duplicate C2 input token");
        }
        self.sections.resize((count as usize + 1) * 4, 0);
        self.sections[..4].copy_from_slice(&u32::try_from(indices.len())?.to_le_bytes());
        for bytes in [code, data] {
            let (pairs, rest) = bytes.as_chunks::<12>();
            ensure!(rest.is_empty(), "invalid C2 section ownership buffer");
            for pair in pairs {
                let token = u64::from_le_bytes(pair[..8].try_into()?);
                let index = u32::from_le_bytes(pair[8..].try_into()?);
                let module = indices.get(&token).context("unknown C2 input token")?.to_le_bytes();
                ensure!(index != 0 && index <= count, "invalid C2 section number");
                let at = index as usize * 4;
                let slot = &mut self.sections[at..at + 4];
                ensure!(slot == [0; 4] || slot == module, "conflicting C2 section owners");
                slot.copy_from_slice(&module);
            }
        }
        Ok(())
    }

    /// Some COMDATs (notably vftables and the PCH signature) only have
    /// a symbol definition. Never override an explicit compiler mapping.
    pub fn comdat(&mut self, section: u32, local: bool, name: &[u8]) {
        let at = section as usize * 4;
        if section != 0
            && let Some(slot) = self.sections.get_mut(at..at + 4)
            && slot == [0; 4]
        {
            let public = |name: &[u8]| self.definitions.get(name).map(|d| d.module);
            let module = if local {
                self.locals.get(name).copied().or_else(|| {
                    let original = original(name)?;
                    self.locals.get(original).copied().or_else(|| public(original))
                })
            } else {
                public(name)
            };
            if let Some(index) = module {
                slot.copy_from_slice(&index.to_le_bytes());
            }
        }
    }

    pub fn finish(self) -> Vec<u8> {
        self.sections
    }
}
