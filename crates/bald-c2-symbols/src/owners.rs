//! Full generation has no IPDB mapping generated code and data to
//! compilands, including when C2 declines reuse. Use C2's two output
//! buffers of packed (input token, one-based COFF section) pairs instead.
use super::{Definition, Map, Name};
use anyhow::{Context, Result, ensure};

#[derive(Default)]
pub struct Owners {
    modules: Vec<u64>,
    locals: Locals,
    definitions: Map<Name, Definition>,
    code: Vec<(u32, u32)>,
    sections: Vec<u8>,
}

impl Owners {
    pub(super) fn new(modules: Vec<u64>, locals: Locals, definitions: Map<Name, Definition>) -> Self {
        Self { modules, locals, definitions, sections: Vec::new(), code: Vec::new() }
    }

    pub fn needed(&self) -> bool {
        !self.modules.is_empty()
    }

    #[cfg(all(windows, any(target_arch = "x86_64", target_arch = "aarch64")))]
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
        for (executable, bytes) in [(true, code), (false, data)] {
            let (pairs, rest) = bytes.as_chunks::<12>();
            ensure!(rest.is_empty(), "invalid C2 section ownership buffer");
            for pair in pairs {
                let token = u64::from_le_bytes(pair[..8].try_into()?);
                let index = u32::from_le_bytes(pair[8..].try_into()?);
                let module = indices.get(&token).context("unknown C2 input token")?.to_le_bytes();
                ensure!(index != 0 && index <= count, "invalid C2 section number");
                if executable && !self.locals.shared.is_empty() {
                    self.code.push((index, u32::from_le_bytes(module)));
                }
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
            let module = if local {
                self.locals.unique.get(name).copied()
            } else {
                self.definitions.get(name).map(|d| d.module)
            };
            if let Some(index) = module {
                slot.copy_from_slice(&index.to_le_bytes());
            }
        }
    }

    pub fn function(&mut self, section: u32, local: bool, name: &[u8]) {
        if self.locals.shared.is_empty() {
            return;
        }
        // Instrumentation can return an empty code-pair table. Named
        // executable COMDATs still provide independent module anchors.
        let at = section as usize * 4;
        if section != 0
            && let Some(bytes) = self.sections.get(at..at + 4)
            && bytes != [0; 4]
        {
            self.code.push((section, u32::from_le_bytes(bytes.try_into().unwrap())));
        }
        if local && let Some(shared) = self.locals.shared.get_mut(name) {
            shared.emitted.push(section);
        }
    }

    pub fn finish(mut self) -> Vec<u8> {
        if !self.code.is_empty() && self.locals.shared.values().any(Repeated::complete) {
            self.code.sort_unstable();
            self.code.dedup();
            if self.code.windows(2).all(|w| w[0].1 <= w[1].1) {
                for shared in self.locals.shared.values_mut() {
                    shared.assign(&self.code, &mut self.sections);
                }
            }
        }
        self.sections
    }
}

/// Keep the small scalar value for unique locals. Allocate a list only
/// for collisions and preserve the source module order seen by C2.
#[derive(Default)]
pub(super) struct Locals {
    unique: Map<Name, u32>,
    shared: Map<Name, Repeated>,
}

#[derive(Default)]
struct Repeated {
    sources: Vec<u32>,
    emitted: Vec<u32>,
}

impl Locals {
    pub(super) fn record(&mut self, name: Name, module: u32) {
        let Some(first) = self.unique.get_mut(&name) else {
            self.unique.insert(name, module);
            return;
        };
        let list = &mut self.shared.entry(name).or_default().sources;
        if list.is_empty() {
            list.push(*first);
        }
        if *first != module {
            *first = 0;
        }
        list.push(module);
    }
}

impl Repeated {
    fn complete(&self) -> bool {
        self.sources.len() == self.emitted.len() && self.sources.windows(2).all(|w| w[0] < w[1])
    }

    // C2 emits functions by compiland, including locals that have no
    // section pair. Only a complete, ordered bijection can determine
    // ownership across a boundary between two different compilands.
    fn assign(&mut self, code: &[(u32, u32)], sections: &mut [u8]) {
        if !self.complete() {
            return;
        }
        self.emitted.sort_unstable();
        if self.emitted.windows(2).any(|w| w[0] == w[1]) {
            return;
        }
        let pairs = self.emitted.iter().copied().zip(self.sources.iter().copied());
        for (section, module) in pairs.clone() {
            let at = section as usize * 4;
            if section == 0 || !sections.get(at..at + 4).is_some_and(|v| v == [0; 4] || v == module.to_le_bytes()) {
                return;
            }
            let i = code.partition_point(|&(s, _)| s < section);
            if (i > 0 && code[i - 1].1 > module) || code.get(i).is_some_and(|&(_, next)| next < module) {
                return;
            }
        }
        for (section, module) in pairs {
            let at = section as usize * 4;
            sections[at..at + 4].copy_from_slice(&module.to_le_bytes());
        }
    }
}
