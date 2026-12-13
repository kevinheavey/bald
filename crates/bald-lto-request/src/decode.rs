use crate::{DISCARDED_COMDATS, MAGIC, NATIVE, STRING_COUNT, Settings, Strings};
use anyhow::{Context, Result, ensure};
use std::collections::BTreeMap;

pub enum Symbols<'a> {
    Ordered(&'a [u8]),
    Named(BTreeMap<&'a [u8], u8>),
}
pub struct DecodedModule<'a> {
    pub identifier: &'a [u8],
    pub symbols: Symbols<'a>,
}
pub struct Request<'a> {
    pub discarded_comdats: Vec<(usize, Vec<u8>)>,
    pub settings: Settings,
    pub strings: Strings<&'a [u8]>,
    pub lists: Lists<'a>,
    pub modules: Vec<DecodedModule<'a>>,
}

#[derive(Default)]
pub struct Lists<'wire> {
    pub skipped: Vec<&'wire [u8]>,
    pub native: Vec<&'wire [u8]>,
    pub visible: Vec<&'wire [u8]>,
    pub interposable: Vec<&'wire [u8]>,
}

#[derive(Default, Debug, PartialEq, Eq)]
pub struct SymbolPolicy<'a> {
    pub native: &'a [&'a [u8]],
    pub visible: &'a [&'a [u8]],
    pub interposable: &'a [&'a [u8]],
}

impl Lists<'_> {
    pub fn symbols(&self) -> SymbolPolicy<'_> {
        SymbolPolicy { native: &self.native, visible: &self.visible, interposable: &self.interposable }
    }

    /// Probe all symbol policies, without publishing any skipped inputs.
    pub fn for_probe(&self) -> Self {
        Self {
            skipped: Vec::new(),
            native: self.native.clone(),
            visible: self.visible.clone(),
            interposable: self.interposable.clone(),
        }
    }
}
struct Cursor<'a>(&'a [u8]);
impl<'a> Cursor<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8]> {
        ensure!(n <= self.0.len(), "truncated LTO request bytes");
        let (head, tail) = self.0.split_at(n);
        self.0 = tail;
        Ok(head)
    }
    fn byte(&mut self) -> Result<u8> {
        Ok(self.take(1)?[0])
    }
    fn u32(&mut self) -> Result<u32> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()))
    }
    fn bytes(&mut self) -> Result<&'a [u8]> {
        let n = self.u32()? as usize;
        self.take(n)
    }
    fn count<const MINIMUM: usize>(&mut self) -> Result<usize> {
        let n = self.u32()? as usize;
        ensure!(n <= self.0.len() / MINIMUM, "truncated LTO request bytes");
        Ok(n)
    }
}
pub fn decode(bytes: &[u8]) -> Result<Request<'_>> {
    let mut r = Cursor(bytes);
    ensure!(
        r.take(8).context("unsupported LTO worker binary protocol")? == MAGIC,
        "unsupported LTO worker binary protocol"
    );
    let mut settings = [0; 5];
    for value in &mut settings {
        *value = r.u32()?;
    }
    let settings = Settings::checked(settings)?;
    let mut strings = [&[][..]; STRING_COUNT];
    for value in &mut strings {
        *value = r.bytes()?;
    }
    let strings = Strings::from_wire(strings);
    let mut lists = std::array::from_fn(|_| Vec::new());
    for list in &mut lists {
        for _ in 0..r.count::<4>()? {
            list.push(r.bytes()?);
        }
    }
    let [skipped, native, visible, interposable] = lists;
    ensure!(settings.flags() & NATIVE != 0 || native.is_empty(), "unexpected native resolutions");
    let lists = Lists { skipped, native, visible, interposable };
    let mut modules = Vec::new();
    for _ in 0..r.count::<9>()? {
        let identifier = r.bytes()?;
        let symbols = match r.byte()? {
            1 => {
                let bits = r.bytes()?;
                ensure!(bits.iter().all(|&b| b <= 31), "invalid LTO resolution bits");
                Symbols::Ordered(bits)
            }
            0 => {
                let mut names = BTreeMap::new();
                for _ in 0..r.count::<5>()? {
                    let name = r.bytes()?;
                    let bits = r.byte()?;
                    ensure!(bits <= 31, "invalid LTO resolution bits");
                    ensure!(names.insert(name, bits).is_none(), "duplicate LTO resolution name");
                }
                Symbols::Named(names)
            }
            _ => anyhow::bail!("invalid LTO resolution encoding"),
        };
        modules.push(DecodedModule { identifier, symbols });
    }
    let mut discarded_comdats = Vec::new();
    let discarded_count = if settings.flags() & DISCARDED_COMDATS == 0 { 0 } else { r.count::<8>()? };
    for _ in 0..discarded_count {
        let module = r.u32()? as usize;
        ensure!(module < modules.len(), "invalid discarded COMDAT module");
        discarded_comdats.push((module, r.bytes()?.to_vec()));
    }
    ensure!(r.0.is_empty(), "trailing LTO request bytes");
    Ok(Request { discarded_comdats, settings, strings, lists, modules })
}

impl Request<'_> {
    /// Apply distributed ThinLTO output mapping before crossing the LLVM boundary.
    pub fn skipped_paths(&self) -> Vec<Vec<u8>> {
        let Strings { old_prefix: old, new_prefix: replacement, suffix_replace: suffix, .. } = self.strings;
        self.lists
            .skipped
            .iter()
            .map(|&name| {
                let mut path = name.to_vec();
                if !old.is_empty() && path.starts_with(old) {
                    path = [replacement, &path[old.len()..]].concat();
                }
                if !suffix.is_empty() {
                    let split = suffix.iter().position(|&b| b == b';').unwrap_or(suffix.len());
                    let from = &suffix[..split];
                    let to = suffix.get(split + 1..).unwrap_or_default();
                    if path.ends_with(from) {
                        path = [&path[..path.len() - from.len()], to].concat();
                    }
                }
                path
            })
            .collect()
    }
}
