//! Read only linking symbols until archive reachability selects a member.
use anyhow::{Context, Result, bail, ensure};
#[cfg(not(kani))]
use bald_input_archive::display_name as member;
use bald_wasm_binary::binary::Reader;
pub mod pending;
use bald_llvm_wasm_metadata::wasm_metadata::Metadata;
use bald_wasm_sections::Sections;

enum Providers<'a> {
    Native(Vec<&'a str>),
    Bitcode(Metadata<'a>),
    // The LTO input list now owns this member's metadata.
    Selected,
}

pub struct Lazy<'a> {
    pub name: &'a str,
    pub bytes: &'a [u8],
    providers: Providers<'a>,
}
impl<'a> Lazy<'a> {
    pub fn bitcode(name: &'a str, bytes: &'a [u8], metadata: Metadata<'a>) -> Result<Self> {
        for (name, flags) in &metadata.symbols {
            if !matches!(flags & 0x700, 0x400 | 0x500) {
                std::str::from_utf8(name)?;
            }
        }
        Ok(Self { name, bytes, providers: Providers::Bitcode(metadata) })
    }
    pub fn native_definitions(&self) -> &[&'a str] {
        match &self.providers {
            Providers::Native(names) => names,
            Providers::Bitcode(_) | Providers::Selected => &[],
        }
    }
    pub fn is_native(&self) -> bool {
        matches!(self.providers, Providers::Native(_))
    }
    pub fn bitcode_metadata(&self) -> Option<&Metadata<'a>> {
        match &self.providers {
            Providers::Bitcode(metadata) => Some(metadata),
            Providers::Native(_) | Providers::Selected => None,
        }
    }
    /// Admission consumes the validated metadata once. An unsuccessful LTO
    /// insertion aborts this link attempt, like other input errors.
    pub fn select_bitcode(&mut self) -> Result<Metadata<'a>> {
        match std::mem::replace(&mut self.providers, Providers::Selected) {
            Providers::Bitcode(metadata) => Ok(metadata),
            other @ (Providers::Native(_) | Providers::Selected) => {
                self.providers = other;
                bail!("expected unselected archive bitcode")
            }
        }
    }
    pub fn definitions(&self) -> impl Iterator<Item = &str> {
        self.native_definitions().iter().copied().chain(
            self.bitcode_metadata()
                .into_iter()
                .flat_map(|m| &m.symbols)
                .filter(|(_, flags)| !matches!(flags & 0x700, 0x400 | 0x500))
                .map(|(name, _)| std::str::from_utf8(name).expect("validated bitcode definition")),
        )
    }

    pub fn new(name: &'a str, bytes: &'a [u8]) -> Result<Self> {
        Self::read(name, bytes, None)
    }

    /// Check the target during the linking-symbol scan, even for members
    /// never selected for full parsing.
    pub fn read(name: &'a str, bytes: &'a [u8], expected: Option<bool>) -> Result<Self> {
        let mut width = MemberWidth { expected, memory64: false };
        let mut definitions = Vec::new();
        let mut found = false;
        for payload in Sections::new(bytes).with_context(|| member(name).into_owned())? {
            let payload = payload.with_context(|| member(name).into_owned())?;
            width.section(payload.id(), payload.data())?;
            if let Some(s) = payload.custom() {
                width.custom(s.name(), s.data())?;
                if s.name() != "linking" {
                    continue;
                }
                found = true;
                let mut reader = Reader::new(s.data());
                ensure!(reader.u32()? == 2, "unsupported linking metadata version");
                while !reader.done() {
                    let id = reader.byte()?;
                    let mut sub = Reader::new(reader.blob()?);
                    if id != 8 {
                        continue;
                    }
                    for _ in 0..sub.u32()? {
                        // The common function definition has single-byte flags and a name.
                        if let [0, flags, ..] = sub.bytes[sub.pos..]
                            && flags & 0x90 == 0
                            && flags & 3 != 2
                        {
                            sub.pos += 2;
                            sub.u32()?;
                            definitions.push(sub.name_ref()?);
                            continue;
                        }
                        let kind = sub.byte()?;
                        let flags = sub.u32()?;
                        let undefined = flags & 0x10 != 0;
                        let name = match kind {
                            0 | 2 | 4 | 5 => {
                                sub.u32()?;
                                if !undefined || flags & 0x40 != 0 { Some(sub.name_ref()?) } else { None }
                            }
                            1 => {
                                let name = sub.name_ref()?;
                                if !undefined {
                                    if flags & 3 != 3 {
                                        sub.u32()?;
                                        sub.u64()?;
                                    }
                                    sub.u64()?;
                                    if flags & 3 == 3 {
                                        sub.byte()?;
                                    }
                                }
                                Some(name)
                            }
                            3 => {
                                sub.u32()?;
                                None
                            }
                            _ => bail!("unsupported archive symbol kind {kind}"),
                        };
                        if !undefined && flags & 3 != 2 && kind != 3 {
                            definitions.push(name.context("defined archive symbol without name")?);
                        }
                    }
                    sub.finish()?;
                }
            }
        }
        ensure!(found, "{}: archive member lacks linking metadata", member(name));
        ensure!(width.matches(), "memory width mismatch");
        Ok(Self { name, bytes, providers: Providers::Native(definitions) })
    }
}

// Width is checked during the existing symbol scan, before extraction.
struct MemberWidth {
    expected: Option<bool>,
    memory64: bool,
}
impl MemberWidth {
    #[inline(always)]
    fn section(&mut self, id: u8, bytes: &[u8]) -> Result<()> {
        if self.expected.is_some() {
            match id {
                2 => self.memory64 = imported_memory64(bytes)?,
                5 => {
                    let mut r = Reader::new(bytes);
                    self.memory64 = r.u32()? != 0 && r.u32()? & 4 != 0;
                }
                _ => {}
            }
        }
        Ok(())
    }
    #[inline(always)]
    fn custom(&mut self, name: &str, bytes: &[u8]) -> Result<()> {
        // Skip decoding feature lists that cannot contain "memory64".
        if self.expected.is_some() && !self.memory64 && name == "target_features" && bytes.contains(&b'6') {
            let mut features = Reader::new(bytes);
            for _ in 0..features.u32()? {
                let used = features.byte()? == b'+';
                if features.blob()? == b"memory64" && used {
                    self.memory64 = true;
                    break;
                }
            }
        }
        Ok(())
    }
    #[inline(always)]
    fn matches(self) -> bool {
        self.expected.is_none_or(|width| width == self.memory64)
    }
}

// Clang usually puts the linear memory first. Stop at its flags and
// leave the rest of the imports to the full parser.
fn imported_memory64(bytes: &[u8]) -> Result<bool> {
    // A single-byte count followed by the standard env memory import.
    if let [1..=127, imports @ ..] = bytes
        && let Some([flags, ..]) = imports.strip_prefix(b"\x03env\x0f__linear_memory\x02")
    {
        return Ok(flags & 4 != 0);
    }
    let mut r = Reader::new(bytes);
    for _ in 0..r.u32()? {
        r.blob()?;
        r.blob()?;
        match r.byte()? {
            0 => {
                r.u32()?;
            }
            1 => {
                bald_wasm_types::table_type::TableType::read(&mut r)?;
            }
            2 => return Ok(r.u32()? & 4 != 0),
            3 => {
                bald_wasm_value_types::read_global(&mut r)?;
            }
            4 => {
                r.byte()?;
                r.u32()?;
            }
            kind => bail!("unsupported import kind {kind}"),
        }
    }
    Ok(false)
}

#[cfg(kani)]
mod proofs;

// Archive member spelling only appears in diagnostics.
#[cfg(kani)]
fn member(name: &str) -> std::borrow::Cow<'_, str> {
    std::borrow::Cow::Borrowed(name)
}
