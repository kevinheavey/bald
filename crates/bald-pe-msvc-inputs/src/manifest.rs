//! Input manifest for the MSVC C2 backend.
use anyhow::{Context, Result, ensure};
use bald_coff::CoffObject;
use bald_coff_archive::{Archive, Member, is_archive};
use bald_coff_types::{IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_WEAK_EXTERNAL, SymbolId};

// The anonymous signature is shared with short imports and bigobj. Only
// accept the version and class ID observed on MSVC whole-program objects.
pub const CLASS: [u8; 16] = bald_coff_archive::MSVC_GL_CLASS;

pub fn gl(data: &[u8], machine: &mut Option<u16>) -> Result<bool> {
    if !bald_coff_archive::is_msvc_gl(data) {
        return Ok(false);
    }
    let arch = u16::from_le_bytes(data[6..8].try_into()?);
    ensure!(machine.is_none_or(|m| m == arch), "MSVC /GL machine conflicts with /machine or another input");
    *machine = Some(arch);
    let size = data.get(28..32).context("truncated /GL header")?;
    ensure!(u32::from_le_bytes(size.try_into()?) as usize == data.len() - 32, "invalid /GL payload size");
    Ok(true)
}

// Little-endian stream. Names are NUL-terminated COFF bytes. Root records
// precede all inputs. G, N and M begin IR, native and code-import units.
// D/R give definitions and references. Z marks a native LARGEST leader
// that is also listed as a definition. I is an exact /include, A a
// conditional /alternatename, W a weak name with its search byte. Its auxiliary target already has
// its own COFF symbol, including its own binding and reference record.
// BC26 can carry optional names (O) and include globs (B) before the units.
// The helper obtains /GL references from C2 as it loads
// selected members. Only numeric staged filenames cross the boundary.
pub struct Manifest {
    data: Vec<u8>,
}

impl Manifest {
    pub fn new(machine: u16, dll: bool, gc: bool, incremental: bool) -> Self {
        let mut data = b"BC25".to_vec();
        data.extend(machine.to_le_bytes());
        data.extend([u8::from(dll), u8::from(gc) | (u8::from(incremental) << 1)]);
        Self { data }
    }

    /// The automatic companion can request additional library manifests
    /// before code generation. Explicit BC25 helpers keep their protocol.
    pub fn automatic(&mut self, discover: bool, omit_types: bool) {
        self.data[3] = b'6';
        if omit_types {
            self.data[7] |= 32;
        }
        if !discover {
            self.data[7] |= 16;
        }
    }

    /// BC26 bit 6 requests section owners without incremental generation.
    /// An older companion must reject this instead of dropping modules.
    pub fn full_debug(&mut self) {
        self.data[7] |= 64;
    }

    /// The startup routine depends on definitions in selected IR units.
    /// BC26 bits 2..3 request inferred, console, or GUI startup. Bit 4
    /// retains /NODEFAULTLIB for all other BC26 features.
    pub fn startup(&mut self, gui: Option<bool>) {
        self.data[7] |= match gui {
            None => 4,
            Some(false) => 8,
            Some(true) => 12,
        };
    }

    pub fn profile(&mut self, mode: u8, path: &std::path::Path) -> Result<()> {
        let path = path.to_str().context("non-UTF-8 profile path")?;
        self.symbol(b'Q', &[&[mode][..], path.as_bytes()].concat())
    }

    pub fn root(&mut self, name: &[u8]) -> Result<()> {
        self.symbol(b'R', name)
    }

    pub fn optional(&mut self, requested: &[String], patterns: &[String]) -> Result<()> {
        for (tag, names) in [(b'O', requested), (b'B', patterns)] {
            for name in names {
                self.symbol(tag, name.as_bytes())?;
            }
        }
        Ok(())
    }

    pub fn directive(&mut self, name: &[u8], value: &[u8]) -> Result<()> {
        if name.eq_ignore_ascii_case(b"alternatename") {
            self.symbol(b'A', value)?;
        } else if name.eq_ignore_ascii_case(b"include") {
            self.symbol(b'I', value)?;
        } else if self.data[3] == b'6'
            && [b"entry".as_slice(), b"export", b"subsystem", b"throwingnew"]
                .iter()
                .any(|key| name.eq_ignore_ascii_case(key))
        {
            self.symbol(b'T', &[name, b":", value].concat())?;
        } else if self.data[3] == b'6'
            && self.data[7] & 16 == 0
            && [b"defaultlib".as_slice(), b"nodefaultlib", b"disallowlib"]
                .iter()
                .any(|key| name.eq_ignore_ascii_case(key))
        {
            self.symbol(b'L', &[b"/".as_slice(), name, b":", value].concat())?;
        }
        Ok(())
    }

    fn symbol(&mut self, kind: u8, name: &[u8]) -> Result<()> {
        ensure!(!name.is_empty() && !name.contains(&0), "invalid MSVC LTCG symbol");
        self.data.push(kind);
        self.data.extend_from_slice(name);
        self.data.push(0);
        Ok(())
    }

    pub fn definition(&mut self, name: &[u8]) -> Result<()> {
        self.symbol(b'D', name)
    }

    fn header(&mut self, tag: u8, eager: bool, fields: [usize; 3]) -> Result<()> {
        self.data.extend([tag, u8::from(eager)]);
        for n in fields {
            self.data.extend(u32::try_from(n).context("MSVC LTCG input too large")?.to_le_bytes());
        }
        Ok(())
    }

    // A deferred member of size zero identifies a thin member by header
    // offset. The external COFF or /GL file is opened only on selection.
    pub fn thin(&mut self, index: usize, offset: u64) -> Result<()> {
        ensure!(self.data[3] == b'6' && offset != 0, "thin archives require the automatic MSVC LTCG backend");
        self.header(b'P', false, [index, usize::try_from(offset)?, 0])
    }

    /// Number a private batch independently of the original input slots.
    pub fn conversions(machine: u16, modules: &[(usize, &[u8])]) -> Result<Vec<u8>> {
        let mut batch = Self::new(machine, false, false, false);
        batch.automatic(false, false);
        for (i, (_, bytes)) in modules.iter().enumerate() {
            batch.unit(i, 0, bytes, true)?;
        }
        Ok(batch.finish())
    }

    pub fn unit(&mut self, i: usize, offset: usize, bytes: &[u8], eager: bool) -> Result<()> {
        let ir = gl(bytes, &mut None)?;
        // The low two bits of IMPORT_OBJECT_HEADER.Type distinguish code
        // imports (a thunk plus a pointer) from data imports (a pointer only).
        let tag = if ir {
            b'G'
        } else if bald_coff_archive::is_short_import(bytes) && bytes.get(18).is_some_and(|ty| ty & 3 == 0) {
            b'M'
        } else if self.data[3] == b'6' && !eager && offset != 0 && bald_coff::is_coff(bytes) {
            // Send only the index for lazy native COFF. The driver
            // supplies directives and references on actual selection.
            b'P'
        } else {
            b'N'
        };
        self.header(tag, eager, [i, offset, bytes.len()])?;
        if tag == b'N' && bald_coff::is_coff(bytes) {
            let obj = CoffObject::parse("native LTCG input", bytes)?;
            for (name, value) in obj.directives() {
                if let Some(value) = value {
                    self.directive(name, value)?;
                } else if name.eq_ignore_ascii_case(b"throwingnew") {
                    self.directive(name, b"")?;
                }
            }
            let mut largest = false;
            for (i, sym) in obj.symbols.iter().enumerate() {
                if sym.storage_class == IMAGE_SYM_CLASS_EXTERNAL {
                    let defined = sym.section_number != 0 || sym.value != 0;
                    // A library's index names only one copy of a COMDAT.
                    // A different selected member can also call its own
                    // copy. Report those definitions once we select it.
                    // /START-LIB objects have no archive index. Their
                    // own external symbols provide the lazy definitions.
                    if !defined || eager || offset == 0 {
                        self.symbol(if defined { b'D' } else { b'R' }, obj.symbol_name(&sym))?;
                    }
                } else if sym.storage_class == IMAGE_SYM_CLASS_WEAK_EXTERNAL {
                    let (target, search) = obj
                        .weak_external(SymbolId::from_usize_unchecked(i))
                        .context("missing weak external auxiliary record")?;
                    ensure!(target.index() < obj.symbols.len(), "invalid weak external target");
                    ensure!((1..=4).contains(&search), "unsupported weak external search {search}");
                    self.symbol(b'W', obj.symbol_name(&sym))?;
                    self.data.push(u8::try_from(search)?);
                } else if !largest
                    && sym.storage_class == bald_coff_types::IMAGE_SYM_CLASS_STATIC
                    && sym.aux_count != 0
                    && sym.section_number > 0
                    && obj
                        .first_aux_record(i)
                        .is_some_and(|a| matches!(a[14], 0 | bald_coff_types::IMAGE_COMDAT_SELECT_LARGEST))
                    && obj
                        .sections
                        .get(sym.section_number as usize - 1)
                        .is_some_and(|h| h.characteristics & bald_coff_types::IMAGE_SCN_LNK_COMDAT != 0)
                {
                    largest = true;
                }
            }
            if largest && self.data[3] == b'6' {
                // Only pay for full leader lookup on objects that use LARGEST.
                for role in bald_pe_comdat::comdat_info(&obj)? {
                    if let Some(bald_pe_comdat::Comdat::Leader { key, selection }) = role
                        && selection.wire() == bald_coff_types::IMAGE_COMDAT_SELECT_LARGEST
                    {
                        self.symbol(b'Z', key.name(&obj))?;
                    }
                }
            }
        }
        Ok(())
    }

    pub fn lazy(&mut self, index: usize, data: &[u8], names: &mut &[u8]) -> Result<()> {
        let ir = bald_coff_archive::is_msvc_gl(data);
        ensure!(ir || bald_coff::is_coff(data), "expected a COFF or MSVC /GL object in /start-lib");
        self.unit(index, 0, data, false)?;
        if ir {
            index_names(names, |name| self.definition(name))?;
        }
        Ok(())
    }

    pub fn input(&mut self, index: usize, data: &[u8], whole: bool) -> Result<()> {
        if !is_archive(data) {
            return self.unit(index, 0, data, true);
        }
        let archive = Archive::parse_serial(data)?;
        let mut definitions = rustc_hash::FxHashMap::<_, Vec<_>>::default();
        for (name, offset) in archive.index {
            definitions.entry(offset).or_default().push(name);
        }
        for (offset, member) in archive.members {
            match member {
                Member::Coff(bytes) | Member::Import(bytes) => {
                    let start = bytes.as_ptr() as usize - data.as_ptr() as usize;
                    self.unit(index, start, bytes, whole)?;
                }
                Member::Thin(_) if definitions.contains_key(&offset) => {
                    ensure!(!whole, "unexpanded whole thin archive");
                    self.thin(index, offset)?;
                }
                Member::Meta | Member::Thin(_) => continue,
            }
            if let Some(names) = definitions.remove(&offset) {
                for name in names {
                    self.symbol(b'D', name)?;
                }
            }
        }
        Ok(())
    }

    pub fn finish(mut self) -> Vec<u8> {
        self.data.push(b'!');
        self.data
    }
}

/// Byte names grouped by input order. An empty name ends a group.
pub fn index_names(data: &mut &[u8], mut add: impl FnMut(&[u8]) -> Result<()>) -> Result<()> {
    loop {
        let n = data.iter().position(|&b| b == 0).context("truncated /GL symbol index")?;
        let (name, rest) = data.split_at(n + 1);
        *data = rest;
        if n == 0 {
            return Ok(());
        }
        add(&name[..n])?;
    }
}

#[cfg(test)]
mod tests {
    use super::Manifest;

    fn weak(target: u32, search: u32) -> Vec<u8> {
        let mut input = vec![0; 20];
        input[..2].copy_from_slice(&0x8664u16.to_le_bytes());
        input[8] = 20;
        input[12] = 3;
        input.extend_from_slice(b"hook\0\0\0\0");
        input.extend_from_slice(&[0, 0, 0, 0, 0, 0, 0, 0, 105, 1]);
        input.extend_from_slice(&target.to_le_bytes());
        input.extend_from_slice(&search.to_le_bytes());
        input.extend_from_slice(&[0; 10]);
        input.extend_from_slice(b"alt\0\0\0\0\0");
        input.extend_from_slice(&[0, 0, 0, 0, 0, 0, 0, 0, 2, 0]);
        input.extend_from_slice(&4u32.to_le_bytes());
        input
    }

    #[test]
    fn incremental_codegen_is_independent_of_section_gc() {
        for (gc, incremental, flags) in [(false, false, 0), (true, false, 1), (false, true, 2), (true, true, 3)] {
            let graph = Manifest::new(0x8664, false, gc, incremental);
            assert_eq!(graph.finish()[7], flags);
        }
    }

    #[test]
    fn only_code_imports_provide_thunks() {
        for (kind, tag) in [(0, b'M'), (1, b'N'), (2, b'N')] {
            let mut input = [0u8; 20];
            input[2..4].fill(255);
            input[6..8].copy_from_slice(&0x8664u16.to_le_bytes());
            input[18] = kind | 4;
            let mut graph = Manifest::new(0x8664, false, true, false);
            graph.unit(0, 100, &input, false).unwrap();
            assert_eq!(graph.finish()[8], tag);
        }
    }

    #[test]
    fn weak_search_does_not_strengthen_an_alias_to_an_undefined_reference() {
        for search in 1..=4 {
            let mut graph = Manifest::new(0x8664, false, true, false);
            graph.directive(b"AlternateName", b"unused=other").unwrap();
            graph.input(0, &weak(2, search), false).unwrap();
            let bytes = graph.finish();
            assert_eq!(&bytes[8..22], b"Aunused=other\0");
            assert_eq!(&bytes[36..42], b"Whook\0");
            assert_eq!(u32::from(bytes[42]), search);
            assert_eq!(&bytes[43..], b"Ralt\0!");
        }
    }

    #[test]
    fn malformed_weak_records_are_rejected() {
        for (target, search) in [(3, 1), (2, 5), (2, 0)] {
            let mut graph = Manifest::new(0x8664, false, true, false);
            assert!(graph.input(0, &weak(target, search), false).is_err());
        }
    }
}
