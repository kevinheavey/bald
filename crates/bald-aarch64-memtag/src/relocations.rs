use anyhow::Result;
use bald_input_types::{FileRef, GlobalId, InputSymbolId};
use bald_layout_placement::Placement;
use bald_resolve_types::{Definition, Resolution};

#[derive(Clone, Default)]
pub struct Tags {
    symbols: Vec<InputSymbolId>,
    bits: Vec<Vec<bool>>,
}
impl Tags {
    /// Disabled and ordinary links allocate nothing and never read metadata.
    pub fn new(files: &[FileRef<'_>], resolution: &Resolution<'_>, enabled: bool) -> Result<Self> {
        Self::filtered::<false>(files, resolution, enabled, &[])
    }
    pub(crate) fn filtered<const LIVE: bool>(
        files: &[FileRef<'_>],
        resolution: &Resolution<'_>,
        enabled: bool,
        placements: &[&mut [Placement]],
    ) -> Result<Self> {
        let mut tags = Self::default();
        if enabled && files.iter().any(|file| file.name_flags.memtag()) {
            tags.bits.resize_with(files.len(), Vec::new);
            for (fi, file) in files.iter().enumerate().filter(|(_, file)| file.name_flags.memtag()) {
                for (section, header) in file.sections.iter().enumerate() {
                    if header.sh_type == crate::STATIC {
                        match file.relas_for(section)? {
                            bald_reloc_records::Relocations::Full(rows) => {
                                tags.extend_records::<LIVE>(rows.iter().copied(), files, resolution, fi, placements)?;
                            }
                            bald_reloc_records::Relocations::Compact(rows) => {
                                tags.extend_records::<LIVE>(
                                    rows.iter().map(|row| row.decode()),
                                    files,
                                    resolution,
                                    fi,
                                    placements,
                                )?;
                            }
                        }
                    }
                }
            }
            tags.drop_disputed(files, resolution)?;
        }
        Ok(tags)
    }
    /// An object that mentions a global without recording it was compiled to
    /// reach it untagged, and would fault were it tagged: tag only the globals
    /// every object that mentions them records, as LLD does.
    fn drop_disputed(&mut self, files: &[FileRef<'_>], resolution: &Resolution<'_>) -> Result<()> {
        if self.is_empty() {
            return Ok(());
        }
        // Per global, the objects that mention it less those that record it.
        let mut untagged = vec![0u32; resolution.globals.len()];
        for (file, globals) in files.iter().zip(&resolution.file_globals) {
            let recorded = if file.name_flags.memtag() { crate::symbol_bits(file)? } else { Vec::new() };
            let recorded = recorded.get(file.first_global..).unwrap_or_default();
            for (slot, global) in globals.iter().enumerate() {
                if let Some(count) = untagged.get_mut(global.index()) {
                    *count += u32::from(!recorded.get(slot).copied().unwrap_or(false));
                }
            }
        }
        let before = self.symbols.len();
        self.symbols.retain(|&id| {
            let Some(slot) = id.sym.index().checked_sub(files[id.file.index()].first_global) else { return true };
            untagged[resolution.file_globals[id.file.index()][slot].index()] == 0
        });
        if self.symbols.len() < before {
            self.bits.iter_mut().for_each(Vec::clear);
            for id in &self.symbols {
                let bits = &mut self.bits[id.file.index()];
                bits.resize(files[id.file.index()].symbols.len(), false);
                bits[id.sym.index()] = true;
            }
        }
        Ok(())
    }
    #[inline]
    fn extend_records<const LIVE: bool>(
        &mut self,
        records: impl Iterator<Item = bald_elf_abi::Rela>,
        files: &[FileRef<'_>],
        resolution: &Resolution<'_>,
        fi: usize,
        placements: &[&mut [Placement]],
    ) -> Result<()> {
        let symbol_count = files[fi].symbols.len();
        for record in records {
            let si = crate::membership_symbol(record, symbol_count)?;
            let target = InputSymbolId::from_usize_unchecked(fi, si);
            if let Some(origin) = origin(files, resolution, target) {
                if LIVE {
                    let object = &files[origin.file.index()];
                    let Some(section) = object.sym_real_section(origin.sym.index()) else { continue };
                    let placement = &placements[origin.file.index()][section.index()];
                    if placement.out_sec.output_section().is_none()
                        || object.sections[section.index()].sh_flags & 2 == 0
                    {
                        continue;
                    }
                }
                let bits = &mut self.bits[origin.file.index()];
                if bits.is_empty() {
                    bits.resize(files[origin.file.index()].symbols.len(), false);
                }
                if !bits[origin.sym.index()] {
                    bits[origin.sym.index()] = true;
                    self.symbols.push(origin);
                }
            }
        }
        Ok(())
    }
    pub fn symbols(&self) -> &[InputSymbolId] {
        &self.symbols
    }
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.symbols.is_empty()
    }
    /// Whether a winning tagged definition belongs to this input file.
    /// The membership bitmap is allocated only after recording a resolved member.
    #[inline]
    pub fn has_file(&self, file: usize) -> bool {
        self.bits.get(file).is_some_and(|bits| !bits.is_empty())
    }
    #[inline(always)]
    pub fn size(&self, files: &[FileRef<'_>], resolution: &Resolution<'_>, target: InputSymbolId) -> Option<u64> {
        if self.is_empty() {
            return None;
        }
        let id = origin(files, resolution, target)?;
        self.contains(id).then(|| files[id.file.index()].symbols[id.sym.index()].st_size)
    }
    #[inline(always)]
    pub fn global_size(&self, files: &[FileRef<'_>], resolution: &Resolution<'_>, target: GlobalId) -> Option<u64> {
        if self.is_empty() {
            return None;
        }
        let Definition::Section(id) = resolution.globals[target.index()].def else { return None };
        self.contains(id).then(|| files[id.file.index()].symbols[id.sym.index()].st_size)
    }
    #[inline(always)]
    fn contains(&self, id: InputSymbolId) -> bool {
        self.bits.get(id.file.index()).and_then(|bits| bits.get(id.sym.index())).copied().unwrap_or(false)
    }
}
#[inline(always)]
fn origin(files: &[FileRef<'_>], resolution: &Resolution<'_>, target: InputSymbolId) -> Option<InputSymbolId> {
    let object = &files[target.file.index()];
    if target.sym.index() < object.first_global {
        return Some(target);
    }
    let global = resolution.file_globals[target.file.index()][target.sym.index() - object.first_global];
    let Definition::Section(origin) = resolution.globals[global.index()].def else { return None };
    Some(origin)
}
