//! The values of names that the linker itself defines, such as `_end`.
use anyhow::{Context, Result};
use bald_elf_types::Arch;
use bald_layout_assign_state::{PreparedLayout, PreparedSymbols};
use bald_layout_assign_symbols::prep::GlobalPrep;
use bald_layout_script_imports::{PltEnd, plt_base};
use bald_resolve_types::start_stop_section_name;

/// The parts of a finished layout that decide the values.
pub struct LinkerNames<'a, 'link> {
    pub layout: &'a PreparedLayout<'link>,
    pub symbols: &'a PreparedSymbols,
    pub prep: &'a GlobalPrep,
    /// Where the image has its ELF header, if a segment loads it.
    pub header: Option<u64>,
    pub start_stop_renamed: &'a [(&'a [u8], &'a [u8])],
    pub shared: bool,
    pub lld: bool,
    /// GNU ld's built-in script places empty arrays and the ends around them.
    pub gnu_arrays: bool,
}

/// The ends of code, data and memory, and the start of the image.
#[derive(Clone, Copy)]
pub struct ImageEdges {
    pub header: Option<u64>,
    pub base: u64,
    pub exec_end: u64,
    pub file_backed_end: u64,
    pub bss_start: u64,
    /// The end of the image, already aligned if GNU ld aligns it.
    pub end: u64,
    pub lld: bool,
}

impl ImageEdges {
    /// The value of a traditional name for a place in the image.
    pub fn value(&self, name: &[u8]) -> Option<u64> {
        match name {
            b"_end" | b"end" => Some(self.end),
            b"_edata" | b"edata" => Some(self.file_backed_end),
            b"etext" | b"_etext" | b"__etext" => Some(self.exec_end),
            b"__bss_start" => Some(self.bss_start),
            b"__ehdr_start" => Some(self.header.unwrap_or(0)),
            b"__executable_start" | b"__dso_handle" => {
                Some(if self.lld { self.header.unwrap_or(0) } else { self.base })
            }
            _ => None,
        }
    }
}

impl<'a> LinkerNames<'a, '_> {
    /// `name` is neither assigned by a script nor an alias.
    pub fn value(&self, name: &'a [u8]) -> Result<u64> {
        if let Some(value) = self.prep.insert_bounds.as_ref().and_then(|bounds| bounds.value(name)) {
            return Ok(value);
        }
        if let Some(value) = self.edges().value(name) {
            return Ok(value);
        }
        if let Some(value) = self.gnu_value(name) {
            return Ok(value);
        }
        if let Some(value) = self.section_value(name) {
            return Ok(value);
        }
        self.table_value(name)
    }
    fn edges(&self) -> ImageEdges {
        ImageEdges {
            header: self.header,
            base: self.layout.image.base,
            exec_end: self.prep.exec_end,
            file_backed_end: self.prep.file_backed_end,
            bss_start: if self.lld {
                self.bounds::<false>(self.prep.bss_section(&self.symbols.by_name)).0
            } else {
                self.prep.bss_start
            },
            end: bald_layout_symbol_range::end_value(self.prep.image_end, self.prep.arch, self.prep.gnu_end),
            lld: self.lld,
        }
    }
    /// The names that only GNU ld's scripts for some targets define.
    fn gnu_value(&self, name: &[u8]) -> Option<u64> {
        if self.prep.gnu_end {
            match name {
                b"__bss_start__" => return Some(self.prep.bss_start),
                b"__bss_end__" | b"_bss_end__" => {
                    let stop = self
                        .symbols
                        .by_name
                        .get(b".bss".as_slice())
                        .map(|id| &self.layout.sections.outsecs[*id])
                        .filter(|section| section.size != 0)
                        .map_or(self.prep.bss_start, |section| {
                            (section.addr + section.size).next_multiple_of(self.prep.arch.word_size())
                        });
                    return Some(stop);
                }
                _ => {}
            }
        }
        if matches!(name, b"__end__" | b"__BSS_END__") {
            return Some(bald_layout_symbol_range::end_value(self.prep.image_end, self.prep.arch, self.prep.gnu_end));
        }
        if name == b"__SDATA_BEGIN__" && !self.symbols.by_name.contains_key(b".sdata".as_slice()) {
            return Some(self.prep.file_backed_end);
        }
        let (section, end) = bald_elf_reserved_symbols::gnu_bound(name)?;
        let (start, stop) = self.array_bounds(section);
        let value = if end { stop } else { start };
        Some(if end && section == b".bss" { value.next_multiple_of(self.prep.arch.word_size()) } else { value })
    }
    /// The names for the start or the end of an output section.
    fn section_value(&self, name: &'a [u8]) -> Option<u64> {
        if let Some((array, end)) = bald_elf_types::array_bound(name) {
            let (start, stop) = self.array_bounds(array);
            return Some(if end { stop } else { start });
        }
        if let Some(suffix) = name.strip_prefix(b"__start_") {
            return Some(self.bounds::<false>(start_stop_section_name(self.start_stop_renamed, suffix)).0);
        }
        if let Some(suffix) = name.strip_prefix(b"__stop_") {
            return Some(self.bounds::<false>(start_stop_section_name(self.start_stop_renamed, suffix)).1);
        }
        if let Some(section) = name.strip_prefix(b".startof.") {
            return Some(self.bounds::<false>(section).0);
        }
        if let Some(section) = name.strip_prefix(b".sizeof.") {
            let (start, end) = self.bounds::<false>(section);
            return Some(end - start);
        }
        if let Some(section) = name.strip_prefix(b"__phys_start_") {
            return Some(self.bounds::<true>(section).0);
        }
        if let Some(section) = name.strip_prefix(b"__phys_stop_") {
            return Some(self.bounds::<true>(section).1);
        }
        match name {
            // A script can place `.dynamic` in a program that has no such table, for example after `--as-needed` dropped its only
            // library. Startup code takes a null `_DYNAMIC` as the sign of that.
            b"_DYNAMIC" if self.layout.dyn_info.is_none() && !self.lld => Some(0),
            b"_DYNAMIC" => Some(self.bounds::<false>(b".dynamic").0),
            b"_PROCEDURE_LINKAGE_TABLE_" => {
                match plt_base(self.prep.arch, |name| self.symbols.by_name.get(name).copied()) {
                    Ok(section) => Some(self.layout.sections.outsecs[section].addr),
                    Err(PltEnd::Code) => Some(self.prep.exec_end),
                    Err(PltEnd::Data) => Some(self.prep.file_backed_end),
                }
            }
            // ld.lld keeps an empty `.ARM.exidx`.
            b"__exidx_start" | b"__exidx_end" if self.lld && !self.symbols.by_name.contains_key(&b".ARM.exidx"[..]) => {
                Some(self.array_bounds(b".ARM.exidx").0)
            }
            b"__exidx_start" => Some(self.bounds::<false>(b".ARM.exidx").0),
            b"__exidx_end" => Some(self.bounds::<false>(b".ARM.exidx").1),
            _ => None,
        }
    }
    /// The names for tables that the linker writes, and for base registers.
    fn table_value(&self, name: &[u8]) -> Result<u64> {
        Ok(match name {
            b"__GNU_EH_FRAME_HDR" => {
                self.layout.synthetic.eh_hdr_sec.map_or(0, |section| self.layout.sections.outsecs[section].addr)
            }
            b"_GLOBAL_OFFSET_TABLE_" => self.layout.synthetic.got_base,
            b"_TLS_MODULE_BASE_" => self.prep.module_base(self.shared, self.layout.synthetic.tls.as_ref()),
            b"__global_pointer$" => self.prep.gp_anchor,
            b".TOC." => {
                // GNU's TOC starts at the output section named `.got`, whatever it holds.
                let named = (!self.lld).then(|| self.bounds::<false>(b".got").0).filter(|&got| got != 0);
                let got = named.unwrap_or(self.layout.synthetic.got_addr);
                let toc = (!self.lld).then(|| self.bounds::<false>(b".toc").0).filter(|&toc| toc != 0);
                bald_elf_ppc64::toc_pointer(got, toc, self.lld)
            }
            b"_SDA_BASE_" if self.lld => 0,
            b"_SDA_BASE_" => match self.bounds::<false>(b".sdata").0 {
                0 => 0,
                sdata => sdata + 0x8000,
            },
            b"_SDA2_BASE_" => {
                let base = [b".sdata2".as_slice(), b".sbss2", b".got"]
                    .into_iter()
                    .map(|name| self.bounds::<false>(name).0)
                    .find(|&address| address != 0);
                base.map_or(0, |address| address.wrapping_add(0x8000))
            }
            // As GNU ld for ARM, whose tables have no addends.
            b"__rela_iplt_start" if !self.lld && self.prep.arch.is_arm() => self.iplt_bounds()?.1,
            b"__rela_iplt_start" | b"__rel_iplt_start" => self.iplt_bounds()?.0,
            b"__rela_iplt_end" | b"__rel_iplt_end" => self.iplt_bounds()?.1,
            _ => anyhow::bail!("undefined or cyclic linker alias `{}`", String::from_utf8_lossy(name)),
        })
    }
    /// The relocations of IFUNCs in a static image.
    fn iplt_bounds(&self) -> Result<(u64, u64)> {
        let (start, end) = self.symbols.rela_iplt_bounds;
        if (start, end) == (0, 0) {
            if self.lld {
                let header = self.header.unwrap_or(self.layout.image.base);
                return Ok((header, header));
            }
            if self.gnu_arrays {
                // GNU x86-64 ld aligns even an empty Elf64_Rela range after notes.
                let align = if self.prep.arch == Arch::X86_64 { 8 } else { 1 };
                let dot = self.prep.empty_statement_dots[2];
                let dot = dot.checked_next_multiple_of(align).context("IPLT range overflow")?;
                return Ok((dot, dot));
            }
        }
        Ok((start, end))
    }
    fn bounds<const LOAD: bool>(&self, name: &[u8]) -> (u64, u64) {
        bald_layout_symbol_range::section_bounds(
            &self.layout.sections.outsecs,
            &self.symbols.by_name,
            name,
            LOAD,
            self.gnu_arrays.then_some(self.prep.empty_statement_dots[1]),
        )
    }
    fn array_bounds(&self, name: &[u8]) -> (u64, u64) {
        bald_layout_symbol_range::array_bounds(
            &self.layout.sections.outsecs,
            &self.symbols.by_name,
            name,
            // ld.lld defines a missing array's bounds at the start of .text,
            // within reach of PC-relative references, else at the headers.
            match self.symbols.by_name.get(b".text".as_slice()) {
                Some(text) if self.lld => self.layout.sections.outsecs[*text].addr,
                _ if self.lld => self.header.unwrap_or(self.layout.image.base),
                _ if name == b".data" => self.prep.data_start,
                _ => self.layout.image.base,
            },
            self.gnu_arrays.then_some((self.prep.image_end, self.prep.empty_statement_dots[0])),
        )
    }
}
