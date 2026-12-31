//! Parse-time placement hints for ordinary sections of LLD-mode links
//! without a linker script.
//!
//! Classification's pre-pass otherwise reads every kept section's header
//! and name again, long after parse brought them into cache. A hint records
//! what the pre-pass would decide in one word: the section's output name
//! from a fixed table, whether it is allocated (debug policy then cannot
//! drop it), and the TLS flag its LLD contract compares. Anything unusual
//! (merge strings, link order, notes, arrays, `.eh_frame`, small data,
//! compressed or ARM sections) gets no hint and takes the full path.
use bald_elf_abi::Shdr;
use bald_elf_types::{
    SHF_ALLOC, SHF_EXCLUDE, SHF_EXECINSTR, SHF_LINK_ORDER, SHF_MERGE, SHF_TLS, SHF_WRITE, SHT_NOBITS, SHT_PROGBITS,
};
use bald_input_policy::warnings::Sections;
use bald_layout_bin_names::{DebugOutput, SectionDisposition};

/// Output names a hint can carry. Each placed hinted section's input name
/// maps here under `orphan_output_name`; non-allocated ones keep their own.
const SPELLINGS: &[&[u8]] = &[
    b".text",
    b".rodata",
    b".data",
    b".bss",
    b".data.rel.ro",
    b".tdata",
    b".tbss",
    b".gcc_except_table",
    b".ltext",
    b".lrodata",
    b".ldata",
    b".lbss",
    b".bss.rel.ro",
    b".debug_info",
    b".debug_abbrev",
    b".debug_line",
    b".debug_ranges",
    b".debug_aranges",
    b".debug_addr",
    b".debug_rnglists",
    b".debug_loclists",
    b".debug_loc",
    b".debug_frame",
    b".debug_str_offsets",
    b".debug_types",
    b".debug_macro",
    b".debug_names",
    b".debug_gnu_pubnames",
    b".debug_gnu_pubtypes",
    b".debug_pubnames",
    b".debug_pubtypes",
    b".debug_cu_index",
    b".debug_tu_index",
];

// Preserve the parse-time index in the canonical slice itself. Each name starts
// one row after the previous name, regardless of the binary's load address.
const ROW_BYTES: usize = {
    let mut width = 1usize;
    let mut i = 0;
    while i < SPELLINGS.len() {
        if SPELLINGS[i].len() > width {
            width = SPELLINGS[i].len();
        }
        i += 1;
    }
    width.next_power_of_two()
};
static ROWS: [[u8; ROW_BYTES]; SPELLINGS.len()] = {
    let mut rows = [[0; ROW_BYTES]; SPELLINGS.len()];
    let mut i = 0;
    while i < rows.len() {
        rows[i].split_at_mut(SPELLINGS[i].len()).0.copy_from_slice(SPELLINGS[i]);
        i += 1;
    }
    rows
};

pub const NAMES: &[&[u8]] = &{
    let mut names: [&[u8]; SPELLINGS.len()] = [&[]; SPELLINGS.len()];
    let mut i = 0;
    while i < names.len() {
        names[i] = ROWS[i].split_at(SPELLINGS[i].len()).0;
        i += 1;
    }
    names
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HintedName(usize);

impl HintedName {
    /// Recover a slot only for the complete slice produced by the parser.
    #[inline]
    pub fn from_output(output: &[u8]) -> Option<Self> {
        let offset = output.as_ptr().addr().wrapping_sub(ROWS.as_ptr().addr());
        let index = offset / ROW_BYTES;
        let canonical = *NAMES.get(index)?;
        std::ptr::eq(canonical, output).then_some(Self(index))
    }

    #[inline]
    pub fn index(self) -> usize {
        self.0
    }

    #[inline]
    pub fn bytes(self) -> &'static [u8] {
        NAMES[self.0]
    }
}

const ALLOC: u32 = 1 << 31;
const TLS: u32 = 1 << 30;
const NAME: u32 = 0xff;

/// Output names `plain_hint` decides, as `NAMES` indexes plus one:
/// `.text`, `.rodata`, `.data`, `.bss`, `.data.rel.ro`, `.bss.rel.ro`.
const PLAIN: [u32; 6] = [1, 2, 3, 4, 5, 13];

/// Group membership affects selection, but doesn't change where an
/// ordinary code or data section goes or make it a GC root.
pub const PLAIN_FLAGS: u64 = SHF_ALLOC | SHF_WRITE | SHF_EXECINSTR | bald_elf_types::SHF_GROUP;

/// The hint of an allocated section with only [`PLAIN_FLAGS`]
/// named `.text`, `.rodata`, `.data`, `.data.rel.ro`
/// (`PROGBITS`), `.bss` or `.bss.rel.ro` (`NOBITS`), or one of their dotted
/// children: what `hint` gives it, from one byte dispatch. None for any other
/// section, including kept text prefixes (`hint` decides those).
#[inline]
pub fn plain_hint(shdr: &Shdr, name: &[u8], machine: u16, keep_text_prefix: bool) -> Option<u32> {
    let flags = shdr.sh_flags;
    if machine == bald_elf_types::EM_ARM || flags & SHF_ALLOC == 0 || flags & !PLAIN_FLAGS != 0 {
        return None;
    }
    let under = |prefix: &[u8]| name.starts_with(prefix) && name.get(prefix.len()).is_none_or(|&byte| byte == b'.');
    let index = match (shdr.sh_type, name.get(1)) {
        (SHT_PROGBITS, Some(b't')) if under(b".text") => {
            let suffix = name.strip_prefix(b".text.");
            if keep_text_prefix && suffix.is_some_and(|suffix| bald_layout_bin_names::kept_text_group(suffix) != 0) {
                return None;
            }
            0
        }
        (SHT_PROGBITS, Some(b'r')) if under(b".rodata") => 1,
        (SHT_PROGBITS, Some(b'd')) if under(b".data.rel.ro") => 4,
        (SHT_PROGBITS, Some(b'd')) if under(b".data") => 2,
        (SHT_NOBITS, Some(b'b')) if under(b".bss.rel.ro") => 12,
        (SHT_NOBITS, Some(b'b')) if under(b".bss") => 3,
        _ => return None,
    };
    Some((1 + index) | ALLOC)
}

/// Distinct hint keys (`key`).
pub const KEYS: usize = 256;

/// A dense key for a nonzero hint: its name index with its allocation and
/// TLS bits, in a byte. Everything a hint decides follows from it.
#[inline]
pub fn key(hint: u32) -> Option<usize> {
    let name = hint & NAME;
    (name != 0 && name < 64)
        .then(|| name as usize | usize::from(hint & ALLOC != 0) << 6 | usize::from(hint & TLS != 0) << 7)
}

/// Whether `hint` names one of `plain_hint`'s outputs: a section of that
/// shape is then neither GC-pinned by name nor `.eh_frame` or `.sframe`.
#[inline]
pub fn is_plain(hint: u32) -> bool {
    PLAIN.contains(&(hint & NAME))
}

/// The hint for an LLD-mode, scriptless, non-relocatable link's section
/// `shdr` named `name` in `object_name`, or zero.
pub fn hint(shdr: &Shdr, name: &[u8], machine: u16, object_name: &str, keep_text_prefix: bool) -> u32 {
    match plain_hint(shdr, name, machine, keep_text_prefix) {
        Some(hint) => hint,
        None => general_hint(shdr, name, machine, object_name, keep_text_prefix),
    }
}

fn general_hint(shdr: &Shdr, name: &[u8], machine: u16, object_name: &str, keep_text_prefix: bool) -> u32 {
    if machine == bald_elf_types::EM_ARM
        || !matches!(shdr.sh_type, SHT_PROGBITS | SHT_NOBITS)
        || shdr.sh_flags & (SHF_MERGE | SHF_LINK_ORDER | SHF_EXCLUDE | bald_elf_types::SHF_COMPRESSED) != 0
        || name.starts_with(b".zdebug")
        || name.get(1) == Some(&b's')
        || name.starts_with(b".gnu.")
        || name == b".eh_frame"
    {
        return 0;
    }
    let alloc = shdr.sh_flags & SHF_ALLOC != 0;
    let output = bald_layout_bin_names::orphan_output_name(object_name, name, keep_text_prefix, true);
    // A non-allocated section keeps its own name, so the pre-pass can apply
    // the debug policy to the table's copy of it.
    if !alloc && output != name {
        return 0;
    }
    let Some(code) = code(output) else {
        return 0;
    };
    code | if alloc { ALLOC } else { 0 } | if shdr.sh_flags & SHF_TLS != 0 { TLS } else { 0 }
}

/// The index of `output` in `NAMES`, plus one.
#[inline(always)]
fn code(output: &[u8]) -> Option<u32> {
    // Dispatch by bytes without scanning its 33 names.
    let index = match output {
        b".text" => 0,
        b".rodata" => 1,
        b".data" => 2,
        b".bss" => 3,
        b".data.rel.ro" => 4,
        b".tdata" => 5,
        b".tbss" => 6,
        b".gcc_except_table" => 7,
        b".ltext" => 8,
        b".lrodata" => 9,
        b".ldata" => 10,
        b".lbss" => 11,
        b".bss.rel.ro" => 12,
        b".debug_info" => 13,
        b".debug_abbrev" => 14,
        b".debug_line" => 15,
        b".debug_ranges" => 16,
        b".debug_aranges" => 17,
        b".debug_addr" => 18,
        b".debug_rnglists" => 19,
        b".debug_loclists" => 20,
        b".debug_loc" => 21,
        b".debug_frame" => 22,
        b".debug_str_offsets" => 23,
        b".debug_types" => 24,
        b".debug_macro" => 25,
        b".debug_names" => 26,
        b".debug_gnu_pubnames" => 27,
        b".debug_gnu_pubtypes" => 28,
        b".debug_pubnames" => 29,
        b".debug_pubtypes" => 30,
        b".debug_cu_index" => 31,
        b".debug_tu_index" => 32,
        _ => return None,
    };
    Some(1 + index)
}

/// What a nonzero hint decided.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Hinted {
    /// The output name; also the input name of a non-allocated section.
    pub output: &'static [u8],
    pub alloc: bool,
    /// The TLS flag `bald_elf_section_contracts` compares.
    pub tls: u64,
}

impl Hinted {
    pub fn of(hint: u32) -> Option<Self> {
        let index = (hint & NAME).checked_sub(1)?;
        Some(Self {
            output: NAMES.get(index as usize)?,
            alloc: hint & ALLOC != 0,
            tls: if hint & TLS != 0 { SHF_TLS } else { 0 },
        })
    }

    /// Whether `debug` keeps the section, as `section_disposition_in` would.
    pub fn placed(self, debug: DebugOutput) -> bool {
        if self.alloc {
            return true;
        }
        // No table name is a warning section, so warnings do not matter.
        let header = Shdr { sh_type: SHT_PROGBITS, ..bytemuck::Zeroable::zeroed() };
        matches!(
            bald_layout_bin_names::section_disposition_in(&header, self.output, debug, Sections::Absent),
            SectionDisposition::Placed
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn plain_hints_match_the_general_path() {
        use bald_elf_types::{EM_X86_64, SHF_EXECINSTR, SHF_GROUP, SHF_WRITE, SHT_NOBITS, SHT_PROGBITS};
        let names: [&[u8]; 16] = [
            b".text",
            b".text.f",
            b".text.hot.f",
            b".text.unlikely",
            b".textx",
            b".rodata",
            b".rodata.x",
            b".data",
            b".data.rel.ro",
            b".data.rel.ro.local",
            b".data.x",
            b".bss",
            b".bss.x",
            b".bss.rel.ro",
            b".tdata",
            b".bssx",
        ];
        let mut answered = 0;
        for name in names {
            for kind in [SHT_PROGBITS, SHT_NOBITS] {
                for flags in [
                    SHF_ALLOC,
                    SHF_ALLOC | SHF_WRITE,
                    SHF_ALLOC | SHF_EXECINSTR,
                    SHF_ALLOC | SHF_EXECINSTR | SHF_GROUP,
                    SHF_ALLOC | SHF_GROUP,
                    SHF_ALLOC | SHF_TLS,
                    0,
                ] {
                    for keep in [false, true] {
                        let shdr = Shdr { sh_type: kind, sh_flags: flags, ..bytemuck::Zeroable::zeroed() };
                        if let Some(plain) = plain_hint(&shdr, name, EM_X86_64, keep) {
                            answered += 1;
                            assert_eq!(plain, general_hint(&shdr, name, EM_X86_64, "a.o", keep), "{name:?}");
                            assert!(is_plain(plain));
                        }
                    }
                }
            }
        }
        assert!(answered > 40);
    }
}
