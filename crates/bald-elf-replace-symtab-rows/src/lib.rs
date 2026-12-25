#![forbid(unsafe_code)]

//! Which of the image's rows stay in `.symtab` when a patch re-places objects, and in which section.

use bald_dwarf_retire::jumps::{STUB, THUNK};
use bald_elf_replace_copies::entry::Pinned;
use bald_elf_replace_elf::{Symbol, string};
use bald_elf_replace_plan::WeakBinding;
use bald_elf_replace_spans::Spans;
use bald_elf_types::{STB_LOCAL, STB_WEAK, STT_FILE, STT_SECTION, STT_TLS};
use rustc_hash::{FxHashMap, FxHashSet};

/// If GDB might find another function by that name, the function's body has
/// this second name, and the jump is a thunk to that.
pub const MOVED: &[u8] = b".moved";
/// Whether `name`, of a local symbol in code a patch replaces, is one that
/// a patch gave a jump.
pub fn jump(name: &[u8]) -> bool {
    name.starts_with(THUNK) || name.ends_with(STUB) || name.ends_with(MOVED)
}

/// What says that a row goes. Each of the image's rows is kept, or goes, by
/// itself: every core reads its share of a table of a million.
pub struct Rows<'a, T, S, N> {
    pub strings: &'a [u8],
    /// The ranges that the patch lays out again.
    pub old: &'a Spans,
    /// What the objects had there: the names of their globals and locals.
    pub globals: &'a FxHashSet<&'a [u8]>,
    pub locals: &'a FxHashSet<&'a [u8]>,
    /// Their names of empty sections, which are at an address in no range.
    pub empty: &'a FxHashSet<(&'a [u8], u64)>,
    /// Their definitions at addresses folding made other sections' too.
    pub shared: &'a FxHashMap<&'a [u8], u64>,
    /// What stays where it is and an object laid out again names once more.
    pub again: &'a FxHashSet<(&'a [u8], u64)>,
    /// Where each object's names are now.
    pub defined: &'a [FxHashMap<Vec<u8>, Pinned>],
    /// The data the patch moves: its names, with the address and room it had.
    pub moved: &'a [(Vec<u8>, u64, u64)],
    pub rebound: Option<&'a FxHashMap<&'a [u8], WeakBinding>>,
    pub unimported: &'a FxHashSet<&'a [u8]>,
    /// The image's sections of unwind records.
    pub frames: &'a [bool],
    pub riscv: bool,
    /// Whether a thread-local name goes.
    pub thread_local: T,
    /// The section that has an address now.
    pub section_of: S,
    /// The new number of a section of the image.
    pub number: N,
}

/// Whether a RISC-V link gives the bound of a range this name, or the address its global pointer holds.
fn bound_of_riscv(name: &[u8]) -> bool {
    matches!(name, b"__DATA_BEGIN__" | b"__SDATA_BEGIN__" | b"__BSS_END__" | b"__global_pointer$")
}

impl<T: Fn(&Symbol) -> bool, S: Fn(u64) -> u32, N: Fn(u32) -> u32> Rows<'_, T, S, N> {
    #[inline]
    fn name(&self, symbol: &Symbol) -> &[u8] {
        string(self.strings, symbol.name).unwrap_or_default()
    }

    /// Whether the patch lays the definition out elsewhere, or drops it, and
    /// leaves what is at its address to the sections folded with it.
    fn left(&self, symbol: &Symbol) -> bool {
        let name = self.name(symbol);
        self.shared.get(name) == Some(&symbol.value)
            && !self.defined.iter().any(|names| names.get(name).is_some_and(|now| now.address == symbol.value))
    }

    /// Whether an object that the patch lays out again had the name in one of its ranges.
    fn recorded(&self, symbol: &Symbol) -> bool {
        let name = self.name(symbol);
        // Full links localize hidden globals. Retire their old
        // entries too, rather than append a second definition.
        // So does a jump's, which this patch names anew.
        self.globals.contains(name) || symbol.binding() == STB_LOCAL && (self.locals.contains(name) || jump(name))
    }

    /// Whether the patch names again what stays where it is. No folded input does so in an ordinary edit.
    fn again(&self, symbol: &Symbol) -> bool {
        !self.again.is_empty() && self.again.contains(&(self.name(symbol), symbol.value))
    }

    /// Whether the patch lays out again what is at the address of the definition.
    fn touched(&self, symbol: &Symbol) -> bool {
        self.old.contains(symbol.value)
            || !self.empty.is_empty() && self.empty.contains(&(self.name(symbol), symbol.value))
    }

    /// Whether the patch binds a weak name anew that nothing defined.
    fn bound(&self, symbol: &Symbol) -> bool {
        let Some(names) = self.rebound else { return false };
        symbol.binding() == STB_WEAK && string(self.strings, symbol.name).is_some_and(|name| names.contains_key(name))
    }

    /// Whether the patch takes the import out, which is named with its version here.
    fn removed(&self, symbol: &Symbol) -> bool {
        if self.unimported.is_empty() {
            return false;
        }
        let name = self.name(symbol);
        let name = &name[..name.iter().position(|&byte| byte == b'@').unwrap_or(name.len())];
        self.unimported.contains(name)
    }

    /// Whether a name that another input gave data the patch moves (a script's or `--defsym`'s alias) would be left behind.
    fn stranded(&self, symbol: &Symbol) -> bool {
        if !self.moved.iter().any(|&(_, at, room)| at <= symbol.value && symbol.value - at < room) {
            return false;
        }
        let name = self.name(symbol);
        !bald_elf_reserved_symbols::is_linker_defined(name) && !(self.riscv && bound_of_riscv(name))
    }

    /// Whether the row of a definition goes, whose address is `touched`.
    fn gone(&self, symbol: &Symbol, touched: bool) -> bool {
        if matches!(symbol.kind(), STT_FILE | STT_SECTION) {
            return false;
        }
        !self.shared.is_empty() && self.left(symbol) || (touched || self.again(symbol)) && self.recorded(symbol)
    }

    /// The row of what stays in its section, which can have another number now.
    fn renumbered(&self, symbol: &Symbol) -> Symbol {
        Symbol { shndx: (self.number)(symbol.shndx), ..*symbol }
    }

    /// The row with the section it is in now.
    fn placed(&self, symbol: &Symbol, touched: bool) -> Symbol {
        // Padding after an output section can legitimately own symbols.
        // Only changed ranges and rebuilt unwind data need a new owner.
        if touched || self.frames.get(symbol.shndx as usize) == Some(&true) {
            return Symbol { shndx: (self.section_of)(symbol.value), ..*symbol };
        }
        self.renumbered(symbol)
    }

    /// The row of a definition as it stays, if it does.
    fn definition(&self, symbol: &Symbol, global: bool) -> Result<Option<Symbol>, String> {
        let touched = self.touched(symbol);
        if self.gone(symbol, touched) {
            return Ok(None);
        }
        if global && self.stranded(symbol) {
            return Err(format!("{} names data that moves", String::from_utf8_lossy(self.name(symbol))));
        }
        Ok(Some(self.placed(symbol, touched)))
    }

    /// The row as it stays, if it does.
    pub fn keep(&self, symbol: &Symbol, global: bool) -> Result<Option<Symbol>, String> {
        let goes = if symbol.in_section() {
            if symbol.kind() != STT_TLS {
                return self.definition(symbol, global);
            }
            (self.thread_local)(symbol)
        } else {
            // What is absolute stays.
            symbol.shndx == 0 && (global && self.bound(symbol) || self.removed(symbol))
        };
        Ok(if goes { None } else { Some(self.renumbered(symbol)) })
    }
}
