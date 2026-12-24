pub mod chase;
pub mod conditional;
pub mod late;
pub mod roots;

use bald_elf_abi::{Shdr, Sym};
use bald_elf_types::SHF_LINK_ORDER;
use bald_gc_pre::{FdeRecords, GcPre};
use bald_input_types::{FileId, FileRef, InputSectionId, SectionId, SymbolId};
use bald_parallel_write::prefetch_read;
use rayon::prelude::*;
/// One .eh_frame FDE's conditional edge: a live function keeps its LSDA
/// (and what the LSDA references) alive, but never the reverse.
pub struct Fde {
    pub func: InputSectionId,
    pub lsda_start: u32,
    pub lsda_len: u32,
}

pub struct ArmedFdeGroup {
    pub fdes: Vec<Fde>,
    pub lsdas: Vec<InputSectionId>,
}

#[derive(Default)]
pub struct ArmedFdes {
    pub groups: Vec<ArmedFdeGroup>,
    /// Whether the last group is the `__start_`/`__stop_` one, where all
    /// referrers of a marker name the same range of sections.
    pub start_stop: bool,
}

impl ArmedFdes {
    /// How many groups come before the `__start_`/`__stop_` one.
    pub fn shared(&self) -> usize {
        self.groups.len() - usize::from(self.start_stop)
    }
}

/// Every mode arms an FDE's LSDA and personality conditionally, as GNU ld
/// does. LLD rooted a FDE's non-executable, ungrouped targets outright, so a
/// `.gcc_except_table.<f>` kept its dead function alive (LLD #165139,
/// #229725).
pub fn arm_fdes<F>(par: &bald_par::Par, pre: &GcPre, files: &[FileRef], target_of: &F) -> ArmedFdes
where
    F: Fn(FileId, SymbolId) -> Option<InputSectionId> + Sync,
{
    let arm_group = |file: FileId, fdes: FdeRecords<'_>| {
        let symbols = files.get(file.index()).map_or(&[][..], |object| object.symbols);
        arm_records(symbols, fdes, &|symbol| target_of(file, symbol))
    };
    let groups: Vec<ArmedFdeGroup> =
        { par.iter(&pre.fde_groups).map(|&group| arm_group(group.file(), pre.group_fdes(group))).collect() };
    ArmedFdes { groups, start_stop: false }
}

/// The conditional edges of one file's `records`: from the section of each
/// function to those of its LSDA and personality. A function without a
/// section has none.
#[inline]
fn arm_records<F>(symbols: &[Sym], records: FdeRecords<'_>, section_of: &F) -> ArmedFdeGroup
where
    F: Fn(SymbolId) -> Option<InputSectionId>,
{
    let mut out = ArmedFdeGroup { fdes: Vec::new(), lsdas: Vec::new() };
    let mut ahead = records.clone();
    for _ in 0..8 {
        ahead.next();
    }
    for (function, names) in records {
        // The function symbol eight FDEs ahead: its section index is
        // the first, scattered, load `section_of` takes.
        if let Some((ahead, _)) = ahead.next()
            && let Some(symbol) = symbols.get(ahead.index())
        {
            prefetch_read(symbol);
        }
        let Some(func) = section_of(function) else {
            continue;
        };
        let start = out.lsdas.len();
        for &name in names {
            if let Some(section) = section_of(name) {
                out.lsdas.push(section);
            }
        }
        out.fdes.push(Fde { func, lsda_start: start as u32, lsda_len: (out.lsdas.len() - start) as u32 });
    }
    out
}

/// The conditional edges of the `__start_`/`__stop_` markers: from each
/// section that refers to one to those that it selects. A referrer comes with
/// the place of these in `targets`. All that share it name one range.
pub fn marker_group(targets: &[Vec<InputSectionId>], referrers: &[(InputSectionId, u32)]) -> ArmedFdeGroup {
    let mut group = ArmedFdeGroup { fdes: Vec::with_capacity(referrers.len()), lsdas: Vec::new() };
    let mut starts = Vec::with_capacity(targets.len());
    for selected in targets {
        starts.push(group.lsdas.len() as u32);
        group.lsdas.extend_from_slice(selected);
    }
    for &(func, name) in referrers {
        let name = name as usize;
        group.fdes.push(Fde { func, lsda_start: starts[name], lsda_len: targets[name].len() as u32 });
    }
    group
}

/// SHF_LINK_ORDER sections (`__patchable_function_entries`, 32-bit ARM's
/// `.ARM.exidx`) hang off the section they describe the way an LSDA hangs
/// off an FDE: a live section keeps its dependents (and what they refer
/// to) alive, and a dependent alone keeps nothing — as in lld, whose
/// `__start_`/`__stop_` roots skip them too.
pub fn append_link_order_edges(par: &bald_par::Par, files: &[FileRef], out: &mut Vec<ArmedFdeGroup>) {
    if let [object] = files {
        if let Some(group) = link_order_group(0, object) {
            out.push(group);
        }
    } else {
        par.extend(out, par.iter(files).enumerate().filter_map(|(file, &object)| link_order_group(file, object)));
    }
}

fn link_order_group(fi: usize, obj: FileRef<'_>) -> Option<ArmedFdeGroup> {
    if !obj.may_have_link_order && obj.e_machine != bald_elf_types::EM_ARM {
        return None;
    }
    // A bounded hint avoids a second section walk and the first
    // few vector growth steps without reserving for unrelated sections.
    let room = if obj.may_have_link_order { obj.sections.len().min(16) } else { 0 };
    let mut group = ArmedFdeGroup { fdes: Vec::with_capacity(room), lsdas: Vec::with_capacity(room) };
    let file = FileId::from_usize_unchecked(fi);
    // Off ARM, a dependent is a link-order section, which parse listed.
    if obj.e_machine != bald_elf_types::EM_ARM && !obj.link_order_sections.is_empty() {
        group.add_listed(file, obj.sections, obj.link_order_sections);
    } else {
        group.add_all(file, obj.sections);
    }
    (!group.fdes.is_empty()).then_some(group)
}

impl ArmedFdeGroup {
    fn add_listed(&mut self, file: FileId, sections: &[Shdr], indices: &[u32]) {
        for &index in indices {
            self.add_section(file, sections, index as usize);
        }
    }

    fn add_all(&mut self, file: FileId, sections: &[Shdr]) {
        for index in 0..sections.len() {
            self.add_section(file, sections, index);
        }
    }

    /// Keep this section alive with the one that it describes, if there is one.
    #[inline]
    fn add_section(&mut self, file: FileId, sections: &[Shdr], index: usize) {
        const SHT_ARM_EXIDX: u32 = 0x7000_0001;
        let section = &sections[index];
        if section.sh_flags & SHF_LINK_ORDER == 0 && section.sh_type != SHT_ARM_EXIDX {
            return;
        }
        let link = section.sh_link as usize;
        if link == 0 || link >= sections.len() {
            return;
        }
        let owner = InputSectionId::new(file, SectionId::from_usize_unchecked(link));
        self.add(owner, InputSectionId::new(file, SectionId::from_usize_unchecked(index)));
    }

    /// Keep `dependent` alive with `func`.
    #[inline]
    fn add(&mut self, func: InputSectionId, dependent: InputSectionId) {
        // Consecutive dependents of one section activate together. One
        // trigger avoids repeating the same liveness test and allocation.
        if let Some(last) = self.fdes.last_mut()
            && last.func == func
        {
            last.lsda_len += 1;
        } else {
            self.fdes.push(Fde { func, lsda_start: self.lsdas.len() as u32, lsda_len: 1 });
        }
        self.lsdas.push(dependent);
    }
}

/// The sections that stay alive with the function of `fde`, a member of `group`.
#[inline]
fn dependents<'a>(group: &'a ArmedFdeGroup, fde: &Fde) -> &'a [InputSectionId] {
    let start = fde.lsda_start as usize;
    &group.lsdas[start..start + fde.lsda_len as usize]
}

/// The live sections of a link, as [`expand_live_dependents`] reads and extends them.
pub trait Marks {
    fn live(&self, section: InputSectionId) -> bool;
    /// Mark `target`, which `source` keeps. Returns whether it is newly marked.
    fn mark(&mut self, source: InputSectionId, target: InputSectionId) -> bool;
    /// Mark what the newly marked `section` refers to, adding it to `found`.
    fn expand(&mut self, section: InputSectionId, found: &mut Vec<InputSectionId>);
}

/// Expand a serial group's newly activated sources immediately. The flag
/// retains another fixpoint round even when a source has no ordinary edges.
pub fn expand_live_dependents(group: &ArmedFdeGroup, marks: &mut impl Marks) -> (Vec<InputSectionId>, bool) {
    let mut found = Vec::new();
    let mut changed = false;
    for fde in &group.fdes {
        if marks.live(fde.func) {
            for &target in dependents(group, fde) {
                if marks.mark(fde.func, target) {
                    changed = true;
                    marks.expand(target, &mut found);
                }
            }
        }
    }
    (found, changed)
}
