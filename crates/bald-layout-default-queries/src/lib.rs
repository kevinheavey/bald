//! Preserve GNU default descriptions queried after GC emptied their inputs.
mod policy;
use bald_elf_types::{Arch, SHF_ALLOC, SHF_TLS, SHF_WRITE};
use bald_layout_script_types::OutSecs;
use bald_layout_user_placement::empty_data::Cursor;
use bald_output_section_bits::BackendMetadata;
use bald_script_expr::Expr;
use bald_script_sections::Sections;
use rustc_hash::FxHashSet;
use std::cell::RefCell;

pub fn materialize(
    outputs: &mut OutSecs,
    script: Option<&Sections>,
    arch: Arch,
    shared: bool,
    headerless: bool,
    magic: bald_args_elf::Magic,
) {
    let Some(script) = script.filter(|s| !s.lld && (s.default_precedes || s.insert().is_some())) else {
        return;
    };
    let addressed = RefCell::new(FxHashSet::default());
    let names = script.refs(|expression, names| collect(expression, names, &mut addressed.borrow_mut()));
    let addressed = addressed.into_inner();
    for name in names {
        if outputs.by_name.contains_key(name) {
            continue;
        }
        let Some((flags, kind, alignment)) = policy::description(arch, name, shared, headerless, magic) else {
            continue;
        };
        // ADDR/LOADADDR instantiate the description before expression evaluation,
        // including addresses in an untaken conditional arm.
        let alignment = if addressed.contains(name) {
            alignment.max(policy::addressed_alignment(arch, name, headerless))
        } else {
            alignment
        };
        let id = outputs.get_sec(name, flags, kind);
        outputs.secs[id].align = alignment.max(1);
        outputs.secs[id].backend_metadata = BackendMetadata::default_description(alignment);
    }
}

#[expect(clippy::wildcard_enum_match_arm)]
fn collect<'a>(expr: &'a Expr, names: &mut Vec<&'a [u8]>, addressed: &mut FxHashSet<&'a [u8]>) {
    match expr {
        Expr::Addr(name) | Expr::LoadAddr(name) => {
            addressed.insert(name.as_bytes());
            names.push(name);
        }
        Expr::SizeOf(name) | Expr::AlignOf(name) => names.push(name),
        _ => {
            for child in expr.children() {
                collect(child, names, addressed);
            }
        }
    }
}

/// The GNU build-attributes description follows the final location counter,
/// unlike debug descriptions explicitly placed at address zero.
pub fn finish_empty(
    outputs: &mut [bald_layout_merge_types::OutputSection],
    order: &[bald_layout_merge_types::OutputSectionId],
    (arch, page, separate): (Arch, u64, bool),
    magic: bald_args_elf::Magic,
) {
    let Some(index) = outputs.iter().position(|output| {
        output.name.as_ref() == b".gnu.build.attributes" && output.backend_metadata.description_alignment().is_some()
    }) else {
        return;
    };
    let address = if magic == bald_args_elf::Magic::Normal {
        bald_layout_script_defaults::cursor(outputs, order, (arch, page, separate)).tail.value
    } else {
        let end = outputs
            .iter()
            .filter(|output| output.flags & SHF_ALLOC != 0)
            .map(|output| output.addr + output.size)
            .max()
            .unwrap_or(0);
        end.next_multiple_of(arch.word_size())
    };
    outputs[index].addr = address;
    outputs[index].lma = bald_address_domains::Lma::at_vma(address);
}

/// Where the default script puts `_edata` and, before its alignment, `_end`
/// in the finished image `script` only assigns after. Without writable file
/// contents outside `relro` the data segment still starts at `cursor`.
/// Also `__bss_start` where it is not simply the address of the zeros: GNU ld's
/// `starts` (`-Tbss`) move `.bss` alone, and the aligned place of an empty
/// `.bss` counts too. GNU ld's `_edata` lies before a `.bss` with file contents.
#[cold]
pub fn data_ends(
    script: &Sections,
    outputs: &[bald_layout_merge_types::OutputSection],
    order: &[bald_layout_merge_types::OutputSectionId],
    mut cursor: Cursor,
    relro: std::ops::Range<u64>,
    starts: &[(String, u64)],
) -> Option<(u64, u64, Option<u64>)> {
    const LARGE: u64 = 1 << 28;
    if !script.only_assigns_after_default() {
        return None;
    }
    cursor.drops_skew = !script.lld && !script.z.norelro && bald_layout_symbol_range::drops_data_skew(outputs, starts);
    let image = || {
        order.iter().map(|id| &outputs[*id]).filter(|s| {
            s.flags & SHF_ALLOC != 0 && s.size != 0 && !(s.flags & SHF_TLS != 0 && s.is_nobits()) && s.rank != 99
        })
    };
    let is_bss = |s: &bald_layout_merge_types::OutputSection| !script.lld && s.name.as_ref() == b".bss";
    let mut initialized = image().filter(|s| {
        !s.is_nobits()
            && !is_bss(s)
            && !relro.contains(&s.addr)
            && (cursor.arch != Arch::X86_64 || s.flags & LARGE == 0)
    });
    let last = initialized.next_back()?;
    let end = last.addr + last.size;
    let placed =
        !script.lld && starts.iter().any(|(name, _)| name == ".bss" || name == ".sbss" && cursor.arch.is_riscv());
    let zeros = image().filter(|s| (s.is_nobits() || is_bss(s)) && s.flags & SHF_WRITE != 0).map(|s| s.addr).min();
    let small = bald_layout_symbol_range::small_zeros_end(cursor.arch, image());
    let stocked = last.flags & SHF_WRITE != 0;
    let edata = match zeros {
        _ if let Some(end) = small => end,
        _ if stocked => end,
        // RELRO sections already begin the data segment.
        None if relro.end > end && !placed => relro.end,
        None if !placed => cursor.empty(end.max(relro.end), last.perm_for(false)),
        Some(zeros) if !placed => cursor.bounds(end.max(relro.end), last.perm_for(false), 1).0.min(zeros),
        _ => cursor.bounds(end.max(relro.end), last.perm_for(false), 1).0,
    };
    let bss = outputs.iter().find(|s| is_bss(s));
    let empty = bss.is_none_or(|s| s.size == 0);
    let start = if small.is_some() && empty {
        None
    } else if placed || empty && stocked && zeros.is_none() {
        Some(edata.next_multiple_of(bss.map_or(1, |s| s.align.max(1))))
    } else {
        None
    };
    let image_end = image().next_back().filter(|s| !std::ptr::eq(*s, last) && !relro.contains(&s.addr));
    Some((edata, image_end.map_or(start.unwrap_or(edata), |s| s.addr + s.size), start))
}

/// GNU omits empty explicitly placed outputs from LOADs, but their input
/// symbols and relocations still use the requested section address.
#[cold]
pub fn place_empty_starts(outputs: &mut [bald_layout_merge_types::OutputSection], starts: &[(String, u64)]) {
    let starts: rustc_hash::FxHashMap<&[u8], u64> =
        starts.iter().map(|(name, address)| (name.as_bytes(), *address)).collect();
    for output in outputs.iter_mut().filter(|output| output.size == 0 && !output.inputs.unique()) {
        if let Some(address) = starts.get(output.name.as_ref()) {
            output.addr = *address;
            output.lma = bald_address_domains::Lma::at_vma(*address);
        }
    }
}

#[cfg(test)]
mod tests;
