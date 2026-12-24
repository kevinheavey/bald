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
#[cold]
pub fn data_ends(
    script: &Sections,
    outputs: &[bald_layout_merge_types::OutputSection],
    order: &[bald_layout_merge_types::OutputSectionId],
    cursor: Cursor,
    relro: std::ops::Range<u64>,
) -> Option<(u64, u64)> {
    const LARGE: u64 = 1 << 28;
    if !script.only_assigns_after_default() {
        return None;
    }
    let image = || {
        order.iter().map(|id| &outputs[*id]).filter(|s| {
            s.flags & SHF_ALLOC != 0 && s.size != 0 && !(s.flags & SHF_TLS != 0 && s.is_nobits()) && s.rank != 99
        })
    };
    let mut initialized = image().filter(|s| {
        !s.is_nobits() && !relro.contains(&s.addr) && (cursor.arch != Arch::X86_64 || s.flags & LARGE == 0)
    });
    let last = initialized.next_back()?;
    let end = last.addr + last.size;
    let bss = image().filter(|s| s.is_nobits() && s.flags & SHF_WRITE != 0).map(|s| s.addr).min();
    let edata = match bss {
        _ if last.flags & SHF_WRITE != 0 => end,
        // RELRO sections already begin the data segment.
        None if relro.end > end => relro.end,
        None => cursor.empty(end.max(relro.end), last.perm_for(false)),
        Some(bss) => cursor.bounds(end.max(relro.end), last.perm_for(false), 1).0.min(bss),
    };
    let image_end = image().next_back().filter(|s| !std::ptr::eq(*s, last) && !relro.contains(&s.addr));
    Some((edata, image_end.map_or(edata, |s| s.addr + s.size)))
}

/// Where the byte at `address` lies in the file, if a section has one there.
pub fn file_offset(
    outputs: &[bald_layout_merge_types::OutputSection],
    address: u64,
) -> Option<bald_address_domains::FileOffset> {
    outputs
        .iter()
        .find(|s| s.flags & SHF_ALLOC != 0 && !s.is_nobits() && s.addr <= address && address < s.addr + s.size)
        .map(|s| s.offset + (address - s.addr))
}

/// GNU omits empty explicitly placed outputs from LOADs, but their input
/// symbols and relocations still use the requested section address.
#[cold]
pub fn place_empty_starts(outputs: &mut [bald_layout_merge_types::OutputSection], starts: &[(String, u64)]) {
    for (name, address) in starts {
        for output in outputs
            .iter_mut()
            .filter(|output| output.size == 0 && !output.inputs.unique() && output.name.as_ref() == name.as_bytes())
        {
            output.addr = *address;
            output.lma = bald_address_domains::Lma::at_vma(*address);
        }
    }
}

#[cfg(test)]
mod tests;
