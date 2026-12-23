use bald_elf_abi::layout::Layout;
use bald_fast_relink_plan::{CacheUpdatePlan, FastPatchPlan, FastRelinkMiss, FastVerdict, NullUpdatePlan};
use bald_file_ranges::{FileRanges, Ranges as _};
use bald_input_cache_patch::{BuildIdDescriptor, FieldWrite, PatchPlan};
use bald_input_cache_state::CacheRead;
use bald_input_types::SymbolId;

/// Only a null proof needs promotion. An existing output plan owns all
/// earlier repairs, including entries that precede any renames.
#[inline]
pub fn prepare(cache: CacheRead<'_>, verdict: FastVerdict) -> FastVerdict {
    let collect = |plan: &CacheUpdatePlan| match &plan.rename {
        None => Some(Vec::new()),
        Some(rename) => repairs(cache, &rename.renamed),
    };
    match verdict {
        FastVerdict::Full(_) => verdict,
        FastVerdict::Patch(mut plan) => {
            let Some(repairs) = collect(&plan.cache) else {
                return FastVerdict::Full(FastRelinkMiss::InputProofFailed);
            };
            if !repairs.is_empty() {
                plan.output.repairs.extend(repairs);
            }
            FastVerdict::Patch(plan)
        }
        FastVerdict::Null(plan) => {
            let Some(repairs) = collect(&plan) else { return FastVerdict::Full(FastRelinkMiss::InputProofFailed) };
            if repairs.is_empty() { FastVerdict::Null(plan) } else { promote(cache, plan, repairs) }
        }
    }
}

#[inline(never)]
fn promote(cache: CacheRead<'_>, plan: NullUpdatePlan, repairs: Vec<FieldWrite>) -> FastVerdict {
    let Some(loaded) = cache.loaded() else { return FastVerdict::Full(FastRelinkMiss::CacheUnavailable) };
    let output = PatchPlan {
        lld: false,
        repairs,
        originals: Vec::new(),
        code_rewrites: Vec::new(),
        metadata: None,
        files: Vec::new(),
        build_id: (loaded.bid_kind == 1)
            .then_some(BuildIdDescriptor { output_offset: loaded.bid_off, len: loaded.bid_len }),
    };
    FastVerdict::Patch(FastPatchPlan { cache: plan.into_update(), output })
}

fn basename(path: &str) -> &[u8] {
    path.rsplit(['/', '\\']).next().unwrap_or(path).as_bytes()
}
#[inline(never)]
fn repairs(cache: CacheRead<'_>, renamed: &[(String, String)]) -> Option<Vec<FieldWrite>> {
    use std::io::Read as _;
    let loaded = cache.loaded()?;
    let mut image = None;
    let mut repairs = Vec::new();
    for (old, new) in renamed {
        let (before, after) = (basename(old), basename(new));
        if before == after {
            continue;
        }
        let mut magic = [0; 8];
        let path = bald_chroot::resolve(cache.chroot(), std::path::Path::new(new));
        std::fs::File::open(&path).ok()?.read_exact(&mut magic).ok()?;
        // A regular archive's FILE names come from its members, not its path.
        if &magic == b"!<arch>\n" {
            continue;
        }
        let blob = bald_input_cache_fingerprint::decode_patch_blob(loaded.index.get(old.as_bytes())?.patch())?;
        let Some(slot) = blob.sym_slots.get(&SymbolId::from_u32(0)) else {
            // An object naming its own FILE (rustc's codegen units do) keeps
            // that name. Without --incremental, a cache from before every
            // link recorded the synthesized FILE's slot cannot place it.
            if blob.incremental || names_own_file(&path)? {
                continue;
            }
            return None;
        };
        if image.is_none() {
            let output = FileRanges::open(cache.output_path()?).ok()?;
            let table = bald_elf_image_headers::section_table_in(&output).ok()?;
            image = Some((output, table));
        }
        let (image, (header, sections)) = image.as_ref()?;
        let wide = header.ident[4] == bald_elf_types::ELFCLASS64;
        let little = header.ident[5] == bald_elf_types::ELFDATA2LSB;
        let symtab = sections.iter().find(|s| s.sh_type == bald_elf_types::SHT_SYMTAB)?;
        if symtab.sh_offset != blob.out_symtab_off {
            return None;
        }
        let layout = Layout::of(wide);
        let width = layout.sym_size;
        let start = usize::try_from(symtab.sh_offset).ok()?.checked_add(slot.index().checked_mul(width)?)?;
        let row = image.range(start, width)?;
        if row[layout.st_info] != bald_elf_types::STT_FILE {
            return None;
        }
        let bytes: [u8; 4] = row[..4].try_into().ok()?;
        let name = if little { u32::from_le_bytes(bytes) } else { u32::from_be_bytes(bytes) };
        let strings = sections.get(symtab.sh_link as usize)?;
        if strings.sh_type != bald_elf_types::SHT_STRTAB {
            return None;
        }
        let relative = usize::try_from(name).ok()?;
        // Full emission appends strings in symbol order. The next nonzero
        // name offset seals this FILE entry's allocation, including unused
        // suffix bytes after a previous shortening. Only the adjacent string
        // boundary is read; no input provider is scanned.
        let table_at = usize::try_from(symtab.sh_offset).ok()?;
        let table_len = usize::try_from(symtab.sh_size).ok()?;
        let table_end = table_at.checked_add(table_len)?;
        if table_end > image.size() || !table_len.is_multiple_of(width) || slot.index() >= table_len / width {
            return None;
        }
        let strings_len = usize::try_from(strings.sh_size).ok()?;
        let mut limit = strings_len;
        for at in (start + width..table_end).step_by(64 * width) {
            let rows = image.range(at, (table_end - at).min(64 * width))?;
            let next = rows
                .chunks_exact(width)
                .map(|row| {
                    let word: [u8; 4] = row[..4].try_into().expect("symbol width is at least 16");
                    if little { u32::from_le_bytes(word) } else { u32::from_be_bytes(word) }
                })
                .find(|offset| *offset != 0);
            if let Some(offset) = next {
                limit = usize::try_from(offset).ok()?;
                break;
            }
        }
        if limit > strings_len
            || limit <= relative
            || before.len().checked_add(1)? > limit - relative
            || after.len().checked_add(1)? > limit - relative
        {
            return None;
        }
        let end = relative.checked_add(before.len())?;
        if end.checked_add(1)? > usize::try_from(strings.sh_size).ok()? {
            return None;
        }
        let start = usize::try_from(strings.sh_offset).ok()?.checked_add(relative)?;
        if image.range(start, before.len() + 1)?.split_last() != Some((&0, before)) {
            return None;
        }
        repairs.extend(after.iter().copied().chain(std::iter::once(0)).enumerate().map(|(i, byte)| FieldWrite {
            target: bald_input_cache_patch::FieldTarget::SymbolName,
            output_offset: (start + i) as u64,
            value: u64::from(byte),
            width: 1,
        }));
    }
    Some(repairs)
}

/// Whether an object names its own FILE local, which the output keeps in
/// place of a name synthesized from the object's path.
fn names_own_file(path: &std::path::Path) -> Option<bool> {
    bald_elf_image_headers::names_own_file_in(&FileRanges::open(path).ok()?)
}

#[test]
fn a_failed_rename_proof_is_distinct_from_an_earlier_miss() {
    let cache = bald_input_cache_state::CacheRecorder::disabled().read();
    assert!(matches!(
        prepare(cache, FastVerdict::Full(FastRelinkMiss::CommandChanged)),
        FastVerdict::Full(FastRelinkMiss::CommandChanged)
    ));
    let unchanged = bald_fast_relink_plan::NullUpdatePlan::default();
    assert!(matches!(prepare(cache, FastVerdict::Null(unchanged)), FastVerdict::Null(_)));
    let rename = bald_fast_relink_plan::CacheRenamePlan {
        key_checks: vec![],
        writes: vec![],
        renamed: vec![("a".into(), "b".into())],
        args_hash: 0,
        rename_args_hash: 0,
    };
    let changed = bald_fast_relink_plan::NullUpdatePlan::new(Vec::new(), Some(rename), false, Vec::new());
    assert!(matches!(prepare(cache, FastVerdict::Null(changed)), FastVerdict::Full(FastRelinkMiss::InputProofFailed)));
}
