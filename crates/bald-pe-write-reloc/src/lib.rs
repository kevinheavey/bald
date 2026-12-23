//! Apply PE relocations, and explain the ones that are refused.
//! `bald-pe-reloc-field` computes and writes the fields.
use bald_error::implementation::{integer_context as int_context, integer_context_message as int_context_message};
pub mod gnu_extensions;
use anyhow::{Result, anyhow};
use bald_coff_types::{
    IMAGE_FILE_MACHINE_ARM64, IMAGE_FILE_MACHINE_I386, IMAGE_REL_AMD64_ADDR32, IMAGE_REL_AMD64_ADDR32NB,
    IMAGE_REL_AMD64_SECREL, IMAGE_REL_AMD64_SECTION, IMAGE_REL_ARM64_ADDR32, IMAGE_REL_ARM64_ADDR32NB,
    IMAGE_REL_ARM64_BRANCH14, IMAGE_REL_ARM64_BRANCH19, IMAGE_REL_ARM64_BRANCH26, IMAGE_REL_ARM64_PAGEBASE_REL21,
    IMAGE_REL_ARM64_PAGEOFFSET_12L, IMAGE_REL_ARM64_REL21, IMAGE_REL_ARM64_SECREL, IMAGE_REL_ARM64_SECREL_HIGH12A,
    IMAGE_REL_ARM64_SECREL_LOW12A, IMAGE_REL_ARM64_SECREL_LOW12L, IMAGE_REL_ARM64_SECTION,
};
use bald_pe_output_field::{Failure, thunk};
use bald_pe_reloc_field::{RelocInput, forced};
use bald_pe_write_plan::IMAGE_REL_BASED_ABSOLUTE;

/// Relocations whose value depends on an output section's coordinates.
pub fn section_relative(machine: u16, kind: u16) -> bool {
    if machine == IMAGE_FILE_MACHINE_ARM64 {
        matches!(kind, 8..=11 | 13)
    } else {
        matches!(kind, IMAGE_REL_AMD64_SECTION | IMAGE_REL_AMD64_SECREL)
    }
}

pub fn outside(offset: usize, width: usize, len: usize) -> anyhow::Error {
    bald_error::implementation::missing_message(format!(
        "relocation field at {offset:#x} (+{width} bytes) is outside the {len:#x}-byte image"
    ))
}

/// Say why `failure` refused a relocation in a `len`-byte output.
#[cold]
fn explain(failure: Failure, input: &RelocInput, len: usize) -> anyhow::Error {
    let RelocInput { rtype, target_absolute: absolute, .. } = *input;
    let arm64 = input.machine == IMAGE_FILE_MACHINE_ARM64;
    let machine = if arm64 { "ARM64" } else { "AMD64" };
    let name = match (arm64, rtype) {
        (false, IMAGE_REL_AMD64_ADDR32NB) | (true, IMAGE_REL_ARM64_ADDR32NB) => "ADDR32NB",
        (false, IMAGE_REL_AMD64_ADDR32) | (true, IMAGE_REL_ARM64_ADDR32) => "ADDR32",
        (false, IMAGE_REL_AMD64_SECREL) | (true, IMAGE_REL_ARM64_SECREL) => "SECREL",
        (false, IMAGE_REL_AMD64_SECTION) | (true, IMAGE_REL_ARM64_SECTION) => "SECTION",
        (true, IMAGE_REL_ARM64_PAGEBASE_REL21) => "PAGEBASE_REL21",
        (true, IMAGE_REL_ARM64_REL21) => "REL21",
        (true, IMAGE_REL_ARM64_BRANCH26) => "BRANCH26",
        (true, IMAGE_REL_ARM64_BRANCH19) => "BRANCH19",
        (true, IMAGE_REL_ARM64_BRANCH14) => "BRANCH14",
        _ => "REL32",
    };
    match failure {
        Failure::Outside(width) => outside(input.field, width, len),
        Failure::Overflow(value) => match name {
            "BRANCH26" | "BRANCH19" | "BRANCH14" => {
                anyhow!("ARM64 {name} relocation offset {value:#x} is out of range")
            }
            "PAGEBASE_REL21" | "REL21" if absolute => {
                anyhow!("ARM64 address of absolute symbol {:#x} is out of range", input.target_rva)
            }
            "PAGEBASE_REL21" | "REL21" => anyhow!("ARM64 {name} relocation offset {value:#x} is out of range"),
            _ if arm64 && rtype == IMAGE_REL_ARM64_SECREL_HIGH12A => {
                anyhow!("ARM64 SECREL_HIGH12A target exceeds 24-bit section offset")
            }
            "ADDR32NB" if absolute => out_of_range(
                value,
                format!("absolute ADDR32NB relocation value {value:#x} is outside unsigned 32-bit RVA range"),
            ),
            "ADDR32" if absolute => {
                out_of_range(value, format!("absolute ADDR32 relocation value {value:#x} exceeds 32 bits"))
            }
            "REL32" => {
                let absolute = if absolute { "absolute " } else { "" };
                out_of_range(
                    value,
                    format!("{absolute}{machine} REL32 relocation value {value:#x} exceeds signed 32 bits"),
                )
            }
            _ => out_of_range(value, format!("{machine} {name} relocation value {value:#x} exceeds 32 bits")),
        },
        Failure::Misaligned(offset)
            if arm64 && matches!(rtype, IMAGE_REL_ARM64_PAGEOFFSET_12L | IMAGE_REL_ARM64_SECREL_LOW12L) =>
        {
            anyhow!("misaligned ARM64 load/store relocation offset {offset:#x}")
        }
        Failure::Misaligned(offset) => anyhow!("ARM64 {name} relocation has misaligned offset {offset:#x}"),
        Failure::NoSection
            if arm64
                && matches!(
                    rtype,
                    IMAGE_REL_ARM64_SECREL_LOW12A | IMAGE_REL_ARM64_SECREL_HIGH12A | IMAGE_REL_ARM64_SECREL_LOW12L
                ) =>
        {
            bald_error::implementation::missing("ARM64 split SECREL relocation targets a non-section symbol")
        }
        Failure::NoSection => bald_error::implementation::missing_message(format!(
            "{machine} {name} relocation targets a non-section symbol"
        )),
        Failure::SectionOffset(offset) => out_of_range(offset.into(), "SECREL target offset exceeds 32 bits".into()),
        Failure::NotMovable => anyhow!("8-bit reloc in relocatable PE image"),
        Failure::Unsupported if absolute => {
            anyhow!("unsupported relocation {rtype:#x} against an absolute PE symbol")
        }
        Failure::Unsupported => {
            let machine = if input.machine == IMAGE_FILE_MACHINE_I386 { "i386" } else { machine };
            bald_error::unsupported(format!("unsupported {machine} relocation type {rtype:#x}"))
        }
    }
}

/// `message`, caused by the conversion of `value` to 32 bits.
fn out_of_range(value: i128, message: String) -> anyhow::Error {
    match i32::try_from(value) {
        Err(error) => int_context_message(error, message),
        Ok(_) => anyhow::Error::msg(message),
    }
}

/// The input is borrowed: copying it straight after its fields are written
/// stalls the processor on every relocation.
pub fn apply_reloc(file: &mut [u8], input: &RelocInput, base_relocs: &mut Vec<(u64, u16)>) -> Result<()> {
    bald_pe_reloc_field::apply(file, input, base_relocs).map_err(|failure| explain(failure, input, file.len()))
}

/// Preserve GCC/COFF's guarded call to an unresolved weak function at null.
/// The binding proof is consulted only after a failed ordinary relocation;
/// valid fields retain the shared writer's fast path and allocate no state.
#[inline]
pub fn apply_reloc_with_weak(
    file: &mut [u8],
    input: &RelocInput,
    base_relocs: &mut Vec<(u64, u16)>,
    undefined_weak: impl FnOnce() -> bool,
) -> Result<()> {
    let result = apply_reloc(file, input, base_relocs);
    if result.is_err() && forced::null_call(file, input) && undefined_weak() {
        return forced::write_null_call(file, input).map_err(|failure| explain(failure, input, file.len()));
    }
    result
}

/// Retry a failed relocation only for a forced unresolved symbol.
/// An absolute zero with the same numeric address must still fail.
#[cold]
pub fn apply_unresolved(file: &mut [u8], input: RelocInput, target: bald_pe_write_plan::RelocTarget) -> Result<bool> {
    if !target.unresolved() || target.rva != input.target_rva {
        return Ok(false);
    }
    forced::apply_unresolved(file, &input).map_err(|failure| explain(failure, &input, file.len()))
}

/// Write a veneer that reaches +/-4 GiB (see [`thunk::write_arm64_range`]).
pub fn write_arm64_range_thunk(file: &mut [u8], thunk_rva: u64, target_rva: u64) -> Result<()> {
    u32::try_from(target_rva).map_err(|e| int_context(e, "ARM64 thunk target exceeds 32-bit PE RVA"))?;
    thunk::write_arm64_range(file, thunk_rva, target_rva).map_err(|failure| {
        if let Failure::Outside(width) = failure {
            return outside(0, width, file.len());
        }
        anyhow!("ARM64 range-extension thunk target is outside ADRP's +/-4 GiB range")
    })
}

/// Write a veneer to a 32-bit address (see [`thunk::write_arm64_absolute`]).
pub fn write_arm64_absolute_thunk(file: &mut [u8], value: u64) -> Result<()> {
    thunk::write_arm64_absolute(file, value).map_err(|failure| {
        if let Failure::Overflow(value) = failure {
            return out_of_range(value, "ARM64 absolute thunk target exceeds 32 bits".into());
        }
        outside(0, 12, file.len())
    })
}

/// Build the `.reloc` section from collected base-relocation sites, grouped
/// into per-4KB-page blocks (each block 4-byte aligned).
pub fn build_reloc(par: &bald_par::Par, sites: &[(u64, u16)]) -> Result<Vec<u8>> {
    if sites.is_empty() {
        return Ok(Vec::new());
    }
    let mut sorted = sites.to_vec();
    // Stable, like sort_by_key.
    par.sort_by_key(&mut sorted, |&(rva, _)| rva);
    base_blocks(&sorted).map_err(|error| match error {
        BlockError::Kind(kind) => anyhow::anyhow!("PE base relocation kind {kind:#x} exceeds four bits"),
        BlockError::Size => anyhow::anyhow!("PE base-relocation block size exceeds usize"),
        BlockError::Page(e) => int_context(e, "PE base-relocation RVA exceeds u32"),
        BlockError::Length(e) => int_context(e, "PE base-relocation block size exceeds u32"),
    })
}

enum BlockError {
    Kind(u16),
    Size,
    Page(std::num::TryFromIntError),
    Length(std::num::TryFromIntError),
}

/// The blocks of `sorted` sites. Proved in `verification/aeneas/BaseBlocks.lean`.
fn base_blocks(sorted: &[(u64, u16)]) -> Result<Vec<u8>, BlockError> {
    let mut i = 0;
    let mut out = Vec::new();
    let mut entries = Vec::new();
    while i < sorted.len() {
        entries.clear();
        let (page, block_size) = next_block(sorted, &mut i, &mut entries)?;
        out.extend_from_slice(&page.to_le_bytes());
        out.extend_from_slice(&block_size.to_le_bytes());
        for &e in &entries {
            out.extend_from_slice(&e.to_le_bytes());
        }
    }
    Ok(out)
}

/// Append the entries of the block at `cursor` and step past its sites.
#[inline(always)]
fn next_block(sorted: &[(u64, u16)], cursor: &mut usize, entries: &mut Vec<u16>) -> Result<(u32, u32), BlockError> {
    let page = sorted[*cursor].0 & !0xFFF;
    let end = page_entries(sorted, *cursor, page, entries)?;
    let mut count = end - *cursor;
    if count % 2 == 1 {
        count += 1;
        entries.push(IMAGE_REL_BASED_ABSOLUTE << 12); // pad to 4-byte
    }
    let Some(words) = count.checked_mul(2) else { return Err(BlockError::Size) };
    let Some(block_size) = words.checked_add(8) else { return Err(BlockError::Size) };
    let page = match u32::try_from(page) {
        Ok(page) => page,
        Err(e) => return Err(BlockError::Page(e)),
    };
    let block_size = match u32::try_from(block_size) {
        Ok(block_size) => block_size,
        Err(e) => return Err(BlockError::Length(e)),
    };
    *cursor = end;
    Ok((page, block_size))
}

/// Append the entries of the sites from `start` on that are in `page`, and
/// return the index after the last of them.
#[inline(always)]
fn page_entries(sorted: &[(u64, u16)], start: usize, page: u64, entries: &mut Vec<u16>) -> Result<usize, BlockError> {
    let mut i = start;
    while i < sorted.len() {
        let (rva, kind) = sorted[i];
        if rva & !0xFFF != page {
            break;
        }
        if kind > 0xf {
            return Err(BlockError::Kind(kind));
        }
        entries.push((kind << 12) | (rva & 0xFFF) as u16);
        i += 1;
    }
    Ok(i)
}
