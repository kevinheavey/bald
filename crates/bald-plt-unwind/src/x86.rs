//! The bytes of the records for an x86 PLT, apart from where the inputs' records are.

use anyhow::Result;
use bald_error::implementation::{integer_context as integer, missing};
use bald_plt_unwind_types::{Bias, Plan};

pub const CIE_SIZE: usize = 24;

/// What the record says about the code.
#[derive(Clone, Copy)]
pub struct Entries {
    /// `.plt.sec` has the entries that are called, and `.plt` those that wait for the loader.
    pub split: bool,
    /// The section starts with the code that calls the loader.
    pub header: bool,
    pub ibt: bool,
    /// The section is not aligned like its entries.
    pub bias: bool,
}

/// The CIE, as GNU as writes it for `zR`.
pub fn standard(x64: bool, wide: bool) -> [u8; CIE_SIZE] {
    let word = if x64 { 8 } else { 4 };
    let (sp, ip) = if x64 { (7, 16) } else { (4, 8) };
    [
        20,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        1,
        b'z',
        b'R',
        0,
        1,
        0x80 - word,
        ip,
        1,
        if wide { 0x1c } else { 0x1b },
        0x0c,
        sp,
        word,
        0x80 + ip,
        1,
        0,
        0,
    ]
}

/// Append `bytes` at `at`, and return where they end.
fn emit(plan: &mut Plan, at: usize, bytes: &[u8]) -> usize {
    let end = at + bytes.len();
    plan.bytes[at..end].copy_from_slice(bytes);
    end
}

fn word(plan: &mut Plan, at: usize, value: u32) {
    plan.bytes[at..at + 4].copy_from_slice(&value.to_le_bytes());
}

/// Fill in the record. It uses the CIE at `reusable`, or has one of its own in front.
pub fn describe(plan: &mut Plan, reusable: Option<u64>, entries: Entries) -> Result<()> {
    if let Some(cie) = reusable {
        plan.cie = cie;
        plan.fde = 0;
    } else {
        plan.cie = plan.offset;
        plan.fde = CIE_SIZE as u8;
        let cie = standard(plan.x64, plan.wide);
        emit(plan, 0, &cie);
    }
    let fde = usize::from(plan.fde);
    let Some(distance) = distance(plan.offset, fde, plan.cie) else {
        return Err(missing("generated PLT unwind size overflows"));
    };
    word(plan, fde + 4, distance as u32);
    let width = if plan.wide { 8 } else { 4 };
    let at = fde + 8 + 2 * width + 1; // zero-length augmentation
    let end = rules(plan, at, entries);
    let len = end.next_multiple_of(if plan.x64 && plan.wide { 8 } else { 4 });
    word(plan, fde, (len - fde - 4) as u32);
    plan.len = len as u8;
    Ok(())
}

/// From the second word of the FDE back to its CIE.
fn distance(offset: u64, fde: usize, cie: u64) -> Option<u64> {
    offset.checked_add(fde as u64 + 4)?.checked_sub(cie)
}

/// How the entries move the stack. Returns where the instructions end.
fn rules(plan: &mut Plan, at: usize, entries: Entries) -> usize {
    let x64 = plan.x64;
    let word = if x64 { 8 } else { 4 };
    let (sp, ip) = if x64 { (7, 16) } else { (4, 8) };
    if entries.split && !entries.header {
        // Bound .plt.sec stubs never change the stack: the CIE is sufficient.
        return at;
    }
    if x64 && entries.ibt && !entries.split {
        // ENDBR; push r11; push link-map; jmp resolver. Bound entries push nothing.
        return emit(plan, at, &[0x46, 0x0e, 16, 0x46, 0x0e, 24, 0x54, 0x0e, 8]);
    }
    // PLT0 receives the lazy index; its push adds one further machine word.
    let at = emit(plan, at, &[0x0e, 2 * word, 0x46, 0x0e, 3 * word, 0x4a]);
    let mask = if entries.ibt && !entries.split { 31 } else { 15 };
    let pushed = if entries.split {
        9
    } else if entries.ibt {
        19
    } else {
        11
    };
    let shift = if x64 { 0x33 } else { 0x32 };
    plan.mask = mask;
    let size = if entries.bias { 13 } else { 11 };
    let mut at = emit(plan, at, &[0x0f, size, 0x70 + sp, word, 0x70 + ip, 0]);
    if entries.bias {
        plan.bias = Some(Bias { index: at as u8 });
        at = emit(plan, at, &[0x30, 0x22]);
    }
    emit(plan, at, &[0x30 + mask, 0x1a, 0x30 + pushed, 0x2a, shift, 0x24, 0x22])
}

/// The records of a plan with their final addresses.
pub struct Placed {
    /// Where they start in the file.
    pub at: usize,
    /// The first `len` bytes of the plan count.
    pub bytes: [u8; 128],
    /// For the search table: the code, and the FDE.
    pub row: (u64, u64),
}

/// Place the records in a stream at `address`, which starts `base` bytes into its section at `file`. `code` is the section
/// that the plan describes.
pub fn place(plan: &Plan, base: u64, file: u64, address: u64, code: u64) -> Result<Placed> {
    let Some(offset) = base.checked_add(plan.offset) else {
        return Err(missing("PLT unwind offset overflows"));
    };
    let Some(file) = file.checked_add(offset) else {
        return Err(missing("PLT unwind file offset overflows"));
    };
    let at = usize::try_from(file).map_err(|error| integer(error, "PLT unwind file offset exceeds usize"))?;
    let Some(record) = address.checked_add(offset) else {
        return Err(missing("PLT unwind address overflows"));
    };
    let pc = code.wrapping_add(plan.code_offset);
    let mut bytes = plan.bytes;
    relocate(&mut bytes[..usize::from(plan.len)], plan, record, pc)?;
    Ok(Placed { at, bytes, row: (pc, record + u64::from(plan.fde)) })
}

/// Relocate the copy of a plan's records in the output, where they start at address `record`. `pc` is the described code.
pub fn relocate(bytes: &mut [u8], plan: &Plan, record: u64, pc: u64) -> Result<()> {
    let at = plan.pc_offset();
    let delta = pc.wrapping_sub(record.wrapping_add(at as u64));
    if plan.wide {
        let pointer = if plan.big { delta.to_be_bytes() } else { delta.to_le_bytes() };
        let span = if plan.big { plan.span.to_be_bytes() } else { plan.span.to_le_bytes() };
        bytes[at..at + 8].copy_from_slice(&pointer);
        bytes[at + 8..at + 16].copy_from_slice(&span);
    } else {
        if plan.x64 {
            i32::try_from(delta as i64).map_err(|error| integer(error, "PLT unwind pointer exceeds sdata4"))?;
            i32::try_from(plan.span).map_err(|error| integer(error, "PLT unwind span exceeds sdata4"))?;
        }
        let span = u32::try_from(plan.span).map_err(|error| integer(error, "PLT span exceeds u32"))?;
        let pointer = if plan.big { (delta as u32).to_be_bytes() } else { (delta as u32).to_le_bytes() };
        let span = if plan.big { span.to_be_bytes() } else { span.to_le_bytes() };
        bytes[at..at + 4].copy_from_slice(&pointer);
        bytes[at + 4..at + 8].copy_from_slice(&span);
    }
    if let Some(bias) = plan.bias {
        bytes[usize::from(bias.index)] =
            0x30 + (pc.wrapping_add(u64::from(plan.phase)).wrapping_neg() as u8 & plan.mask);
    }
    Ok(())
}
