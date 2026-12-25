//! A re-placing patch's debug sections: each changed object's contributions
//! appended to the debug sections it adds to, relocated, and its old compile
//! units and address ranges emptied, so a debugger sees one description of
//! each function.

pub mod folded;
mod jumps;
pub mod rewrite;
mod types;

use bald_elf_replace_object::Object;
use bald_elf_replace_reloc::{Context, Paired, Target};
use bald_elf_types::{
    EM_AARCH64, EM_RISCV, R_AARCH64_ABS32, R_AARCH64_ABS64, R_AARCH64_NONE, R_AARCH64_TLS_DTPREL64, R_RISCV_32,
    R_RISCV_64, R_RISCV_NONE, R_RISCV_SET_ULEB128, R_RISCV_SUB_ULEB128, R_RISCV_TLS_DTPREL32, R_RISCV_TLS_DTPREL64,
    R_X86_64_32, R_X86_64_64, R_X86_64_DTPOFF32, R_X86_64_DTPOFF64, R_X86_64_NONE,
};

/// A thread-local variable's offset in a RISC-V debug location is
/// measured from this far into its block.
const RISCV_DTP_BIAS: u64 = 0x800;

/// The x86-64 relocation type that fills a debug field as `kind` does in
/// an object of `machine`: an address or an offset in a section, of four
/// bytes or eight, or an offset in the thread-local block.
fn field_kind(machine: u16, kind: u32) -> Result<u32, String> {
    let known = match (machine, kind) {
        (EM_AARCH64, R_AARCH64_NONE) | (EM_RISCV, R_RISCV_NONE) => R_X86_64_NONE,
        (EM_AARCH64, R_AARCH64_ABS32) | (EM_RISCV, R_RISCV_32) => R_X86_64_32,
        (EM_AARCH64, R_AARCH64_ABS64) | (EM_RISCV, R_RISCV_64) => R_X86_64_64,
        (EM_AARCH64, R_AARCH64_TLS_DTPREL64) | (EM_RISCV, R_RISCV_TLS_DTPREL64) => R_X86_64_DTPOFF64,
        (EM_RISCV, R_RISCV_TLS_DTPREL32) => R_X86_64_DTPOFF32,
        (EM_AARCH64 | EM_RISCV, other) => return Err(format!("debug relocation type {other} is not re-placed")),
        (_, kind) => kind,
    };
    Ok(known)
}

/// One object's bytes in a debug section: where they start, how many.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Contribution {
    section: Vec<u8>,
    offset: u64,
    size: u64,
}

/// The value a full link writes for a reference to a discarded section, as
/// `bald-output-apply-routing` chooses it.
fn tombstone(section: &[u8], lld: bool) -> u64 {
    u64::from(section == b".debug_ranges" || lld && section == b".debug_loc")
}

/// What a debug relocation's symbol is.
pub(crate) enum Resolved {
    /// An address in the patched image.
    Address(u64),
    /// An offset in an output debug section, where its object's
    /// contribution to it starts, plus the symbol's value.
    Offset(u64),
    /// A section the patch dropped.
    Discarded,
}

/// Relocate an object's debug section `index` copied to `bytes`, its symbols
/// resolved by `resolve`. `tls` is the image's thread-local block, which a
/// thread-local variable's location is an offset in.
#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
pub(crate) fn relocate(
    par: &bald_par::Par,
    object: &Object<'_>,
    index: usize,
    bytes: &mut [u8],
    resolve: &dyn Fn(usize) -> Result<Resolved, String>,
    tls: Option<u64>,
    lld: bool,
    dead_reloc: &[(String, u64)],
) -> Result<(), String> {
    let name = object.section_name(index);
    let relocations = object.relocations_of(par, index);
    let mut discarded = false;
    let riscv = object.elf.header.machine == EM_RISCV;
    // RISC-V leaves the distance between two labels to the link, as one
    // label set or added and the other subtracted in the same field.
    let context = Context { pie: false, shared: false, relax: false, lld, thread_pointer: None };
    let (mut paired, mut dead_set) = (Paired::default(), None);
    for rela in &relocations {
        let at = usize::try_from(rela.offset).map_err(|_| "bad debug relocation")?;
        let resolved = resolve(rela.sym as usize)?;
        let mut value = match resolved {
            Resolved::Address(address) | Resolved::Offset(address) => address.wrapping_add(rela.addend as u64),
            Resolved::Discarded => {
                discarded = true;
                dead_reloc
                    .iter()
                    .rev()
                    .find(|(pattern, _)| bald_symbol_pattern::matches_glob(pattern, name))
                    .map_or_else(|| tombstone(name, lld), |(_, value)| *value)
            }
        };
        if riscv && bald_elf_replace_reloc_riscv64::is_difference(rela.kind) {
            let dead = matches!(resolved, Resolved::Discarded);
            // A length set from a dropped section is the value that marks
            // it, whatever would be subtracted.
            if rela.kind == R_RISCV_SUB_ULEB128 && dead_set.take() == Some(rela.offset) {
                continue;
            }
            if rela.kind == R_RISCV_SET_ULEB128 {
                if dead && value > 0x7f {
                    return Err("a dropped section's mark may not fit a debug length".into());
                }
                dead_set = dead.then_some(rela.offset);
                paired.sets.insert(rela.offset, value);
            }
            let target = Target { address: value, ..Target::default() };
            bald_elf_replace_reloc_riscv64::apply(bytes, 0, (rela.kind, rela.offset, 0), &target, &context, &paired)?;
            continue;
        }
        let kind = field_kind(object.elf.header.machine, rela.kind)?;
        let thread_local = matches!(kind, R_X86_64_DTPOFF64 | R_X86_64_DTPOFF32);
        if thread_local && let Resolved::Address(_) = resolved {
            let block = tls.ok_or("a thread-local location without a thread-local block")?;
            value = value.wrapping_sub(block).wrapping_sub(if riscv { RISCV_DTP_BIAS } else { 0 });
        }
        match kind {
            R_X86_64_NONE => {}
            R_X86_64_DTPOFF32 | R_X86_64_32 => {
                let field = if thread_local {
                    i32::try_from(value as i64).map_err(|_| "a TLS offset is out of range")?.to_le_bytes()
                } else {
                    u32::try_from(value).map_err(|_| "a debug offset is out of range")?.to_le_bytes()
                };
                bytes.get_mut(at..at + 4).ok_or("a debug relocation is outside its section")?.copy_from_slice(&field);
            }
            R_X86_64_DTPOFF64 | R_X86_64_64 => bytes
                .get_mut(at..at + 8)
                .ok_or("a debug relocation is outside its section")?
                .copy_from_slice(&value.to_le_bytes()),
            other => return Err(format!("debug relocation type {other} is not re-placed")),
        }
    }
    if discarded
        && !lld
        && name == b".debug_loc"
        && !dead_reloc.iter().any(|(pattern, _)| bald_symbol_pattern::matches_glob(pattern, name))
        && let Some(source) = object.elf.bytes(index)
    {
        let _ = bald_dwarf_read::locations::preserve_live_rows(
            source,
            bytes,
            bald_dwarf_read::locations::AddressWidth::Bits64,
            false,
            relocations.iter().filter(|r| r.kind != R_X86_64_NONE).map(|r| r.offset),
        );
    }
    Ok(())
}
