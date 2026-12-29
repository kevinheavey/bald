//! The bytes of the tables, slots and code of delay imports, one part of the
//! image at a time.

use crate::{Dll, Machine, arm64, x86};
use bald_pe_write_plan::{IMAGE_REL_BASED_DIR64, IMAGE_REL_BASED_HIGHLOW};
use std::fmt;

/// Why the parts of an image cannot be written.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Fault {
    Room,
    Size,
    Address,
    Width(u64),
    Reach,
    Page,
    Branch,
}
pub(crate) type Checked<T> = Result<T, Fault>;

impl fmt::Display for Fault {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Room => f.write_str("a delay import is outside its planned section"),
            Self::Size => f.write_str("delay import table exceeds PE limits"),
            Self::Address => f.write_str("delay import address overflow"),
            Self::Width(value) => write!(f, "delay import address {value:#x} exceeds 32 bits"),
            Self::Reach => f.write_str("delay import thunk target is outside REL32 range"),
            Self::Page => f.write_str("ARM64 delay import target exceeds ADRP range"),
            Self::Branch => f.write_str("ARM64 delay resolver exceeds branch range"),
        }
    }
}
impl std::error::Error for Fault {}

/// The RVAs of the parts and of the helper, and the image base.
pub(crate) struct Places {
    pub(crate) data: u64,
    pub(crate) writable: u64,
    pub(crate) text: u64,
    pub(crate) xdata: u64,
    pub(crate) base: u64,
    pub(crate) helper: u64,
}

pub(crate) fn sum(a: u64, b: u64) -> Checked<u64> {
    match a.checked_add(b) {
        Some(sum) => Ok(sum),
        None => Err(Fault::Address),
    }
}
pub(crate) fn put(bytes: &mut [u8], at: u64, field: &[u8]) -> Checked<()> {
    let Ok(start) = usize::try_from(at) else { return Err(Fault::Room) };
    match start.checked_add(field.len()) {
        Some(end) if end <= bytes.len() => {
            bytes[start..end].copy_from_slice(field);
            Ok(())
        }
        _ => Err(Fault::Room),
    }
}
fn put32(bytes: &mut [u8], at: u64, value: u64) -> Checked<()> {
    match u32::try_from(value) {
        Ok(value) => put(bytes, at, &value.to_le_bytes()),
        Err(_) => Err(Fault::Width(value)),
    }
}
/// A pointer or a lookup entry.
fn put_word(bytes: &mut [u8], at: u64, value: u64, machine: Machine) -> Checked<()> {
    match machine {
        Machine::I386 => put32(bytes, at, value),
        Machine::Amd64 | Machine::Arm64 => put(bytes, at, &value.to_le_bytes()),
    }
}
/// The distance from the end of the field at `at` to `target`.
fn rel32(bytes: &mut [u8], at: u64, rva: u64, target: u64) -> Checked<()> {
    let end = sum(sum(rva, at)?, 4)?;
    match i32::try_from(target.wrapping_sub(end) as i64) {
        Ok(distance) => put(bytes, at, &distance.to_le_bytes()),
        Err(_) => Err(Fault::Reach),
    }
}
pub(crate) fn width(machine: Machine) -> u64 {
    match machine {
        Machine::I386 => 4,
        Machine::Amd64 | Machine::Arm64 => 8,
    }
}

/// The directory, lookup tables, names and unload tables, in zeros.
pub(crate) fn tables(bytes: &mut [u8], dlls: &[Dll], places: &Places, machine: Machine) -> Checked<()> {
    for dll in dlls {
        row(bytes, dll, places)?;
        put(bytes, dll.name_off, &dll.name)?;
        lookups(bytes, dll, places, machine)?;
        unload(bytes, dll, places, machine)?;
    }
    Ok(())
}
fn row(bytes: &mut [u8], dll: &Dll, places: &Places) -> Checked<()> {
    let at = dll.descriptor;
    put32(bytes, at, 1)?; // The addresses are RVAs.
    put32(bytes, sum(at, 4)?, sum(places.data, dll.name_off)?)?;
    put32(bytes, sum(at, 8)?, sum(places.writable, dll.module)?)?;
    put32(bytes, sum(at, 12)?, sum(places.writable, dll.iat)?)?;
    put32(bytes, sum(at, 16)?, sum(places.data, dll.int)?)?;
    match dll.unload {
        Some(unload) => put32(bytes, sum(at, 24)?, sum(places.data, unload)?),
        None => Ok(()),
    }
}
fn lookups(bytes: &mut [u8], dll: &Dll, places: &Places, machine: Machine) -> Checked<()> {
    let mut at = dll.int;
    for import in &dll.imports {
        let entry = if import.by_ordinal {
            let flag = match machine {
                Machine::I386 => 1 << 31,
                Machine::Amd64 | Machine::Arm64 => 1 << 63,
            };
            flag | u64::from(import.hint)
        } else {
            // As LLD's `HintNameChunk(extName, 0)`: delay-load names carry no hint.
            put(bytes, sum(import.hint_name_off, 2)?, &import.name)?;
            sum(places.data, import.hint_name_off)?
        };
        put_word(bytes, at, entry, machine)?;
        at = sum(at, width(machine))?;
    }
    Ok(())
}
/// The addresses of a DLL's load thunks, which slots hold until the first call.
fn stubs(bytes: &mut [u8], first: u64, dll: &Dll, places: &Places, machine: Machine) -> Checked<()> {
    let mut at = first;
    for import in &dll.imports {
        put_word(bytes, at, sum(places.base, sum(places.text, import.thunk)?)?, machine)?;
        at = sum(at, width(machine))?;
    }
    Ok(())
}
/// `/DELAY:UNLOAD`'s copy of the slots.
fn unload(bytes: &mut [u8], dll: &Dll, places: &Places, machine: Machine) -> Checked<()> {
    match dll.unload {
        Some(unload) => stubs(bytes, unload, dll, places, machine),
        None => Ok(()),
    }
}
/// The initial slots, in zeros.
pub(crate) fn slots(bytes: &mut [u8], dlls: &[Dll], places: &Places, machine: Machine) -> Checked<()> {
    for dll in dlls {
        stubs(bytes, dll.iat, dll, places, machine)?;
    }
    Ok(())
}

/// The resolvers and load thunks, in filler.
pub(crate) fn code(bytes: &mut [u8], dlls: &[Dll], places: &Places, machine: Machine) -> Checked<()> {
    for dll in dlls {
        resolver(bytes, dll, places, machine)?;
        thunks(bytes, dll, places, machine)?;
    }
    Ok(())
}
fn thunks(bytes: &mut [u8], dll: &Dll, places: &Places, machine: Machine) -> Checked<()> {
    let resolver = sum(places.text, dll.resolver)?;
    let mut slot = sum(places.writable, dll.iat)?;
    for import in &dll.imports {
        thunk(bytes, import.thunk, places, slot, resolver, machine)?;
        slot = sum(slot, width(machine))?;
    }
    Ok(())
}
fn resolver(bytes: &mut [u8], dll: &Dll, places: &Places, machine: Machine) -> Checked<()> {
    let at = dll.resolver;
    let descriptor = sum(places.data, dll.descriptor)?;
    match machine {
        Machine::I386 => {
            put(bytes, at, &x86::TAIL_MERGE)?;
            put32(bytes, sum(at, x86::MERGE_DESCRIPTOR)?, sum(places.base, descriptor)?)?;
            rel32(bytes, sum(at, x86::MERGE_HELPER)?, places.text, places.helper)
        }
        Machine::Amd64 => {
            put(bytes, at, &x86::RESOLVER)?;
            rel32(bytes, sum(at, x86::DESCRIPTOR)?, places.text, descriptor)?;
            rel32(bytes, sum(at, x86::HELPER)?, places.text, places.helper)
        }
        Machine::Arm64 => {
            put(bytes, at, &arm64::RESOLVER)?;
            arm64::address(bytes, sum(at, arm64::DESCRIPTOR)?, places.text, descriptor, 0)?;
            arm64::address(bytes, sum(at, arm64::HELPER)?, places.text, places.helper, 2)
        }
    }
}
/// Take the slot's address and jump to the resolver.
fn thunk(bytes: &mut [u8], at: u64, places: &Places, slot: u64, resolver: u64, machine: Machine) -> Checked<()> {
    match machine {
        Machine::I386 => {
            put(bytes, at, &[0xb8, 0, 0, 0, 0, 0xe9, 0, 0, 0, 0])?; // mov eax, offset slot; jmp resolver
            put32(bytes, sum(at, 1)?, sum(places.base, slot)?)?;
            rel32(bytes, sum(at, 6)?, places.text, resolver)
        }
        Machine::Amd64 => {
            put(bytes, at, &[0x48, 0x8d, 0x05, 0, 0, 0, 0, 0xe9, 0, 0, 0, 0])?; // lea rax, slot; jmp resolver
            rel32(bytes, sum(at, 3)?, places.text, slot)?;
            rel32(bytes, sum(at, 8)?, places.text, resolver)
        }
        Machine::Arm64 => arm64::thunk(bytes, at, places.text, slot, resolver),
    }
}

/// The resolvers' rows in the exception directory.
pub(crate) fn unwind(out: &mut Vec<u8>, dlls: &[Dll], places: &Places, machine: Machine) -> Checked<()> {
    for dll in dlls {
        unwind_row(out, dll, places, machine)?;
    }
    Ok(())
}
fn unwind_row(out: &mut Vec<u8>, dll: &Dll, places: &Places, machine: Machine) -> Checked<()> {
    let start = sum(places.text, dll.resolver)?;
    match machine {
        Machine::I386 => Ok(()),
        Machine::Amd64 => {
            push32(out, start)?;
            push32(out, sum(start, x86::RESOLVER.len() as u64)?)?;
            push32(out, places.xdata)
        }
        Machine::Arm64 => {
            push32(out, start)?;
            push32(out, places.xdata)
        }
    }
}
fn push32(out: &mut Vec<u8>, value: u64) -> Checked<()> {
    match u32::try_from(value) {
        Ok(value) => {
            out.extend_from_slice(&value.to_le_bytes());
            Ok(())
        }
        Err(_) => Err(Fault::Width(value)),
    }
}

/// The fields that hold absolute addresses, which move with the image.
pub(crate) fn moved(out: &mut Vec<(u64, u16)>, dlls: &[Dll], places: &Places, machine: Machine) -> Checked<()> {
    for dll in dlls {
        moved_code(out, dll, places, machine)?;
        moved_stubs(out, sum(places.writable, dll.iat)?, dll, machine)?;
        moved_unload(out, dll, places, machine)?;
    }
    Ok(())
}
fn moved_code(out: &mut Vec<(u64, u16)>, dll: &Dll, places: &Places, machine: Machine) -> Checked<()> {
    match machine {
        Machine::I386 => {
            let field = sum(dll.resolver, x86::MERGE_DESCRIPTOR)?;
            out.push((sum(places.text, field)?, IMAGE_REL_BASED_HIGHLOW));
            for import in &dll.imports {
                out.push((sum(places.text, sum(import.thunk, 1)?)?, IMAGE_REL_BASED_HIGHLOW));
            }
            Ok(())
        }
        Machine::Amd64 | Machine::Arm64 => Ok(()),
    }
}
fn moved_unload(out: &mut Vec<(u64, u16)>, dll: &Dll, places: &Places, machine: Machine) -> Checked<()> {
    match dll.unload {
        Some(unload) => moved_stubs(out, sum(places.data, unload)?, dll, machine),
        None => Ok(()),
    }
}
fn moved_stubs(out: &mut Vec<(u64, u16)>, first: u64, dll: &Dll, machine: Machine) -> Checked<()> {
    let mut at = first;
    let kind = match machine {
        Machine::I386 => IMAGE_REL_BASED_HIGHLOW,
        Machine::Amd64 | Machine::Arm64 => IMAGE_REL_BASED_DIR64,
    };
    for _ in &dll.imports {
        out.push((at, kind));
        at = sum(at, width(machine))?;
    }
    Ok(())
}
