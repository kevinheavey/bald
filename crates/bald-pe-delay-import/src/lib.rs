//! PE delay-load import tables, load thunks and resolver code.

use bstr::{BString, ByteSlice};
mod arm64;
mod write;
mod x86;
use anyhow::{Context, Result, ensure};
use bald_pe_import::{Needed, group};
use rustc_hash::FxHashMap;
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Machine {
    I386,
    Amd64,
    Arm64,
}
pub struct Plan {
    pub machine: Machine,
    pub size: u64,
    pub writable_size: u64,
    pub directory_size: u64,
    pub text_size: u64,
    pub slots: FxHashMap<BString, u64>,
    pub load_thunks: FxHashMap<BString, u64>,
    pub dlls: Vec<Dll>,
}
pub struct Dll {
    descriptor: u64,
    module: u64,
    iat: u64,
    int: u64,
    /// `/DELAY:UNLOAD`'s copy of the IAT in the read-only data, if any.
    unload: Option<u64>,
    resolver: u64,
    name: BString,
    name_off: u64,
    imports: Vec<Import>,
}
struct Import {
    name: BString,
    hint: u16,
    by_ordinal: bool,
    hint_name_off: u64,
    thunk: u64,
}
pub fn plan<const ARM64: bool, const I386: bool>(needed: &[Needed]) -> Result<Plan> {
    plan_with_guard(needed, ARM64, I386, false)
}
/// CFG call targets, including synthetic load thunks, occupy 16-byte slots.
pub fn plan_with_guard(needed: &[Needed], arm64: bool, i386: bool, guard_cf: bool) -> Result<Plan> {
    let machine = match (arm64, i386) {
        (true, true) => anyhow::bail!("conflicting delay import architectures"),
        (true, false) => Machine::Arm64,
        (false, true) => Machine::I386,
        _ => Machine::Amd64,
    };
    plan_for(needed, machine, guard_cf)
}
pub fn plan_for(needed: &[Needed], machine: Machine, guard_cf: bool) -> Result<Plan> {
    let i386 = machine == Machine::I386;
    let word = if i386 { 4 } else { 8 };
    let groups = group(needed, false);
    let directory_size = if groups.is_empty() {
        0
    } else {
        u64::try_from(groups.len() + 1)?.checked_mul(32).context("delay import directory overflow")?
    };
    let mut size = directory_size;
    let mut writable_size = groups.len() as u64 * 8;
    let mut int_cursor = size;
    size += groups.iter().map(|(_, imports)| imports.len() as u64 * word + 8).sum::<u64>();
    let mut text_size = 0;
    let mut slots = FxHashMap::default();
    let mut load_thunks = FxHashMap::default();
    let mut dlls = Vec::new();
    for (i, (name, imports)) in groups.into_iter().enumerate() {
        let module = i as u64 * 8;
        let iat = writable_size;
        writable_size += imports.len() as u64 * word + 8;
        let int = int_cursor;
        int_cursor += imports.len() as u64 * word + 8;
        let mut entries = Vec::new();
        for (j, needed) in imports.into_iter().enumerate() {
            slots.insert(needed.symbol.clone(), iat + j as u64 * word);
            let name_off = size;
            if !needed.by_ordinal {
                size += (needed.name.len() as u64 + 3 + 1) & !1;
            }
            if guard_cf {
                text_size =
                    bald_arithmetic::checked_align_up_pow2(text_size, 16).context("delay thunk alignment overflow")?;
            }
            let thunk = text_size;
            load_thunks.insert(needed.symbol.clone(), thunk);
            text_size += if i386 { 10 } else { 12 };
            entries.push(Import {
                name: needed.name.clone(),
                hint: needed.hint,
                by_ordinal: needed.by_ordinal,
                hint_name_off: name_off,
                thunk,
            });
        }
        let resolver = text_size;
        text_size += resolver_size(machine);
        let name_off = 0;
        dlls.push(Dll {
            descriptor: i as u64 * 32,
            module,
            iat,
            int,
            unload: None,
            resolver,
            name: name.to_owned(),
            name_off,
            imports: entries,
        });
    }
    for dll in &mut dlls {
        dll.name_off = size;
        size += dll.name.len() as u64 + 1;
    }
    ensure!(
        size <= u32::MAX as u64 && writable_size <= u32::MAX as u64 && text_size <= u32::MAX as u64,
        "delay import table exceeds PE limits"
    );
    Ok(Plan { machine, size, writable_size, directory_size, text_size, slots, load_thunks, dlls })
}
fn resolver_size(machine: Machine) -> u64 {
    match machine {
        Machine::I386 => x86::TAIL_MERGE.len() as u64,
        Machine::Amd64 => x86::RESOLVER.len() as u64,
        Machine::Arm64 => arm64::RESOLVER.len() as u64,
    }
}
/// Resolver, load-thunk and unwind-record chunks, as (offset, size).
/// Shared unwind information occupies [`Plan::unwind_size`] bytes.
pub struct CodeChunks {
    pub text: Vec<(u64, u64)>,
    pub pdata: Vec<(u64, u64)>,
}
impl Plan {
    /// link.exe's `/DELAY:UNLOAD`: give each DLL an unload IAT, the copy of
    /// its delay IAT that `__FUnloadDelayLoadedDLL2` restores, which
    /// lld-link silently left out (LLD #40927).
    pub fn with_unload(mut self) -> Result<Self> {
        let word = if self.machine == Machine::I386 { 4 } else { 8 };
        for dll in &mut self.dlls {
            self.size = bald_arithmetic::checked_align_up_pow2(self.size, word).context("unload IAT overflow")?;
            dll.unload = Some(self.size);
            self.size += dll.imports.len() as u64 * word + word;
        }
        ensure!(self.size <= u32::MAX as u64, "delay import table exceeds PE limits");
        Ok(self)
    }
    pub fn code_chunks(&self) -> CodeChunks {
        let resolver = resolver_size(self.machine);
        // x86's `mov eax, slot; jmp` occupies ten bytes.
        let thunk = if self.machine == Machine::I386 { 10 } else { 12 };
        let record = if self.machine == Machine::Arm64 { 8 } else { 12 };
        let mut chunks = CodeChunks { text: Vec::new(), pdata: Vec::new() };
        for (i, dll) in self.dlls.iter().enumerate() {
            chunks.text.push((dll.resolver, resolver));
            for import in &dll.imports {
                chunks.text.push((import.thunk, thunk));
            }
            if self.machine != Machine::I386 {
                chunks.pdata.push((i as u64 * record, record));
            }
        }
        chunks
    }
    /// lld-link's `__tailMerge_<dll>` and `__imp___load_<name>` code symbols.
    pub fn code_symbols(&self) -> Vec<(String, u64)> {
        let mut out = Vec::new();
        for dll in &self.dlls {
            out.push((format!("__tailMerge_{}", dll.name.to_ascii_lowercase().as_bstr()), dll.resolver));
            for import in dll.imports.iter().filter(|i| !i.by_ordinal) {
                out.push((format!("__imp___load_{}", import.name), import.thunk));
            }
        }
        out
    }
    pub fn unwind_size(&self) -> u64 {
        if self.machine == Machine::I386 {
            return 0;
        }
        if self.machine == Machine::Arm64 { 16 } else { 8 }
    }
}
/// RVA-dependent data/code plus the base relocation sites for initialized IAT pointers.
pub struct Output {
    pub data: Vec<u8>,
    pub writable: Vec<u8>,
    pub text: Vec<u8>,
    pub pdata: Vec<u8>,
    pub xdata: Vec<u8>,
    pub base_relocations: Vec<(u64, u16)>,
}
pub fn write(
    plan: &Plan,
    (data_rva, writable_rva): (u64, u64),
    text_rva: u64,
    xdata_rva: u64,
    image_base: u64,
    helper_rva: u64,
) -> Result<Output> {
    let places = write::Places {
        data: data_rva,
        writable: writable_rva,
        text: text_rva,
        xdata: xdata_rva,
        base: image_base,
        helper: helper_rva,
    };
    let mut data = vec![0; usize::try_from(plan.size)?];
    write::tables(&mut data, &plan.dlls, &places, plan.machine)?;
    let mut writable = vec![0; usize::try_from(plan.writable_size)?];
    write::slots(&mut writable, &plan.dlls, &places, plan.machine)?;
    let mut text = vec![0xcc; usize::try_from(plan.text_size)?];
    if plan.machine == Machine::Arm64 {
        for word in text.as_chunks_mut::<4>().0 {
            word.copy_from_slice(&0xd4200020u32.to_le_bytes());
        }
    }
    write::code(&mut text, &plan.dlls, &places, plan.machine)?;
    let mut pdata = Vec::new();
    write::unwind(&mut pdata, &plan.dlls, &places, plan.machine)?;
    let mut base_relocations = Vec::new();
    write::moved(&mut base_relocations, &plan.dlls, &places, plan.machine)?;
    let xdata = match plan.machine {
        Machine::I386 => Vec::new(),
        Machine::Arm64 => arm64::UNWIND.to_vec(),
        Machine::Amd64 => vec![1, 0x18, 1, 0, 0x18, 0xc2, 0, 0],
    };
    Ok(Output { data, writable, text, pdata, xdata, base_relocations })
}
