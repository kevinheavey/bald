//! Deterministic wrong links for the pinned x86-64 corpus. Select changes
//! from the original ELF alone, before consulting the validator's verdicts.
//! Never publish a changed executable or pass one to the runtime tests.
mod coordinated;

use anyhow::{Context, Result, ensure};
use bald_validate::{Error, validate_invocation};
use iced_x86::{Code, Decoder, DecoderOptions, Mnemonic};
use object::read::elf::ElfFile64;
use object::{LittleEndian as Le, Object, ObjectSection, ObjectSymbol, SymbolKind, elf};
use serde_json::{Value, json};
use std::ffi::{OsStr, OsString};

type Image<'a> = ElfFile64<'a, Le>;

struct Edit {
    offset: usize,
    bytes: Vec<u8>,
}

impl Edit {
    fn new(offset: usize, bytes: impl Into<Vec<u8>>) -> Self {
        Self { offset, bytes: bytes.into() }
    }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn word(bytes: &[u8]) -> u32 {
    u32::from_le_bytes(bytes[..4].try_into().unwrap())
}

fn long(bytes: &[u8]) -> u64 {
    u64::from_le_bytes(bytes[..8].try_into().unwrap())
}

// Rotate the scan by a word of the original SHA-256. Avoid always
// selecting CRT references shared by unrelated applications.
fn rotated<T>(rows: &[T], seed: usize) -> impl Iterator<Item = (usize, &T)> {
    let start = seed % rows.len().max(1);
    rows.iter().enumerate().skip(start).chain(rows.iter().enumerate().take(start))
}

// Keep the entry and its symbol consistent, but start in main instead
// of the startup routine. Both addresses still name executable code.
fn entry(file: &Image<'_>) -> Option<Vec<Edit>> {
    let table = file.section_by_name(".symtab")?.file_range()?.0 as usize;
    let function = |name| {
        file.symbols().find(|s| s.kind() == SymbolKind::Text && s.is_definition() && s.name().ok() == Some(name))
    };
    let start = function("_start")?;
    let main = function("main")?;
    if start.address() != file.entry() || start.address() == main.address() {
        return None;
    }
    Some(vec![
        Edit::new(24, main.address().to_le_bytes()),
        Edit::new(table + start.index().0 * 24 + 8, main.address().to_le_bytes()),
        Edit::new(table + main.index().0 * 24 + 8, start.address().to_le_bytes()),
    ])
}

fn permissions(file: &Image<'_>) -> Option<Vec<Edit>> {
    let (i, header) =
        file.elf_program_headers().iter().enumerate().find(|(_, h)| {
            h.p_type.get(Le) == elf::PT_LOAD && h.p_flags.get(Le) & (elf::PF_X | elf::PF_W) == elf::PF_X
        })?;
    let offset = file.elf_header().e_phoff.get(Le) as usize + 56 * i + 4;
    Some(vec![Edit::new(offset, (header.p_flags.get(Le) | elf::PF_W).to_le_bytes())])
}

// Use decoded function bodies and redirect to another destination of the
// same kind already used by this binary. Leave all opcodes unchanged.
fn redirect(file: &Image<'_>, seed: usize, call: bool) -> Option<Vec<Edit>> {
    let text = file.section_by_name(".text")?;
    let range = file.section_by_name(".rodata").map(|s| s.address()..s.address() + s.size());
    let mut first = None;
    let symbols: Vec<_> = file
        .symbols()
        .filter(|s| s.kind() == SymbolKind::Text && s.section_index() == Some(text.index()) && s.size() > 0)
        .collect();
    for (_, symbol) in rotated(&symbols, seed) {
        let Some(bytes) = text.data_range(symbol.address(), symbol.size()).ok().flatten() else { continue };
        let mut decoder = Decoder::with_ip(64, bytes, symbol.address(), DecoderOptions::NONE);
        while decoder.can_decode() {
            let ins = decoder.decode();
            let target = if call && ins.code() == Code::Call_rel32_64 {
                ins.near_branch_target()
            } else if !call
                && ins.mnemonic() == Mnemonic::Lea
                && ins.memory_base() == iced_x86::Register::RIP
                && range.as_ref()?.contains(&ins.ip_rel_memory_address())
            {
                ins.ip_rel_memory_address()
            } else {
                continue;
            };
            let offsets = decoder.get_constant_offsets(&ins);
            let pos = if call { offsets.immediate_offset() } else { offsets.displacement_offset() };
            let site = (text.file_range()?.0 + (ins.ip() - text.address())) as usize + pos;
            let (original, base, at) = *first.get_or_insert((target, ins.next_ip(), site));
            if target != original
                && let Ok(delta) = i32::try_from(i128::from(target) - i128::from(base))
            {
                return Some(vec![Edit::new(at, delta.to_le_bytes())]);
            }
        }
    }
    None
}

// Exchange two different JUMP_SLOT symbol indices without disturbing the
// table order, jump stubs, relocation types or locations of the GOT slots.
fn imports(file: &Image<'_>, seed: usize) -> Option<Vec<Edit>> {
    let section = file.section_by_name(".rela.plt")?;
    let start = section.file_range()?.0 as usize;
    let mut rows = rotated(section.data().ok()?.as_chunks::<24>().0, seed)
        .filter(|(_, r)| word(&r[8..]) == elf::R_X86_64_JUMP_SLOT);
    let (i, a) = rows.next()?;
    let (j, b) = rows.find(|(_, r)| r[12..16] != a[12..16])?;
    Some(vec![Edit::new(start + i * 24 + 12, &b[12..16]), Edit::new(start + j * 24 + 12, &a[12..16])])
}

// Swap two pointer targets, including each pre-loader word when the
// linker stores the addend there. A zero-initialized RELA site stays zero.
fn pointers(file: &Image<'_>, seed: usize) -> Option<Vec<Edit>> {
    let section = file.section_by_name(".rela.dyn")?;
    let start = section.file_range()?.0 as usize;
    let mut rows = rotated(section.data().ok()?.as_chunks::<24>().0, seed)
        .filter(|(_, r)| word(&r[8..]) == elf::R_X86_64_RELATIVE && long(&r[16..]) != 0);
    let (i, a) = rows.next()?;
    let (j, b) = rows.find(|(_, r)| r[16..] != a[16..])?;
    let mut edits = Vec::new();
    for (index, from, to) in [(i, a, b), (j, b, a)] {
        let address = long(from);
        let (offset, data) = file.sections().find_map(|s| {
            let bytes = s.data_range(address, 8).ok()??;
            Some((s.file_range()?.0 + (address - s.address()), bytes))
        })?;
        if data == &from[16..] {
            edits.push(Edit::new(offset as usize, &to[16..]));
        } else if data != [0; 8] {
            return None;
        }
        edits.push(Edit::new(start + index * 24 + 16, &to[16..]));
    }
    Some(edits)
}

// The PCs remain sorted, but each now finds the other function's unwind record.
fn unwind(file: &Image<'_>, seed: usize) -> Option<Vec<Edit>> {
    let section = file.section_by_name(".eh_frame_hdr")?;
    let data = section.data().ok()?;
    if data.get(..4)? != [1, 0x1b, 3, 0x3b] {
        return None;
    }
    let rows = data.get(12..)?.as_chunks::<8>().0;
    if rows.len() != word(&data[8..]) as usize {
        return None;
    }
    let mut candidates = rotated(rows, seed);
    let (i, a) = candidates.next()?;
    let (j, b) = candidates.find(|(_, row)| row[4..] != a[4..])?;
    let start = section.file_range()?.0 as usize + 16;
    Some(vec![Edit::new(start + i * 8, &b[4..]), Edit::new(start + j * 8, &a[4..])])
}

pub fn run(linker: &OsStr, args: &[OsString], image: &[u8], hash: &[u8; 32]) -> Result<Value> {
    let file = Image::parse(image)?;
    let argv: Vec<_> = std::iter::once(linker.to_owned()).chain(args.iter().cloned()).collect();
    let mut invocation = bald_validate_invocation::capture(&std::env::current_dir()?, &argv)?;
    // The real build ID has already been checked by the ordinary CLI.
    // Pin it for the control and every trial to isolate semantic checks.
    let id = file.build_id()?.map(hex);
    if let Some(id) = &id {
        invocation.build_id = format!("0x{id}").parse().map_err(anyhow::Error::msg)?;
    }
    validate_invocation(&invocation, image).context("mutation control did not verify")?;
    let seed = |index: usize| word(&hash[4 * index..]) as usize;
    let mut cases = json!({});
    for (name, changes) in [
        ("call_target", redirect(&file, seed(0), true)),
        ("rodata_reference", redirect(&file, seed(1), false)),
        ("entry_and_symbols", entry(&file)),
        ("load_permissions", permissions(&file)),
        ("import_pair", imports(&file, seed(2))),
        ("relative_pointers", pointers(&file, seed(3))),
        ("unwind_index", unwind(&file, seed(4))),
        ("startup_target", coordinated::startup(&file, seed(5))),
        ("frame_range", coordinated::frame(&file, seed(6))),
        ("versioned_imports", coordinated::versions(&file, seed(7))),
        ("lazy_binding", coordinated::lazy(&file, seed(2))),
        ("startup_arrays", coordinated::hooks(&file)),
    ] {
        let Some(changes) = changes else {
            cases[name] = json!({"status": "not_applicable"});
            continue;
        };
        let mut changed = image.to_vec();
        let mut edits = Vec::new();
        for Edit { offset, bytes } in changes {
            let range = offset..offset.checked_add(bytes.len()).context("mutation overflow")?;
            let before = image.get(range.clone()).context("mutation outside file")?;
            ensure!(before != bytes && changed[range.clone()] == *before, "invalid {name} edit");
            edits.push(json!({"offset":offset,"before":hex(before),"after":hex(&bytes)}));
            changed[range].copy_from_slice(&bytes);
        }
        ensure!(!edits.is_empty(), "empty {name} mutation");
        let (status, reason) = match validate_invocation(&invocation, &changed) {
            Ok(_) => ("survived", None),
            Err(Error::Contradiction(reason)) => ("detected", Some(reason)),
            Err(Error::Unsupported(reason)) => ("unsupported", Some(reason)),
        };
        cases[name] = json!({"status":status,"reason":reason,"edits":edits});
    }
    Ok(json!({"control":"verified","build_id":id,"cases":cases}))
}
