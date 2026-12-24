//! `S_TRAMPOLINE` records for the jumps a patch leaves where functions
//! were, as link.exe writes one for each jump of its incremental links:
//! a debugger steps through what they cover, and otherwise stops there or
//! steps over the call, since a jump has no lines.
use anyhow::{Context, Result, ensure};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_codeview_types::{u16_at, u32_at};
use bald_pdb_incremental_edits::edits::{module_count, module_record};
use bald_pdb_incremental_linker::{LinkerEdits, kind, records};
use bald_pdb_model::{Contribution, begin_symbol_record, finish_symbol_record, push16, push32};
use rustc_hash::FxHashSet;
use std::collections::BTreeMap;

const S_TRAMPOLINE: u16 = 0x112c;

/// A jump at `from` to `to`, each a section and an offset in it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Jump {
    pub from: (u16, u32),
    pub to: (u16, u32),
    pub size: u16,
}

/// The jumps a re-placing patch wrote.
#[derive(Default)]
pub struct Jumps<'a> {
    /// Each, with its section's characteristics.
    pub new: Vec<(Jump, u32)>,
    /// Whether the patched image still has a jump an earlier patch wrote.
    pub kept: Option<&'a dyn Fn(&Jump) -> bool>,
}

fn record(out: &mut Vec<u8>, jump: &Jump) -> Result<()> {
    let record = begin_symbol_record::<S_TRAMPOLINE>(out);
    // An incremental link's, rather than a branch island.
    push16(out, 0);
    push16(out, jump.size);
    push32(out, jump.from.1);
    push32(out, jump.to.1);
    push16(out, jump.from.0);
    push16(out, jump.to.0);
    finish_symbol_record(out, record)
}

fn parse(record: &[u8]) -> Result<Jump> {
    ensure!(record.len() >= 20, "truncated S_TRAMPOLINE");
    Ok(Jump {
        from: (u16_at(record, 16)?, u32_at(record, 8)?),
        to: (u16_at(record, 18)?, u32_at(record, 12)?),
        size: u16_at(record, 6)?,
    })
}

/// The linker module stream with the records of `jumps`, its new symbol
/// size and the jumps it no longer has. `None` when nothing changed.
#[expect(clippy::type_complexity)]
pub fn trampolines(stream: &[u8], symbols_size: usize, jumps: &Jumps<'_>) -> Result<Option<(Vec<u8>, u32, Vec<Jump>)>> {
    let mut fresh: FxHashSet<Jump> = jumps.new.iter().map(|&(jump, _)| jump).collect();
    let mut gone = Vec::new();
    let mut out = stream.get(..4).context("truncated linker module")?.to_vec();
    for record in records(stream, symbols_size)? {
        if kind(record) == S_TRAMPOLINE {
            let jump = parse(record)?;
            if !fresh.remove(&jump) && !jumps.kept.is_some_and(|kept| kept(&jump)) {
                gone.push(jump);
                continue;
            }
        }
        out.extend_from_slice(record);
    }
    if fresh.is_empty() && gone.is_empty() {
        return Ok(None);
    }
    for (jump, _) in &jumps.new {
        if fresh.remove(jump) {
            record(&mut out, jump)?;
        }
    }
    let size = u32::try_from(out.len())?;
    out.extend_from_slice(&stream[symbols_size..]);
    Ok(Some((out, size, gone)))
}

/// Bring the PDB's linker module's trampolines up to date, and `edits` with their
/// contributions, by which a debugger finds the module of an address, if the
/// PDB has a `linker` module.
pub fn update(
    par: &bald_par::Par,
    reader: &bald_pdb_msf::msf::Reader<'_>,
    dbi: &mut [u8],
    streams: &mut BTreeMap<usize, Vec<u8>>,
    (linker, jumps): (bool, &Jumps<'_>),
    edits: &mut LinkerEdits,
) -> Result<()> {
    if !linker || (jumps.kept.is_none() && jumps.new.is_empty()) {
        return Ok(());
    }
    let at = module_record(dbi, module_count(dbi)? - 1)?;
    let index = usize::from(u16_at(dbi, at + 34)?);
    let old = match streams.get(&index) {
        Some(old) => old.clone(),
        None => reader.stream(par, index)?.context("missing linker module")?,
    };
    let Some((new, size, gone)) = trampolines(&old, u32_at(dbi, at + 36)? as usize, jumps)? else {
        return Ok(());
    };
    let contribution = |jump: &Jump, characteristics| Contribution {
        module: 0,
        section: jump.from.0,
        offset: jump.from.1,
        size: u32::from(jump.size),
        characteristics,
        data_crc: 0,
    };
    edits.jumps_removed.extend(gone.iter().map(|jump| contribution(jump, 0)));
    edits.added.extend(jumps.new.iter().map(|(jump, characteristics)| contribution(jump, *characteristics)));
    Le::put_at::<u32>(dbi, at + 36, size);
    streams.insert(index, new);
    Ok(())
}
