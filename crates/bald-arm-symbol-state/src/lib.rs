use bald_elf_types::{STT_FUNC, STT_GNU_IFUNC};
use bald_input_types::FileRef;
use bald_resolve_types::Resolution;

/// Non-function target policy: preserve the encoded state for section
/// labels, but enter ARM for GNU absolute/script targets. Functions have
/// no override, so their value's Thumb bit decides interworking.
#[inline]
pub fn place_policy(
    files: &[FileRef],
    resolution: Option<&Resolution<'_>>,
    lld: bool,
    file_idx: usize,
    sym: usize,
) -> Option<bool> {
    let obj = &files[file_idx];
    let non_function = |t| !matches!(t, STT_FUNC | STT_GNU_IFUNC);
    let Some(global) = sym.checked_sub(obj.first_global) else {
        return obj
            .symbols
            .get(sym)
            .filter(|s| non_function(s.sym_type()))
            .map(|_| lld || obj.sym_real_section(sym).is_some());
    };
    let resolution = resolution?;
    let global = resolution.file_globals[file_idx][global];
    if let Some(symbol) = resolution.script_symbol(global) {
        return non_function(symbol.sym_type).then_some(lld);
    }
    match resolution.globals.at(global.index()).def() {
        bald_global_record::Definition::Section(id) => {
            non_function(files[id.file.index()].symbols[id.sym.index()].sym_type()).then_some(true)
        }
        bald_global_record::Definition::Absolute { sym_type, .. }
        | bald_global_record::Definition::Dynamic { sym_type, .. } => non_function(sym_type).then_some(lld),
        bald_global_record::Definition::LinkerDefined => Some(lld),
        bald_global_record::Definition::Common { .. }
        | bald_global_record::Definition::WeakUndef
        | bald_global_record::Definition::DeferredUndef
        | bald_global_record::Definition::DiscardedCommon { .. } => None,
    }
}

/// Whether a branch relocation can land in either state: a call (BL and
/// BLX swap), or a branch a state-changing thunk can carry.
#[inline]
pub fn state_changing_branch(rtype: u32) -> bool {
    use bald_elf_arm::{R_ARM_CALL, R_ARM_JUMP24, R_ARM_PC24, R_ARM_PLT32, R_ARM_THM_CALL, R_ARM_THM_JUMP24};
    matches!(rtype, R_ARM_CALL | R_ARM_JUMP24 | R_ARM_PC24 | R_ARM_PLT32 | R_ARM_THM_CALL | R_ARM_THM_JUMP24)
}

/// The state of the code an untyped label (no `%function`) names, from its
/// object's mapping symbols: `$a` before it means ARM, `$t` Thumb. A Thumb
/// `bl` to an ARM routine assembled without a type must still become BLX
/// (GNU ld PR 15217). `None` for a function, a section symbol, a label
/// outside code or in data (`$d`), or one with no mapping symbol before it:
/// then the encoded state stands.
#[cold]
pub fn mapped_thumb(
    files: &[FileRef],
    resolution: Option<&Resolution<'_>>,
    file_idx: usize,
    sym: usize,
) -> Option<bool> {
    let obj = &files[file_idx];
    let (file, index) = match sym.checked_sub(obj.first_global) {
        None => (obj, sym),
        Some(global) => {
            let resolution = resolution?;
            let global = resolution.file_globals[file_idx][global];
            let bald_global_record::Definition::Section(id) = resolution.globals.at(global.index()).def() else {
                return None;
            };
            (&files[id.file.index()], id.sym.index())
        }
    };
    let symbol = file.symbols.get(index)?;
    if !matches!(symbol.sym_type(), bald_elf_types::STT_NOTYPE | bald_elf_types::STT_OBJECT) {
        return None;
    }
    let section = file.sym_real_section(index)?;
    let value = symbol.st_value;
    let mut best: Option<(u64, u8)> = None;
    for (i, candidate) in file.symbols.iter().enumerate().take(file.first_global).skip(1) {
        if candidate.st_value > value
            || best.is_some_and(|(at, _)| at > candidate.st_value)
            || file.sym_real_section(i) != Some(section)
        {
            continue;
        }
        let name = file.sym_name(candidate);
        let kind = match name {
            [b'$', kind @ (b'a' | b't' | b'd'), rest @ ..] if rest.is_empty() || rest[0] == b'.' => *kind,
            _ => continue,
        };
        best = Some((candidate.st_value, kind));
    }
    match best?.1 {
        b'a' => Some(false),
        b't' => Some(true),
        _ => None,
    }
}
