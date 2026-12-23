use bald_elf_types::{STT_FUNC, STT_GNU_IFUNC};
use bald_input_types::{FileRef, SectionId};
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
    match resolution.globals[global.index()].def {
        bald_resolve_types::Definition::Section(id) => {
            non_function(files[id.file.index()].symbols[id.sym.index()].sym_type()).then_some(true)
        }
        bald_resolve_types::Definition::Absolute { sym_type, .. }
        | bald_resolve_types::Definition::Dynamic { sym_type, .. } => non_function(sym_type).then_some(lld),
        bald_resolve_types::Definition::LinkerDefined => Some(lld),
        bald_resolve_types::Definition::Common { .. }
        | bald_resolve_types::Definition::WeakUndef
        | bald_resolve_types::Definition::DeferredUndef
        | bald_resolve_types::Definition::DiscardedCommon { .. } => None,
    }
}

/// Whether a branch relocation can land in either state: a call (BL and
/// BLX swap), or a branch a state-changing thunk can carry.
#[inline]
pub fn state_changing_branch(rtype: u32) -> bool {
    use bald_elf_arm::{R_ARM_CALL, R_ARM_JUMP24, R_ARM_PC24, R_ARM_PLT32, R_ARM_THM_CALL, R_ARM_THM_JUMP24};
    matches!(rtype, R_ARM_CALL | R_ARM_JUMP24 | R_ARM_PC24 | R_ARM_PLT32 | R_ARM_THM_CALL | R_ARM_THM_JUMP24)
}

/// Where each file's code changes state, from its mapping symbols. A file is
/// read when the first branch to an untyped label in it asks, and once: such
/// calls can be as many as the symbols.
#[derive(Default)]
pub struct MappedStates(bald_par::Once<Box<[bald_par::Once<States>]>>);

/// A file's `$a`, `$t` and `$d` symbols by section and value, in symbol order
/// where those are equal.
struct States(Vec<(SectionId, u64, u8)>);

impl States {
    fn of(file: &FileRef<'_>) -> Self {
        let mut states: Vec<_> = (1..file.first_global.min(file.symbols.len()))
            .filter_map(|index| {
                let symbol = &file.symbols[index];
                let kind = match file.sym_name(symbol) {
                    [b'$', kind @ (b'a' | b't' | b'd'), rest @ ..] if rest.is_empty() || rest[0] == b'.' => *kind,
                    _ => return None,
                };
                Some((file.sym_real_section(index)?, symbol.st_value, kind))
            })
            .collect();
        states.sort_by_key(|&(section, value, _)| (section, value));
        Self(states)
    }

    /// The last mapping symbol of `section` at or before `value`.
    fn at(&self, section: SectionId, value: u64) -> Option<u8> {
        let after = self.0.partition_point(|&(s, v, _)| (s, v) <= (section, value));
        self.0[..after].last().filter(|state| state.0 == section).map(|state| state.2)
    }
}

impl MappedStates {
    /// The state of the code an untyped label (no `%function`) names, from its
    /// object's mapping symbols: `$a` before it means ARM, `$t` Thumb. A Thumb
    /// `bl` to an ARM routine assembled without a type must still become BLX
    /// (GNU ld PR 15217). `None` for a function, a section symbol, a label
    /// outside code or in data (`$d`), or one with no mapping symbol before it:
    /// then the encoded state stands.
    #[cold]
    pub fn thumb(
        &self,
        files: &[FileRef],
        resolution: Option<&Resolution<'_>>,
        file_idx: usize,
        sym: usize,
    ) -> Option<bool> {
        let (file_idx, index) = match sym.checked_sub(files[file_idx].first_global) {
            None => (file_idx, sym),
            Some(global) => {
                let resolution = resolution?;
                let global = resolution.file_globals[file_idx][global];
                let bald_resolve_types::Definition::Section(id) = resolution.globals[global.index()].def else {
                    return None;
                };
                (id.file.index(), id.sym.index())
            }
        };
        let file = &files[file_idx];
        let symbol = file.symbols.get(index)?;
        if !matches!(symbol.sym_type(), bald_elf_types::STT_NOTYPE | bald_elf_types::STT_OBJECT) {
            return None;
        }
        let section = file.sym_real_section(index)?;
        let states = self.0.get_or_init(|| files.iter().map(|_| bald_par::Once::new()).collect());
        match states[file_idx].get_or_init(|| States::of(file)).at(section, symbol.st_value)? {
            b'a' => Some(false),
            b't' => Some(true),
            _ => None,
        }
    }
}
