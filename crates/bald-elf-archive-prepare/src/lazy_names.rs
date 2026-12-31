//! Definitions that can satisfy script checks without extracting a member.
use bald_input_types as input_types;
use rayon::prelude::*;
use rustc_hash::FxHashSet;

/// Which definitions the script can ask about. A version script with no
/// mask needs all spellings, including ones whose lengths are unknown.
#[derive(Clone, Copy)]
pub enum Requests<'a> {
    None,
    Provides(&'a FxHashSet<&'a [u8]>),
    Script(Option<u64>),
}

/// A length difference of 64 admits an extra spelling. The script still
/// checks the full name.
pub fn length_bit(len: usize) -> u64 {
    1u64.wrapping_shl(len as u32)
}

/// The lazy symbol summary of an archive member or a lazily loaded LTO unit.
pub fn unit_symbols<'link>(unit: &input_types::RawInput<'link>) -> Option<&'link [input_types::LazySym<'link>]> {
    match unit {
        input_types::RawInput::Member(member) => Some(member.symbols.rows()),
        input_types::RawInput::Lto(unit) if unit.lazy => unit.syms,
        input_types::RawInput::Object(_) | input_types::RawInput::Dso(_) | input_types::RawInput::Lto(_) => None,
    }
}

/// The spelling supplied by a lazy definition, including a common symbol.
pub fn definition<'link>(symbol: &input_types::LazySym<'link>) -> Option<&'link [u8]> {
    match symbol {
        input_types::LazySym::Def(name)
        | input_types::LazySym::StrongDef(name)
        | input_types::LazySym::Common(name) => Some(*name),
        input_types::LazySym::StrongUndef(_) | input_types::LazySym::WeakUndef(_) => None,
    }
}

fn gather_units<'link>(
    units: &[input_types::RawInput<'link>],
    mask: u64,
    wanted: impl Fn(&[u8]) -> bool,
) -> Vec<&'link [u8]> {
    let mut names = Vec::new();
    for unit in units {
        // Deferred members already record the length of every name.
        // Leave the symbol rows unbuilt when no length can match.
        if mask != u64::MAX
            && let input_types::RawInput::Member(member) = unit
            && matches!(member.symbols.lazy(), input_types::LazyRows::Deferred(_))
            && !member.symbols.metadata().iter().any(|row| mask & length_bit(row.len as usize) != 0)
        {
            continue;
        }
        let Some(symbols) = unit_symbols(unit) else { continue };
        for name in symbols.iter().filter_map(definition) {
            if mask & length_bit(name.len()) != 0 && wanted(name) {
                names.push(name);
            }
        }
    }
    names
}

/// Keep the input order for both the script names and the default versions.
/// The latter also supply plain aliases that can be shorter than any
/// versioned spelling selected by the script.
pub fn gather<'link>(
    par: &bald_par::Par,
    raw: &[input_types::RawInput<'link>],
    requests: Requests<'_>,
    ir: Vec<&'link [u8]>,
    compiled: &[&'link [u8]],
) -> (Vec<&'link [u8]>, Vec<&'link [u8]>) {
    let mut names = Vec::new();
    if !matches!(requests, Requests::None | Requests::Script(Some(0))) {
        let provide_lengths = match requests {
            Requests::Provides(provides) if provides.len() <= 64 => {
                provides.iter().fold(0u64, |mask, name| mask | length_bit(name.len()))
            }
            Requests::None | Requests::Provides(_) | Requests::Script(_) => u64::MAX,
        };
        let runs: Vec<Vec<&[u8]>> = par
            .chunks(raw, 256)
            .map(|units| match requests {
                Requests::Script(Some(mask)) => gather_units(units, mask, |_| true),
                Requests::Script(None) => gather_units(units, u64::MAX, |_| true),
                Requests::Provides(provides) => gather_units(units, provide_lengths, |name| provides.contains(name)),
                Requests::None => unreachable!(),
            })
            .collect();
        bald_parallel_write::append_runs(par, None, &mut names, runs.iter().map(Vec::as_slice));
    }
    let members_end = names.len();
    names.extend(ir);
    names.extend_from_slice(compiled);
    if names.is_empty() && !matches!(requests, Requests::Script(Some(_))) {
        return (names, Vec::new());
    }
    let is_default = |name: &&[u8]| input_types::split_default_version(name).is_some();
    if !matches!(requests, Requests::Script(_)) {
        // The first pass already selected every name that can be read.
        let defaults = names.iter().copied().filter(is_default).collect();
        return (names, defaults);
    }
    // Even when all the script patterns are wildcards, keep default
    // versions for resolution. Skip members known to have no '@'.
    let names_hold_at = |unit: &&input_types::RawInput<'_>| match unit {
        input_types::RawInput::Member(member) => {
            member.symbols.metadata().len() != member.symbols.lazy().len()
                || member
                    .symbols
                    .metadata()
                    .first()
                    .is_some_and(|row| row.flags & input_types::GsymMeta::MEMBER_NAMES_HOLD_AT != 0)
        }
        input_types::RawInput::Object(_) | input_types::RawInput::Dso(_) | input_types::RawInput::Lto(_) => true,
    };
    let mut defaults: Vec<_> = par
        .iter(raw)
        .filter(names_hold_at)
        .filter_map(unit_symbols)
        .flat_map_iter(|syms| syms.iter().filter_map(definition))
        .filter(is_default)
        .collect();
    defaults.extend(names[members_end..].iter().copied().filter(is_default));
    (names, defaults)
}
