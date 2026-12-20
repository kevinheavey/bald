//! Input targets before and after archive selection.
use anyhow::{Result, bail};
use bald_elf_types::Arch;
use bald_input_types::RawInput;
use bald_input_types::member_target::{Ident, native};
use rayon::prelude::*;
use std::borrow::Cow;

struct Target<'a> {
    name: &'a str,
    ident: Ident,
    lazy: bool,
}

fn target<'a>(input: &'a RawInput<'_>, lazy_only: bool) -> Option<Target<'a>> {
    let (name, ident, lazy) = match input {
        RawInput::Member(member) => (member.name, native(member.data)?, true),
        RawInput::Lto(unit) if !lazy_only || unit.lazy => {
            // GCC IR has an ELF wrapper, LLVM IR a target triple.
            let ident = native(unit.data).or_else(|| {
                let triple = bald_llvm_irsymtab::target_triple(unit.data)?;
                let arch = Arch::from_triple(std::str::from_utf8(triple).ok()?)?;
                Some((arch.e_machine(), arch.is_32bit(), arch.big_endian()))
            })?;
            (unit.name, ident, unit.lazy)
        }
        RawInput::Object(obj) if !lazy_only && obj.e_machine != 0 => {
            (obj.name, (obj.e_machine, obj.elf32, obj.big_endian), false)
        }
        RawInput::Dso(dso) if !lazy_only => (dso.name.as_str(), (dso.e_machine, dso.elf32, dso.big_endian), false),
        RawInput::Lto(_) | RawInput::Dso(_) | RawInput::Object(_) => return None,
    };
    Some(Target { name, ident, lazy })
}

/// LLD checks even unextracted members. Infer the fallback for an archive-only
/// link in the same pass, before a plugin can discard an unused IR member.
pub fn lld(par: &bald_par::Par, raw: &[RawInput<'_>], uniform_native: Option<Ident>) -> Result<Option<Ident>> {
    let mut inputs = raw.iter();
    let Some(first) = inputs.find_map(|input| target(input, false)) else {
        return Ok(None);
    };
    // With an eager anchor and one matching target observed across the
    // native members, avoid touching cold headers or scheduling another scan.
    if !first.lazy && uniform_native == Some(first.ident) {
        return Ok(None);
    }
    // Two eager inputs are checked by the existing target selection. Keep the
    // earliest conflict deterministic without serialising large archive scans.
    let bad = par
        .iter(inputs.as_slice())
        .with_min_len(256)
        .filter_map(|input| target(input, !first.lazy))
        .find_first(|other| other.ident != first.ident);
    if let Some(bad) = bad {
        bail!("{} is incompatible with {}", bad.name, first.name);
    }
    Ok(first.lazy.then_some(first.ident))
}

/// LLD's --noinhibit-exec discards incompatible inputs, including members
/// that could otherwise be extracted by -u or a plugin. Keep the chosen
/// machine even when the remaining link has no eager inputs.
#[cold]
pub fn recover(
    raw: &mut Vec<RawInput<'_>>,
    positions: Option<&mut Cow<'_, [u32]>>,
    forced: Option<Arch>,
    diagnostics: &bald_args_diagnostics::Diagnostics,
) -> Option<Ident> {
    let mut selected = forced.map(|arch| ((arch.e_machine(), arch.is_32bit(), arch.big_endian()), format!("{arch:?}")));
    let mut removed = Vec::new();
    let mut index = 0;
    raw.retain(|input| {
        let at = index;
        index += 1;
        let Some(unit) = target(input, false) else {
            return true;
        };
        let (ident, name) = selected.get_or_insert_with(|| (unit.ident, unit.name.to_owned()));
        if unit.ident == *ident {
            return true;
        }
        diagnostics.warn(format_args!("{} is incompatible with {name}", unit.name));
        removed.push(at);
        false
    });
    // Positions refer to boundaries in the original sequence. An input
    // removed exactly at a boundary does not move that boundary.
    if !removed.is_empty()
        && let Some(positions) = positions
    {
        for at in positions.to_mut() {
            *at -= removed.partition_point(|&i| i < *at as usize) as u32;
        }
    }
    selected.map(|(ident, _)| ident)
}

/// Refuse foreign bitcode before passing selected inputs to the plugin.
pub fn bitcode(raw: &[RawInput<'_>], live: Option<&[bool]>) -> Result<()> {
    let mut target = raw.iter().find_map(|unit| match unit {
        RawInput::Object(object) => {
            Some((object.name, Arch::from_header(object.e_machine, object.elf32, object.big_endian, object.e_flags)?))
        }
        RawInput::Dso(dso) => {
            Some((dso.name.as_str(), Arch::from_header(dso.e_machine, dso.elf32, dso.big_endian, dso.e_flags)?))
        }
        RawInput::Lto(_) | RawInput::Member(_) => None,
    });
    for (index, unit) in raw.iter().enumerate() {
        let RawInput::Lto(unit) = unit else {
            continue;
        };
        // GNU mode checks only extracted members. In LLD mode the earlier
        // input check also covers unselected archive members.
        let extracted = live.is_some_and(|live| live.get(index) == Some(&true));
        let Some(triple) = (!unit.lazy || extracted).then(|| bald_llvm_irsymtab::target_triple(unit.data)).flatten()
        else {
            continue;
        };
        let triple = String::from_utf8_lossy(triple);
        let Some(arch) = Arch::from_triple(&triple) else {
            continue;
        };
        match target {
            None => target = Some((unit.name, arch)),
            Some((name, expected))
                if expected != arch
                    && !(expected.is_ppc64() && arch.is_ppc64() && expected.big_endian() == arch.big_endian()) =>
            {
                bail!("{}: LLVM bitcode for {triple} is incompatible with {name} ({expected:?})", unit.name)
            }
            Some(_) => {}
        }
    }
    Ok(())
}
