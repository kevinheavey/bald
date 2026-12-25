//! The imports of flat-namespace dylibs.
//!
//! ld64 links a `-flat_namespace` main executable as if it referenced every
//! undefined symbol of each binary dylib it loads that was itself linked
//! flat (no `MH_TWOLEVEL`): dyld looks those names up in every image,
//! the executable included, so they load archive members and LTO keeps
//! their bitcode definitions. `-dead_strip` may still remove them, but the
//! stripping that an LTO link does unasked may not.

use bald_macho_input::MachoObject;
use bald_macho_types::{LC_DYSYMTAB, LC_SYMTAB, MH_MAGIC, MH_MAGIC_64, MH_TWOLEVEL, N_NO_DEAD_STRIP};
use rustc_hash::FxHashSet;

/// Exempts the external definitions of `names` from dead stripping.
pub fn keep(objects: &mut [MachoObject<'_>], names: &FxHashSet<&[u8]>) {
    if names.is_empty() {
        return;
    }
    for object in objects {
        let found: Vec<usize> = (object.symbols.iter().enumerate())
            .filter(|(_, symbol)| {
                !symbol.is_stab() && symbol.is_ext() && !symbol.is_undef() && names.contains(object.sym_name(symbol))
            })
            .map(|(index, _)| index)
            .collect();
        for index in found {
            object.symbols[index].n_desc |= N_NO_DEAD_STRIP;
        }
    }
}

/// The undefined symbols of a flat binary dylib, or none for a two-level
/// one, a text stub, or anything this cannot read (the dylib parser reports
/// malformed input).
pub fn undefined_names<'a>(name: &str, data: &'a [u8], cputype: i32) -> Vec<&'a [u8]> {
    let data = if bald_macho_fat::is_fat(data) {
        match bald_macho_fat::fat_slice(name, data, cputype) {
            Ok(slice) => slice,
            Err(_) => return Vec::new(),
        }
    } else {
        data
    };
    read(data).unwrap_or_default()
}

fn word(data: &[u8], at: usize) -> Option<u32> {
    Some(u32::from_le_bytes(data.get(at..at.checked_add(4)?)?.try_into().ok()?))
}

fn read(data: &[u8]) -> Option<Vec<&[u8]>> {
    let (header, entry) = match word(data, 0)? {
        MH_MAGIC_64 => (32, 16),
        MH_MAGIC => (28, 12),
        _ => return None,
    };
    if word(data, 24)? & MH_TWOLEVEL != 0 {
        return None;
    }
    let ncmds = word(data, 16)?;
    let (mut symtab, mut undefs) = (None, None);
    let mut at = header;
    for _ in 0..ncmds {
        let (cmd, size) = (word(data, at)?, word(data, at + 4)? as usize);
        match cmd {
            LC_SYMTAB => symtab = Some((word(data, at + 8)?, word(data, at + 16)?, word(data, at + 20)?)),
            LC_DYSYMTAB => undefs = Some((word(data, at + 24)?, word(data, at + 28)?)),
            _ => {}
        }
        at = at.checked_add(size.max(8))?;
    }
    let ((symoff, stroff, strsize), (first, count)) = (symtab?, undefs?);
    let strings = data.get(stroff as usize..(stroff as usize).checked_add(strsize as usize)?)?;
    (first..first.checked_add(count)?)
        .map(|index| {
            let strx = word(data, (symoff as usize).checked_add(index as usize * entry)?)? as usize;
            let tail = strings.get(strx..)?;
            Some(&tail[..tail.iter().position(|&byte| byte == 0)?])
        })
        .collect()
}
