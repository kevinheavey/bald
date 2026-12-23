//! Archive members whose data definition overrides a common, in LTO links.
use anyhow::Result;
use bald_llvm_lto::Session;
use bald_macho_load_types::{ArchiveMember, LoadedState};
use rustc_hash::FxHashSet;

// libLTO's `lto_symbol_attributes`.
const DEFINITION: u32 = 0x700;
const REGULAR: u32 = 0x100;
const TENTATIVE: u32 = 0x200;
const WEAK: u32 = 0x300;
const PERMISSIONS: u32 = 0xe0;
const CODE: u32 = 0xa0;

/// As in a native link (`bald_macho_archive_tentative`, after ld64's
/// rdar://5894163), an archive member that gives a data definition to a
/// name the loaded inputs have only as a common is loaded, native or
/// bitcode, and its definition prevails. Only an archive's first member
/// defining a name is asked, as ld64's table of contents lookup does.
///
/// Returns whether a member was loaded: selection must then run again for
/// the references it brings.
///
/// # Errors
/// When a member's or module's symbols cannot be read.
pub fn load_overrides(state: &mut LoadedState<'_>, lto: &Session) -> Result<bool> {
    let (native, bitcode) = {
        let mut commons: FxHashSet<&[u8]> = FxHashSet::default();
        for object in &state.objects {
            commons.extend(object.symbols.iter().filter(|symbol| symbol.is_common()).map(|s| object.sym_name(s)));
        }
        for module in &state.bitcode {
            let symbols = &module.metadata(lto)?.symbols;
            commons.extend(symbols.iter().filter(|(_, flags)| flags & DEFINITION == TENTATIVE).map(|(n, _)| &n[..]));
        }
        // Commons are rare (C's -fcommon): without any, nothing else is read.
        if commons.is_empty() {
            return Ok(false);
        }
        for object in &state.objects {
            for symbol in &object.symbols {
                if !symbol.is_stab() && symbol.is_ext() && (symbol.is_defined_sect() || symbol.is_absolute()) {
                    commons.remove(object.sym_name(symbol));
                }
            }
        }
        for module in &state.bitcode {
            for (name, flags) in &module.metadata(lto)?.symbols {
                if matches!(flags & DEFINITION, REGULAR | WEAK) {
                    commons.remove(&name[..]);
                }
            }
        }
        if commons.is_empty() {
            return Ok(false);
        }
        let mut asked: FxHashSet<(String, &[u8])> = FxHashSet::default();
        let archive = |member: &str| {
            bald_input_file_name::archive_member(member).map_or(member, |(archive, _)| archive).to_owned()
        };
        let mut native = Vec::new();
        for (index, member) in state.archive_members.iter().enumerate() {
            let archive = archive(member.name());
            let names: Vec<&[u8]> = member
                .defined_names()
                .filter(|name| commons.contains(name))
                .filter(|name| asked.insert((archive.clone(), name)))
                .collect();
            if !names.is_empty() && defines_data(member, &names)? {
                native.push(index);
            }
        }
        let mut bitcode = Vec::new();
        for (index, (name, module)) in state.bitcode_members.iter().enumerate() {
            let archive = archive(name);
            let symbols = &module.metadata(lto)?.symbols;
            let data = symbols.iter().any(|(symbol, flags)| {
                flags & DEFINITION == REGULAR
                    && flags & PERMISSIONS != CODE
                    && commons.contains(&symbol[..])
                    && asked.insert((archive.clone(), &symbol[..]))
            });
            if data {
                bitcode.push(index);
            }
        }
        (native, bitcode)
    };
    if native.is_empty() && bitcode.is_empty() {
        return Ok(false);
    }
    let members = std::mem::take(&mut state.archive_members);
    for (index, member) in members.into_iter().enumerate() {
        if native.binary_search(&index).is_ok() {
            state.objects.push(member.materialize()?);
        } else {
            state.archive_members.push(member);
        }
    }
    let members = std::mem::take(&mut state.bitcode_members);
    for (index, (name, module)) in members.into_iter().enumerate() {
        if bitcode.binary_search(&index).is_ok() {
            state.bitcode.push(module);
        } else {
            state.bitcode_members.push((name, module));
        }
    }
    Ok(true)
}

/// Whether the member defines one of `names` outside code, as data.
fn defines_data(member: &ArchiveMember<'_>, names: &[&[u8]]) -> Result<bool> {
    let parsed;
    let object = match member {
        ArchiveMember::Parsed(object) => object,
        ArchiveMember::Lazy { name, data, .. } => {
            parsed = bald_macho_input::parse_bytes(name.clone(), data).map_err(bald_error_core::Error::into_anyhow)?;
            &parsed
        }
    };
    let code = bald_macho_types::S_ATTR_PURE_INSTRUCTIONS | bald_macho_types::S_ATTR_SOME_INSTRUCTIONS;
    Ok(object.symbols.iter().any(|symbol| {
        !symbol.is_stab()
            && symbol.is_ext()
            && symbol.is_defined_sect()
            && names.contains(&object.sym_name(symbol))
            && object.sections.get(usize::from(symbol.n_sect).wrapping_sub(1)).is_some_and(|s| s.flags & code == 0)
    }))
}
