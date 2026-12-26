//! Decline guaranteed capacity failures before decoding old placements or
//! scanning unchanged inputs. This lower bound never accepts a patch.
use bald_elf_replace_image::Image;
use bald_elf_replace_object::Object;
use bald_elf_replace_state::State;
use bald_elf_types::{SHF_EXECINSTR, SHF_TLS, SHF_WRITE, STB_LOCAL};
use bald_fast_relink_plan::ForeignChanges;
use bald_input_cache_state::CacheRead;
/// A broad edit cannot use re-placement without these output tables. Check
/// before mapping and hashing all changed inputs in the foreign proof.
pub fn image_supported(cache: CacheRead<'_>, tls_calls: bald_elf_replace_elf::TlsCalls) -> Result<(), String> {
    let file =
        cache.output_path().and_then(|path| std::fs::File::open(path).ok()).ok_or("the output cannot be opened")?;
    // SAFETY: a read-only view of the output checked by the in-place proof.
    // This inspection only declines; accepted attempts still run every proof.
    let map = unsafe { memmap2::Mmap::map(&file) }.map_err(|_| "the output cannot be mapped")?;
    supports(&Image::parse(&map, tls_calls)?)
}
pub fn supports(image: &Image<'_>) -> Result<(), String> {
    if image.symtab.is_none() {
        return Err("the image has no symbol table".into());
    }
    if image.elf.find(b".eh_frame").is_none()
        || !image.elf.segments.iter().any(|s| s.kind == bald_elf_types::PT_GNU_EH_FRAME)
    {
        return Err("the image has no unwind tables for re-placement".into());
    }
    Ok(())
}
/// GNU ld tags an image for the text relocations it has: an edit may remove
/// the last one, and the tags with it. LLD tags by option.
pub fn text_relocations(image: &Image<'_>, lld: bool) -> Result<(), String> {
    let textrel = |dynamic: &bald_elf_replace_image::Dynamic| {
        dynamic.get(bald_elf_types::DT_TEXTREL as u64).is_some()
            || dynamic
                .get(bald_elf_types::DT_FLAGS as u64)
                .is_some_and(|(_, flags)| flags & bald_elf_types::DF_TEXTREL != 0)
    };
    match !lld && image.dynamic.as_ref().is_some_and(textrel) {
        true => Err("an image with text relocations is not re-placed".into()),
        false => Ok(()),
    }
}
pub fn check(
    par: &bald_par::Par,
    image: &Image<'_>,
    state: Option<&State>,
    changes: &ForeignChanges,
    gc: bool,
) -> Result<(), String> {
    // Said before any input is read: on a large image that reading is
    // most of a full link.
    bald_elf_replace::collectable(image, gc)?;
    // GC may drop any contribution, so its size is no lower bound.
    if gc {
        return Ok(());
    }
    let initial;
    let state = match state {
        Some(state) => state,
        None => {
            let mut edit = bald_elf_replace_first::Edit::default();
            changes
                .files
                .iter()
                .filter_map(|file| bald_elf_replace_elf::Elf::parse(file.data))
                .for_each(|o| edit.add(&o));
            let len = image.elf.data.len() as u64;
            initial = bald_elf_replace_first::first(image, [0; 16], len, Default::default(), edit)
                .ok_or("the patch segments exceed the address space")?;
            &initial
        }
    };
    let room = state.data.capacity() - state.data.used();
    let mut required = 0u64;
    for input in &changes.files {
        // Archive membership and pinning need the full proof. A loose object
        // with only local definitions cannot reuse a pinned section address.
        let Ok(object) = Object::parse(par, input.data) else {
            continue;
        };
        if object.symbols.iter().any(|s| s.binding() != STB_LOCAL && s.in_section()) {
            continue;
        }
        for (i, section) in object.elf.sections.iter().enumerate() {
            if object.ignored_by_patch(i)
                || object.group_of[i].is_some()
                || section.flags & (SHF_WRITE | SHF_EXECINSTR | SHF_TLS) != SHF_WRITE
            {
                continue;
            }
            required = required.saturating_add(section.size);
            if required > room {
                return Err("the changed local data exceeds the remaining patch segment capacity".into());
            }
        }
    }
    Ok(())
}

/// Say how much of each patch segment is used, for `--stats`.
pub fn report(stats: bool, state: &State) {
    use std::io::Write as _;
    if !stats {
        return;
    }
    let of = |area: bald_elf_replace_spans::cursor::Area| format!("{} of {}", area.used(), area.capacity());
    let (code, constants, data, relocated) = (of(state.code), of(state.rodata), of(state.data), of(state.relro));
    let _ = writeln!(
        std::io::stderr(),
        "bald: patch segments: code {code}, read-only {constants}, data {data}, relocated {relocated} bytes"
    );
}
