//! Apply the native CTF merger to full-link input storage.
use anyhow::Result;
use bald_input_load::InputContext;
use bald_input_types::FileRef;

pub fn merge<'link>(context: &InputContext<'link>, files: &mut [FileRef<'link>]) -> Result<()> {
    if !files.iter().any(|file| file.name_flags.ctf()) {
        return Ok(());
    }
    let Some(merged) = bald_elf_ctf::merged(files, context.cache_recorder().is_enabled())? else {
        let _ = bald_elf_ctf::relink::record(context, files, &[], None);
        return Ok(());
    };
    let _ = bald_elf_ctf::relink::record(context, files, &merged.sections, merged.labels.as_deref());
    let storage = context.storage();
    let bytes = storage.with_arena(|arena| arena.copy_slice(&merged.bytes));
    for (index, &(fi, si)) in merged.sections.iter().enumerate() {
        let mut object = (*files[fi]).clone();
        let mut headers = object.sections.to_vec();
        let replacement: &'link [u8] = if index == 0 { bytes } else { &[] };
        object.copied_bytes = object.copied_bytes.saturating_sub(headers[si].sh_size) + replacement.len() as u64;
        headers[si].sh_size = replacement.len() as u64;
        object.sections = storage.retain(headers);
        super::override_sections(storage, &mut object, [(si, (replacement, 1))]);
        files[fi] = storage.retain_no_drop(object);
    }
    Ok(())
}
