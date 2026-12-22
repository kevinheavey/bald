use anyhow::{Context as _, Result, ensure};
use bald_file_ranges::Ranges as _;
use bald_input_load::InputContext;

pub fn prepare(context: &InputContext<'_>, renamed: &[(String, String)]) -> Result<()> {
    bald_elf_ctf::relink::invalidate_labels(context)?;
    match bald_elf_ctf::relink::renamed_source(context, renamed) {
        Ok(Some(active)) => ensure!(!active, "renamed CTF source needs dictionary regeneration"),
        Ok(None) => ensure!(!output_has_ctf(context)?, "missing CTF rename provenance"),
        Err(error) => return Err(error),
    }
    Ok(())
}

fn output_has_ctf(context: &InputContext<'_>) -> Result<bool> {
    // The file closes before the executable's write lease is acquired.
    let image = bald_file_ranges::FileRanges::open(context.cache_read().output_path().context("missing CTF output")?)?;
    let (header, sections) = bald_elf_image_headers::section_table_in(&image)?;
    let names = bald_elf_image_headers::section_names(&image, &header, &sections)?;
    // Neighbouring sections share a read: some outputs hold many small ones.
    let (mut window_at, mut window) = (0, std::borrow::Cow::Borrowed(&[][..]));
    for section in sections {
        let tail = names.get(section.sh_name as usize..).context("invalid CTF section name")?;
        let end = tail.iter().position(|&byte| byte == 0).context("unterminated CTF section name")?;
        if section.sh_size == 0 || section.sh_type == bald_elf_types::SHT_NOBITS {
            continue;
        }
        // A script may rename the dictionary's output section. Native CTF
        // retains its wire magic; a compressed section is ambiguous without
        // provenance, so conservatively refresh it as well.
        if &tail[..end] == b".ctf" || section.sh_flags & bald_elf_types::SHF_COMPRESSED != 0 {
            return Ok(true);
        }
        let start = usize::try_from(section.sh_offset)?;
        let end = start.checked_add(8).context("CTF prefix overflow")?;
        if end > image.size() {
            continue;
        }
        if start < window_at || end > window_at + window.len() {
            window = image.range(start, (image.size() - start).min(4096)).context("unreadable CTF prefix")?;
            window_at = start;
        }
        if window.get(start - window_at..end - window_at).is_some_and(|bytes| {
            matches!(&bytes[..2], [0xf2, 0xdf] | [0xdf, 0xf2])
                || bytes == 0x8b47_f2a4_d762_3eebu64.to_le_bytes()
                || bytes == 0x8b47_f2a4_d762_3eebu64.to_be_bytes()
        }) {
            return Ok(true);
        }
    }
    Ok(false)
}
