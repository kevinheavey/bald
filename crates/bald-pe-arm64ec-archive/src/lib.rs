//! An ARM64EC link reads a library's `/<ECSYMBOLS>/` index, the names of its
//! ARM64EC (and x64) members, instead of its regular one, as lld-link does:
//! a name only the native ARM64 members define stays undefined in the EC
//! namespace. [`ec_view`] rewrites such a library so that its one symbol
//! index is the EC one, and every reader of the regular index sees it.

/// The bytes a link for `machine` reads of input `data`: in an ARM64EC link,
/// a library's [`ec_view`], kept by `retain`; otherwise `data` itself.
#[inline]
pub fn for_link<'a>(machine: Option<u16>, data: &'a [u8], retain: impl FnOnce(Vec<u8>) -> &'a [u8]) -> &'a [u8] {
    if machine != Some(bald_coff_types::IMAGE_FILE_MACHINE_ARM64EC) {
        return data;
    }
    ec_view(data).map_or(data, retain)
}

/// `data` with its linker members replaced by one first linker member that
/// lists `/<ECSYMBOLS>/`'s names, in its (name) order, or `None` when `data`
/// is not a COFF library with an EC index. Members keep their bytes and
/// relative places; the index's offsets move with them.
pub fn ec_view(data: &[u8]) -> Option<Vec<u8>> {
    let magic = data.get(..8)?;
    if magic != bald_ar::ARCHIVE_MAGIC && magic != bald_ar::THIN_MAGIC {
        return None;
    }
    let (mut offset, mut linker_members, mut second, mut ec) = (8, 0, None, None);
    // The leading members: two linker members, long names, the EC index.
    let mut long_names = &[][..];
    let rest = loop {
        let Ok(header) = bald_ar::Header::at(data, offset) else { break offset };
        let name = header.name_field().trim_ascii_end();
        let size = bald_ar::decimal_field(header.size_field())?;
        let body = bald_ar::member_body(data, header.body_start(), size)?;
        let next = bald_ar::next_member(header.body_start(), size)?;
        match name {
            b"/" if linker_members == 0 => linker_members = 1,
            b"/" if linker_members == 1 => (linker_members, second) = (2, Some(body)),
            b"/<ECSYMBOLS>/" => ec = Some(body),
            // Kept, with its header, ahead of the members.
            b"//" => long_names = data.get(offset..next.min(data.len()))?,
            _ => break offset,
        }
        offset = next;
    };
    let (members, ec) = (second_linker_offsets(second?)?, ec?);
    let count = usize::try_from(bald_binary_read::read_u32_le(ec, 0)?).ok()?;
    let end = bald_binary_read::array_end(ec, 4, count, 2)?;
    let mut names = &ec[end..];
    let mut index = Vec::with_capacity(count);
    for &member in ec[4..end].as_chunks::<2>().0 {
        let member = u16::from_le_bytes(member);
        let length = names.iter().position(|&byte| byte == 0)?;
        index.push((&names[..length], *members.get(usize::from(member).checked_sub(1)?)?));
        names = &names[length + 1..];
    }
    let mut body = Vec::new();
    body.extend_from_slice(&u32::try_from(count).ok()?.to_be_bytes());
    let offsets_at = body.len();
    body.resize(offsets_at + 4 * count, 0);
    for (name, _) in &index {
        body.extend_from_slice(name);
        body.push(0);
    }
    let prefix = 8 + 60 + bald_ar::align2(body.len())? + bald_ar::align2(long_names.len())?;
    for (at, &(_, member)) in index.iter().enumerate() {
        let moved = u32::try_from((member as usize).checked_sub(rest)?.checked_add(prefix)?).ok()?;
        body[offsets_at + 4 * at..offsets_at + 4 * at + 4].copy_from_slice(&moved.to_be_bytes());
    }
    let mut out = Vec::with_capacity(prefix + data.len() - rest);
    out.extend_from_slice(magic);
    out.extend_from_slice(format!("{:<16}{:<12}{:<6}{:<6}{:<8}{:<10}`\n", "/", 0, 0, 0, 0, body.len()).as_bytes());
    for bytes in [&body[..], long_names] {
        out.extend_from_slice(bytes);
        if bytes.len() % 2 == 1 {
            out.push(b'\n');
        }
    }
    out.extend_from_slice(&data[rest..]);
    Some(out)
}

/// The second linker member's member offsets (little-endian, unlike the
/// first member's).
fn second_linker_offsets(body: &[u8]) -> Option<Vec<u32>> {
    let count = usize::try_from(bald_binary_read::read_u32_le(body, 0)?).ok()?;
    let offsets = &body[4..bald_binary_read::array_end(body, 4, count, 4)?];
    Some(offsets.as_chunks::<4>().0.iter().map(|word| u32::from_le_bytes(*word)).collect())
}
