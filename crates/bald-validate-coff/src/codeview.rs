//! Clang 22 emits object and compiler identity even without -g. Accept
//! only the relocation-free C13 signature and one symbols subsection
//! containing S_OBJNAME (empty name) and S_COMPILE3, in that order.
pub(super) fn compiler_only(data: &[u8]) -> bool {
    let Some(records) = data.strip_prefix(&[4, 0, 0, 0, 0xf1, 0, 0, 0]) else { return false };
    let Some((size, symbols)) = records.split_first_chunk::<4>() else { return false };
    if u32::from_le_bytes(*size) as usize != symbols.len() || !symbols.len().is_multiple_of(4) {
        return false;
    }
    let Some(compile) = symbols.strip_prefix(&[10, 0, 1, 0x11, 0, 0, 0, 0, 0, 0, 0, 0]) else { return false };
    let Some((len, record)) = compile.split_first_chunk::<2>() else { return false };
    // Kind, language/flags, x64 machine, eight u16 version components.
    if usize::from(u16::from_le_bytes(*len)) != record.len()
        || !record.starts_with(&[0x3c, 0x11])
        || record.get(6..8) != Some(&[0xd0, 0])
    {
        return false;
    }
    let Some(version) = record.get(24..) else { return false };
    let Some(end) = version.iter().position(|&b| b == 0) else { return false };
    end != 0 && version.len() - end <= 4 && version[end..].iter().all(|&b| b == 0)
}
