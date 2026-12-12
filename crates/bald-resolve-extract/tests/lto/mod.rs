use bald_input_types::{GsymMeta, LazySym, LtoUnit};

/// Test inputs named `archive(member)` model lazy archive members.
pub fn unit<'a>(
    name: &'a str,
    data: &'a [u8],
    syms: &'a [LazySym<'a>],
    meta: &'a [GsymMeta],
    rank: u32,
) -> LtoUnit<'a> {
    let archive = name.find('(');
    LtoUnit {
        read_until: 0,
        has_object_only: false,
        grouped: false.into(),
        name,
        archive_name_len: archive.unwrap_or(0) as u32,
        archive_offset: None,
        rank,
        data,
        syms: Some(syms),
        meta,
        lazy: archive.is_some(),
    }
}
