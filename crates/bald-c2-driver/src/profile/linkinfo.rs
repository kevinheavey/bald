//! LINK reads /pogo/linkinfo before it merges counts, even for an explicit
//! /USEPROFILE link. C2 writes only its compiler streams during training.
use anyhow::{Context, Result, ensure};
use bald_par::Par;
use bald_pdb_msf::msf::{PagePatch, Reader};
use bald_pdb_type_server::type_server::read_named_streams;

const NAME: &str = "/pogo/linkinfo";

pub(super) fn plan<'a>(
    par: &Par,
    reader: &Reader<'_>,
    command_line: &'a [&'a str],
    inputs: impl IntoIterator<Item = &'a str>,
) -> Result<Option<(PagePatch, usize)>> {
    let record = bald_msvc_profile::link_info(command_line, inputs).map_err(anyhow::Error::msg)?;
    let info = reader.stream(par, 1)?.context("missing PGD named-stream map")?;
    let mut rest = info.as_slice();
    let mut names = Vec::new();
    let mut existing = None;
    for entry in read_named_streams(&mut rest)? {
        let (key, index) = entry?;
        ensure!((index as usize) < reader.stream_count(), "invalid PGD named stream");
        if key == NAME.as_bytes() {
            ensure!(existing.replace(index).is_none(), "duplicate PGD linkinfo stream");
        } else {
            names.push((std::str::from_utf8(key)?.to_owned(), index));
        }
    }
    if let Some(index) = existing {
        ensure!(
            !matches!(index, 0 | 1 | 6 | 9 | 12) && !names.iter().any(|(_, i)| *i == index),
            "invalid PGD linkinfo stream"
        );
        let index = index as usize;
        if reader.stream(par, index)?.as_deref() == Some(&record) {
            return Ok(None);
        }
        return reader.grow_streams(par, &[(0, Vec::new()), (index, record)].into(), None);
    }
    let index = reader.stream_count();
    names.push((NAME.to_owned(), u32::try_from(index)?));
    // Preserve the original version, signature, age, GUID and feature words.
    let mut updated = bald_pdb_model::info_stream([0; 16], &names)?;
    updated[..28].copy_from_slice(&info[..28]);
    updated.truncate(updated.len() - 8);
    updated.extend_from_slice(rest);
    // MSF stream zero is the previous directory. Its pages must be
    // free when Microsoft opens the database for writing. Discard the
    // obsolete directory so the new allocation map releases those pages.
    let changes = [(0, Vec::new()), (1, updated), (index, record)].into();
    reader.grow_streams(par, &changes, None)
}

pub(super) fn check<'a>(
    file: &bald_file_ranges::FileRanges,
    reader: &Reader<'_, bald_file_ranges::FileRanges>,
    args: &[&str],
    inputs: impl IntoIterator<Item = &'a str>,
) -> Result<()> {
    use bald_file_ranges::Ranges;
    use bald_pdb_type_server::type_server::named_stream;
    let stream = |index| -> Result<Vec<u8>> {
        let mut bytes = Vec::new();
        for (offset, len) in reader.stream_runs(index).context("missing MSVC profile metadata")? {
            ensure!(len <= (16 << 20) - bytes.len(), "oversized MSVC profile metadata");
            bytes.extend_from_slice(&file.range(offset, len).context("truncated MSVC profile metadata")?);
        }
        Ok(bytes)
    };
    // Older Bald databases lack the optional LINK record.
    if let Some(index) = named_stream(&stream(1)?, NAME.as_bytes())? {
        bald_msvc_profile::validate_link_info(&stream(index)?, args, inputs).map_err(anyhow::Error::msg)?;
    }
    Ok(())
}
