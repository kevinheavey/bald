use bald_pe_incr_image::image;
use bald_pe_incr_state::state::State;
use bald_pe_incr_tables::headers::{DIRECTORY_EXCEPTION, Headers};
use bald_pe_incr_tables::tables;

fn put32(image: &mut image::Image<'_>, at: usize, value: u32) -> Result<(), String> {
    image.write(at, &value.to_le_bytes())
}

/// Replace the changed objects' records in the sorted exception table.
pub fn rewrite(
    state: &mut State,
    headers: &Headers,
    image: &mut image::Image<'_>,
    removed: &[(u64, u64)],
    added: &[u8],
) -> Result<(), String> {
    let Some((out, used)) = state.pdata else {
        return if added.is_empty() { Ok(()) } else { Err("the image has no exception table".into()) };
    };
    let o = &state.outputs[out as usize];
    let start = o.file_off as usize;
    let old = image.read(start, used as usize).ok_or("the exception table is outside the image")?;
    let table =
        tables::rebuild_pdata(&old, state.pdata_record(), removed, added).ok_or("the exception table is malformed")?;
    let capacity = if o.reserve.1 == 0 { o.size } else { o.reserve.1 };
    if table.len() as u64 > capacity {
        return Err("the exception table's reserve is full".into());
    }
    let (used_len, capacity) = (used as usize, capacity as usize);
    let width = state.pdata_record().width();
    // A GNU-style link repeats the last record over the reserve.
    let repeated = used_len >= width
        && capacity >= used_len + width
        && image.read(start + used_len, width).is_some_and(|next| next[..] == old[used_len - width..]);
    image.write(start, &table)?;
    if let Some(last) = table.len().checked_sub(width).map(|at| &table[at..]).filter(|_| repeated) {
        let same = last == &old[used_len - width..];
        let end = if same { used_len } else { capacity };
        if table.len() < end {
            image.write(start + table.len(), &last.repeat((end - table.len()) / width))?;
        }
    } else if table.len() < used_len {
        image.fill(start + table.len(), used_len - table.len(), 0)?;
    }
    let at = headers.directory_at(DIRECTORY_EXCEPTION);
    put32(image, at, if table.is_empty() { 0 } else { o.rva as u32 })?;
    put32(image, at + 4, table.len() as u32)?;
    state.pdata = Some((out, table.len() as u64));
    Ok(())
}
