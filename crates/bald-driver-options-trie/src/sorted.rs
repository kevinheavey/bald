//! Binary search over the compact, sorted native and GNU PE name tables.
//! The bit records one-dash eligibility for native names, arity for PE.
pub type Row = (u16, u8, bool);

#[inline]
pub fn name(names: &str, (start, len, _): Row) -> &str {
    let tail = names.split_at(usize::from(start)).1;
    tail.split_at(usize::from(len)).0
}

/// Return the matched bit or the insertion point for prefix lookup.
#[inline]
pub fn find(names: &str, rows: &[Row], key: &str) -> Result<bool, usize> {
    let at = rows.binary_search_by(|&row| name(names, row).cmp(key))?;
    Ok(rows[at].2)
}
