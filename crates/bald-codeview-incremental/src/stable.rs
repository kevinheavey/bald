//! Type records of a graph that kept its shape.
use anyhow::{Result, ensure};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_codeview_types::{FIRST, Index, Map, Space, pad_record, parse_record, records, u32_at};

/// Preserve the existing DFS/dedup order only when the input graph is unchanged.
/// Payloads may grow, but references must retain their positions and indices.
pub struct StableRecord {
    pub index: Index,
    pub old: Vec<u8>,
    pub new: Vec<u8>,
}
pub fn stable_graph_records(old: &[u8], new: &[u8], map: &Map) -> Result<Vec<StableRecord>> {
    if old.is_empty() && new.is_empty() {
        return Ok(Vec::new());
    }
    ensure!(u32_at(old, 0)? == 4 && u32_at(new, 0)? == 4, "unsupported incremental type signature");
    let shared = std::ptr::eq(old, new);
    let old = records(&old[4..])?;
    // Identical immutable input needs only one validated record-view table.
    let new =
        if shared { std::borrow::Cow::Borrowed(old.as_slice()) } else { std::borrow::Cow::Owned(records(&new[4..])?) };
    ensure!(old.len() == new.len() && old.len() == map.records.len(), "type graph size changed");
    let mut output = Vec::with_capacity(old.len());
    let (mut a, mut b) = (Vec::new(), Vec::new());
    for (i, (old, new)) in old.iter().zip(new.iter()).enumerate() {
        a.clear();
        b.clear();
        let ra = parse_record(old, &mut a)?;
        let rb = parse_record(new, &mut b)?;
        ensure!(ra.space == rb.space && a.len() == b.len(), "type graph shape changed");
        ensure!(map.records[i].space == ra.space, "type graph map namespace mismatch");
        for (a, b) in a.iter().zip(&b) {
            ensure!(
                a.at == b.at
                    && a.space == b.space
                    && (u32_at(old, a.at as usize)? == u32_at(new, b.at as usize)?
                        || (a.space == Space::Type
                            && u32_at(old, a.at as usize)? < FIRST
                            && u32_at(new, b.at as usize)? < FIRST)),
                "type graph edge changed"
            );
        }
        let remap_record = |record: &[u8]| -> Result<Vec<u8>> {
            let mut bytes = record.to_vec();
            for r in &a {
                let v = map.remap(u32_at(record, r.at as usize)?, r.space)?;
                Le::put_at::<u32>(&mut bytes, r.at as usize, v);
            }
            pad_record(&mut bytes);
            let len = u16::try_from(bytes.len() - 2)?;
            Le::put_at::<u16>(&mut bytes, 0, len);
            Ok(bytes)
        };
        output.push(StableRecord { index: map.records[i], old: remap_record(old)?, new: remap_record(new)? });
    }
    Ok(output)
}
