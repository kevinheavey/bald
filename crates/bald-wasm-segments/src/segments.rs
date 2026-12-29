//! Output data grouping is independent of symbol addresses and input relocation
//! coordinates. Omitted zero-fill ranges still participate in runtime startup.
use anyhow::{Context, Result};
use bald_input_archive::display_name as member;
use bald_wasm_binary::binary::{Pointer, Reader, blob, section, uint};
use std::borrow::Cow;
use std::collections::BTreeMap;

pub fn name(input: &str, tls: bool, merge: bool) -> &str {
    if tls {
        return ".tdata";
    }
    if merge {
        for prefix in [".text", ".rodata", ".data", ".bss"] {
            if input.strip_prefix(prefix).is_some_and(|s| s.starts_with('.')) {
                return prefix;
            }
        }
    }
    input
}

/// Which input data segments are members of a COMDAT group.
pub fn comdat_data(objects: &[crate::object::Object]) -> Result<bald_ragged_table::RaggedTable<bool>> {
    let mut comdat_data = bald_ragged_table::RaggedTable::filled(objects.iter().map(|o| o.data.len()), false);
    for (oi, object) in objects.iter().enumerate() {
        for group in &object.comdats {
            for &(kind, index) in &group.entries {
                if kind == crate::object::ComdatKind::Data {
                    *comdat_data[oi].get_mut(index as usize).context("COMDAT data index out of range")? = true;
                }
            }
        }
    }
    Ok(comdat_data)
}

/// The output segment name of each input data segment. Under
/// `--emit-relocs` a COMDAT member keeps a segment of its own, since the
/// linking section lists each output segment in one COMDAT; wasm-ld merges
/// it, listing the merged segment in one COMDAT and losing the others
/// (LLD #134809).
pub struct Names {
    merge: bool,
    comdat: Option<bald_ragged_table::RaggedTable<bool>>,
}
impl Names {
    pub fn new(opts: &crate::Options, objects: &[crate::object::Object]) -> Result<Self> {
        let comdat =
            (opts.emit_relocs && opts.module.merge_data_segments && objects.iter().any(|o| !o.comdats.is_empty()))
                .then(|| comdat_data(objects))
                .transpose()?;
        Ok(Self { merge: opts.module.merge_data_segments, comdat })
    }

    pub fn get<'a>(&self, objects: &[crate::object::Object<'a>], (oi, di): (usize, usize)) -> &'a str {
        let merge = self.merge && !self.comdat.as_ref().is_some_and(|comdat| comdat[oi][di]);
        name(objects[oi].data_names[di], objects[oi].data[di].tls, merge)
    }
}

pub struct Output<'a> {
    pub name: String,
    pub runtime: crate::runtime::Segment,
    pub bytes: Cow<'a, [u8]>,
}

/// PIC combines stored active output segments under `.data` only when there
/// are several. Omitted BSS and separate cooperative TLS templates do not
/// contribute to the combined segment's name.
pub fn combined_name<'a>(segments: &'a [Output<'_>], separate_tls: bool) -> &'a str {
    let mut stored = segments.iter().filter(|s| s.runtime.index.is_some() && !(separate_tls && s.runtime.tls));
    match (stored.next(), stored.next()) {
        (Some(segment), None) => &segment.name,
        _ => ".data",
    }
}

/// Emit ordinary active/passive segments straight into the final module. Only
/// the small headers are visited twice; payloads are copied once, without a
/// section-sized staging allocation. `None` denotes a passive segment.
pub fn emit_data<'a>(
    output: &mut Vec<u8>,
    segments: impl Iterator<Item = (Option<u64>, &'a [u8])> + Clone,
    memory64: bool,
) -> Result<()> {
    let Some((header, size)) = data_header(segments.clone(), memory64)? else {
        return Ok(());
    };
    output.reserve(header.len() + size);
    write_data_parts(output, &header, segments, memory64)
}

/// Emit `count` segments of a movable module: the passive ones, one for all
/// that stays at a fixed distance from `__memory_base`, the global `base`,
/// and the TLS templates if threads copy them.
pub fn emit_movable<'a>(
    output: &mut Vec<u8>,
    count: u32,
    passive: impl Iterator<Item = &'a [u8]>,
    segments: &[Output<'_>],
    separate_tls: bool,
    base: u32,
) -> Result<()> {
    let mut contents = Vec::new();
    uint(&mut contents, count);
    for bytes in passive {
        contents.push(1);
        blob(&mut contents, bytes);
    }
    if let Some(bytes) = combined(segments, separate_tls)? {
        contents.extend_from_slice(&[0, 0x23]);
        uint(&mut contents, base);
        contents.push(0x0b);
        blob(&mut contents, &bytes);
    }
    if separate_tls {
        for segment in segments {
            if segment.runtime.tls && segment.runtime.index.is_some() {
                contents.push(1);
                blob(&mut contents, &segment.bytes);
            }
        }
    }
    section(output, 11, &contents);
    Ok(())
}

/// The bytes of all stored segments at their addresses, or nothing if none is
/// stored. Separate TLS templates are not among them.
fn combined(segments: &[Output<'_>], separate_tls: bool) -> Result<Option<Vec<u8>>> {
    let mut end = None;
    for segment in segments {
        if segment.runtime.index.is_some() && !(separate_tls && segment.runtime.tls) {
            let stop = segment.runtime.address + segment.bytes.len() as u64;
            end = Some(stop.max(end.unwrap_or(0)));
        }
    }
    let Some(end) = end else { return Ok(None) };
    let mut bytes = vec![0; usize::try_from(end)?];
    for segment in segments {
        if segment.runtime.index.is_some() && !(separate_tls && segment.runtime.tls) {
            let start = segment.runtime.address as usize;
            bytes[start..start + segment.bytes.len()].copy_from_slice(&segment.bytes);
        }
    }
    Ok(Some(bytes))
}

/// Write literal payloads without a section-sized allocation. The same planner
/// and encoder serve both the vector and temporary-file output paths.
pub fn write_data<'a>(
    output: &mut impl std::io::Write,
    segments: impl Iterator<Item = (Option<u64>, &'a [u8])> + Clone,
    memory64: bool,
) -> Result<()> {
    if let Some((header, _)) = data_header(segments.clone(), memory64)? {
        write_data_parts(output, &header, segments, memory64)?;
    }
    Ok(())
}

/// Replace `header` with one segment's flags, address and payload length.
fn segment_header(header: &mut Vec<u8>, address: Option<u64>, len: usize, memory64: bool) -> Result<()> {
    header.clear();
    uint(header, u32::from(address.is_none()));
    if let Some(address) = address {
        Pointer::checked(address, memory64)?.expression(header);
    }
    uint(header, len.try_into()?);
    Ok(())
}

fn data_header<'a>(
    segments: impl Iterator<Item = (Option<u64>, &'a [u8])>,
    memory64: bool,
) -> Result<Option<(Vec<u8>, usize)>> {
    let mut header = Vec::with_capacity(24);
    let mut count = 0u32;
    let mut size = 0usize;
    for (address, bytes) in segments {
        count = count.checked_add(1).context("too many data segments")?;
        segment_header(&mut header, address, bytes.len(), memory64)?;
        size = size
            .checked_add(header.len())
            .and_then(|n| n.checked_add(bytes.len()))
            .context("data section size overflow")?;
    }
    if count == 0 {
        return Ok(None);
    }
    header.clear();
    uint(&mut header, count);
    let size: u32 = size
        .checked_add(header.len())
        .context("data section size overflow")?
        .try_into()
        .context("data section exceeds 32-bit size")?;
    header.clear();
    header.push(11);
    uint(&mut header, size);
    uint(&mut header, count);
    Ok(Some((header, size as usize)))
}

fn write_data_parts<'a>(
    output: &mut impl std::io::Write,
    header: &[u8],
    segments: impl Iterator<Item = (Option<u64>, &'a [u8])>,
    memory64: bool,
) -> Result<()> {
    output.write_all(header)?;
    let mut header = Vec::with_capacity(24);
    for (address, bytes) in segments {
        segment_header(&mut header, address, bytes.len(), memory64)?;
        output.write_all(&header)?;
        output.write_all(bytes)?;
    }
    Ok(())
}

/// Address lookup retaining input-order precedence for overlapping ranges and
/// reverse-input-order precedence for end labels. Normal layouts are disjoint.
pub struct AddressIndex {
    ranges: Vec<(u64, u64, usize)>,
    ends: BTreeMap<u64, usize>,
    overlap: bool,
}
#[inline(always)]
fn containing(ranges: &[(u64, u64, usize)], overlap: bool, value: u64) -> Option<usize> {
    if overlap {
        return ranges
            .iter()
            .filter(|&&(start, end, _)| start <= value && value < end)
            .map(|&(_, _, index)| index)
            .min();
    }
    let pos = ranges.partition_point(|&(start, _, _)| start <= value);
    pos.checked_sub(1).and_then(|pos| {
        let (_, end, index) = ranges[pos];
        (value < end).then_some(index)
    })
}

impl AddressIndex {
    pub fn new(segments: &[Output]) -> Self {
        let mut ranges = Vec::new();
        let mut ends = BTreeMap::new();
        for (index, segment) in segments.iter().enumerate() {
            let start = segment.runtime.address;
            let end = start.checked_add(u64::from(segment.runtime.size)).expect("segment address overflow");
            ends.insert(end, index);
            if end > start {
                ranges.push((start, end, index));
            }
        }
        ranges.sort_unstable();
        let mut max_end = 0;
        let mut overlap = false;
        for &(start, end, _) in &ranges {
            overlap |= start < max_end;
            max_end = max_end.max(end);
        }
        Self { ranges, ends, overlap }
    }
    pub fn containing(&self, value: u64) -> Option<usize> {
        containing(&self.ranges, self.overlap, value)
    }
    pub fn containing_or_end(&self, value: u64) -> Option<usize> {
        self.containing(value).or_else(|| self.ends.get(&value).copied())
    }
}

pub struct PartialGroup {
    pub passive: bool,
    pub name: String,
    pub align: u32,
    pub flags: u32,
    pub size: usize,
    pub inputs: Vec<(usize, usize)>,
}
pub struct Partial {
    pub groups: Vec<PartialGroup>,
    pub ids: crate::values::IndexedValues<u32>,
    pub offsets: crate::values::IndexedValues<usize>,
}
impl Partial {
    pub fn layout(opts: &crate::Options, objects: &[crate::object::Object], data: &[(usize, usize)]) -> Result<Self> {
        let mut out = Self {
            groups: vec![],
            ids: crate::values::IndexedValues::new(objects.iter().map(|o| o.data.len())),
            offsets: crate::values::IndexedValues::new(objects.iter().map(|o| o.data.len())),
        };
        let mut groups = hashbrown::HashMap::new();
        let comdat_data = comdat_data(objects)?;
        for &key @ (oi, di) in data {
            let o = &objects[oi];
            let d = &o.data[di];
            let name = name(o.data_names[di], d.tls, opts.module.merge_data_segments);
            let strings = o.data_strings[di];
            let comdat = comdat_data[oi][di] || o.runtime_data(di);
            let group = if !comdat { groups.get(&(name, strings)).copied() } else { None };
            let index = group.unwrap_or_else(|| {
                let index = out.groups.len();
                if !comdat {
                    groups.insert((name, strings), index);
                }
                out.groups.push(PartialGroup {
                    passive: o.runtime_data(di),
                    name: name.into(),
                    align: 0,
                    flags: 0,
                    size: 0,
                    inputs: vec![],
                });
                index
            });
            let group = &mut out.groups[index];
            let align = 1u64.checked_shl(d.alignment()).context("partial data alignment overflow")?;
            let start = bald_arithmetic::checked_align_up_pow2(group.size as u64, align)
                .context("partial data layout overflow")?;
            group.size = usize::try_from(start)?.checked_add(d.bytes.len()).context("partial data size overflow")?;
            group.align = group.align.max(d.alignment());
            group.flags |= u32::from(strings) | (u32::from(d.tls) << 1) | (u32::from(d.retain) << 2);
            group.inputs.push(key);
            out.ids.insert(key, index.try_into()?);
            out.offsets.insert(key, start.try_into()?);
        }
        Ok(out)
    }
}

impl Partial {
    /// Each output segment's address, each input segment's address and the
    /// end of the data: like wasm-ld, a relocatable link still places its
    /// segments in memory, in order and aligned, so the addresses that code,
    /// data, DWARF and symbol values hold agree with one another.
    pub fn addresses(
        &self,
        objects: &[crate::object::Object],
    ) -> Result<(Vec<u64>, crate::values::IndexedValues<u64>, u64)> {
        let mut end = 0u64;
        let mut bases = Vec::with_capacity(self.groups.len());
        let mut inputs = crate::values::IndexedValues::new(objects.iter().map(|o| o.data.len()));
        for group in &self.groups {
            let start = 1u64
                .checked_shl(group.align)
                .and_then(|align| bald_arithmetic::checked_align_up_pow2(end, align))
                .context("partial data layout overflow")?;
            end = (start.checked_add(group.size as u64)).context("partial data layout overflow")?;
            bases.push(start);
            for &key in &group.inputs {
                inputs.insert(key, start + self.offsets[&key] as u64);
            }
        }
        Ok((bases, inputs, end))
    }
}

/// [`rewrite_code`] over function `ci`'s own, uncompressed body. Retained
/// DWARF addresses that body's bytes, so while it is kept the rewrite must
/// not change the body's size.
pub fn rewrite_code_keeping_dwarf<'b>(
    object: &crate::object::Object<'b>,
    ci: usize,
    retained_dwarf: bool,
    data_index: impl FnMut(usize) -> u32,
    element_index: impl FnMut(usize) -> u32,
) -> Result<(Cow<'b, [u8]>, crate::compress::Location)> {
    let original = object.code[ci].bytes;
    let (body, location) = rewrite_code::<false>(object, ci, original, data_index, element_index)?;
    anyhow::ensure!(
        body.len() == original.len() || !retained_dwarf,
        "{}: function {}: segment index growth ({} -> {} bytes) with retained DWARF is unsupported; use --strip-debug",
        member(&object.name),
        object.imports.len() + ci,
        original.len(),
        body.len(),
    );
    Ok((body, location))
}

/// Rewrite segment indices in their original coordinates. Accept every valid
/// ULEB width; preserve padding when possible and track growth when necessary.
pub fn rewrite_code<'b, const COMPRESS: bool>(
    object: &crate::object::Object<'_>,
    ci: usize,
    bytes: &'b [u8],
    mut data_index: impl FnMut(usize) -> u32,
    mut element_index: impl FnMut(usize) -> u32,
) -> Result<(Cow<'b, [u8]>, crate::compress::Location)> {
    try_rewrite_code::<COMPRESS>(object, ci, bytes, |index| {
        Ok(match index {
            SegmentIndex::Data(i) => data_index(i),
            SegmentIndex::Element(i) => element_index(i),
        })
    })
}

#[derive(Clone, Copy)]
pub enum SegmentIndex {
    Data(usize),
    Element(usize),
}

/// A replayed plan can lack bindings for newly referenced segments.
pub fn try_rewrite_code<'b, const COMPRESS: bool>(
    object: &crate::object::Object<'_>,
    ci: usize,
    bytes: &'b [u8],
    mut resolve: impl FnMut(SegmentIndex) -> Result<u32>,
) -> Result<(Cow<'b, [u8]>, crate::compress::Location)> {
    let compress = COMPRESS;
    let mut edits = vec![];
    for (refs, element) in [(object.code_data_refs.get(ci), false), (object.code_element_refs.get(ci), true)] {
        for &(offset, index) in refs.into_iter().flatten() {
            let index = resolve(if element { SegmentIndex::Element(index) } else { SegmentIndex::Data(index) })?;
            let mut reader = Reader::new(bytes.get(offset..).context("invalid segment reference offset")?);
            reader.u32()?;
            let width = reader.pos;
            let mut encoded = vec![];
            uint(&mut encoded, index);
            if encoded.len() < width {
                *encoded.last_mut().unwrap() |= 0x80;
                encoded.resize(width - 1, 0x80);
                encoded.push(0);
            }
            edits.push((offset, offset + width, encoded));
        }
    }
    if edits.is_empty() && !compress {
        return Ok((Cow::Borrowed(bytes), crate::compress::Location::default()));
    }
    let (bytes, location) = crate::compress::rewrite(bytes, object.relocs(&object.code[ci]), edits, compress)?;
    Ok((bytes.into(), location))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn direct_data_matches_buffered_encoding() {
        use bald_wasm_binary::binary::{blob, section};
        let payloads: Vec<_> = [0, 1, 127, 128, 16383, 16384].into_iter().map(|len| vec![0x5a; len]).collect();
        for memory64 in [false, true] {
            let addresses = [0, 63, 64, 8191, 8192, u32::MAX as u64, if memory64 { u64::MAX } else { 1024 }];
            for count in [0, 1, 2, 127, 128] {
                for all_passive in [false, true] {
                    let segments: Vec<_> = (0..count)
                        .map(|i| {
                            (
                                (!all_passive && i % 3 != 1).then_some(addresses[i % addresses.len()]),
                                payloads[i % payloads.len()].as_slice(),
                            )
                        })
                        .collect();
                    let mut expected = b"existing module prefix".to_vec();
                    if count != 0 {
                        let mut payload = Vec::new();
                        uint(&mut payload, count as u32);
                        for &(address, bytes) in &segments {
                            uint(&mut payload, u32::from(address.is_none()));
                            if let Some(address) = address {
                                Pointer::checked(address, memory64).unwrap().expression(&mut payload);
                            }
                            blob(&mut payload, bytes);
                        }
                        section(&mut expected, 11, &payload);
                    }
                    let mut actual = b"existing module prefix".to_vec();
                    emit_data(&mut actual, segments.iter().copied(), memory64).unwrap();
                    let mut streamed = b"existing module prefix".to_vec();
                    write_data(&mut streamed, segments.iter().copied(), memory64).unwrap();
                    assert_eq!(streamed, expected);
                    assert_eq!(actual, expected);
                }
            }
        }
    }

    #[test]
    fn indexed_addresses_match_linear_boundary_rules() {
        for seed in 0..64u64 {
            let segments: Vec<_> = (0..12)
                .map(|i| Output {
                    name: format!("s{i}"),
                    bytes: vec![].into(),
                    runtime: crate::runtime::Segment {
                        address: (seed * (i + 1) + i * 7) % 48,
                        size: ((seed + i * 3) % 9) as u32,
                        tls: false,
                        index: (i % 3 != 0).then_some(i as u32),
                    },
                })
                .collect();
            let index = AddressIndex::new(&segments);
            for value in 0..64 {
                let containing = segments
                    .iter()
                    .position(|s| value >= s.runtime.address && value < s.runtime.address + u64::from(s.runtime.size));
                let end = segments.iter().rposition(|s| value == s.runtime.address + u64::from(s.runtime.size));
                assert_eq!(index.containing(value), containing);
                assert_eq!(index.containing_or_end(value), containing.or(end));
            }
        }
        let index = AddressIndex::new(&[]);
        assert_eq!(index.containing_or_end(0), None);
    }
}

#[cfg(test)]
mod end_insert;
