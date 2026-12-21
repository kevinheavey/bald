//! `--oformat ihex` and `--oformat srec`: the loadable image as Intel HEX or
//! Motorola S-records, written as binutils writes them. BFD gets one write
//! per input section and per run of padding between them, and starts a new
//! run of records at each, so the records here break at the same places:
//! for a link ld can make the same way, the files are byte for byte ld's.

use anyhow::{Context, Result, bail};
use bald_elf_types::SHF_ALLOC;
use bald_error::implementation::integer_context as int_context;
use bald_input_types::FileRef;
use bald_layout_merge_types::OutputSection;
use bald_layout_placement::Placement;
use bald_layout_script_types::ScriptWrite;
use std::path::Path;

/// One write: a load address and the staged ELF's bytes for it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Piece {
    pub lma: u64,
    pub offset: u64,
    pub size: u64,
}

fn pieces_with_writes(
    files: &[FileRef<'_>],
    outsecs: &[OutputSection],
    placements: &[&mut [Placement]],
    writes: &[ScriptWrite],
) -> Vec<Piece> {
    let mut spans: Vec<Vec<(u64, u64)>> = vec![Vec::new(); outsecs.len()];
    for (file, file_placements) in files.iter().zip(placements) {
        for (index, placement) in file_placements.iter().enumerate() {
            let Some(output) = placement.out_sec.output_section() else {
                continue;
            };
            let size = file.sections.get(index).map_or(0, |section| section.sh_size);
            if size > 0 {
                spans[output.index()].push((placement.offset, size));
            }
        }
    }
    for write in writes {
        if write.len > 0 {
            spans[write.out_sec.index()].push((write.offset, write.len));
        }
    }
    let mut pieces = Vec::new();
    for (section, mut spans) in outsecs.iter().zip(spans) {
        if section.flags & SHF_ALLOC == 0 || section.is_nobits() || section.size == 0 || section.inputs.binary_only() {
            continue;
        }
        spans.sort_unstable();
        let mut piece = |start: u64, end: u64| {
            pieces.push(Piece {
                lma: (section.lma + start).get(),
                offset: (section.offset + start).get(),
                size: end - start,
            })
        };
        let mut cursor = 0;
        for (start, size) in spans {
            let end = (start + size).min(section.size);
            if start > cursor {
                piece(cursor, start);
            }
            if end > cursor.max(start) {
                piece(cursor.max(start), end);
                cursor = end;
            }
        }
        if cursor < section.size {
            piece(cursor, section.size);
        }
    }
    pieces.sort_by_key(|piece| piece.lma);
    pieces
}

const DIGITS: &[u8; 16] = b"0123456789ABCDEF";

fn hex(out: &mut [u8], byte: u8) {
    out.copy_from_slice(&[DIGITS[usize::from(byte >> 4)], DIGITS[usize::from(byte & 15)]]);
}

fn append_record(out: &mut Vec<u8>, record: &[u8]) {
    if out.capacity() - out.len() < record.len() {
        // Keep the power-of-two capacities of byte-at-a-time growth, without
        // visiting every intermediate capacity while appending a record.
        let capacity = (out.len() + record.len()).next_power_of_two();
        out.reserve(capacity - out.len());
    }
    out.extend_from_slice(record);
}

fn ihex_record<const KIND: u8>(out: &mut Vec<u8>, address: u16, data: &[u8]) {
    // Four header bytes, at most sixteen data bytes, and a checksum.
    let mut record = [0u8; 45];
    record[0] = b':';
    let [high, low] = address.to_be_bytes();
    let fields = [data.len() as u8, high, low, KIND];
    let mut sum = 0u8;
    for (digits, byte) in record[1..9].as_chunks_mut::<2>().0.iter_mut().zip(fields) {
        hex(digits, byte);
        sum = sum.wrapping_add(byte);
    }
    let end = 9 + 2 * data.len();
    for (digits, &byte) in record[9..end].as_chunks_mut::<2>().0.iter_mut().zip(data) {
        hex(digits, byte);
        sum = sum.wrapping_add(byte);
    }
    hex(&mut record[end..end + 2], sum.wrapping_neg());
    record[end + 2..end + 4].copy_from_slice(b"\r\n");
    append_record(out, &record[..end + 4]);
}

/// Intel HEX, as BFD's `ihex_write_object_contents` writes it: 16-byte
/// records, an extended segment address below 1 MiB and an extended linear
/// address above, records never crossing 64 KiB, and the entry point.
pub fn ihex(elf: &[u8], pieces: &[Piece], entry: u64) -> Result<Vec<u8>> {
    let mut out = Vec::new();
    ihex_runs(elf, pieces, |run| run.append(&mut out))?;
    ihex_end(&mut out, entry);
    Ok(out)
}

// Resolve the stateful segment and linear address transitions in order.
// Each resulting run starts a new piece or 64 KiB address window.
fn ihex_runs<'a>(elf: &'a [u8], pieces: &[Piece], mut add: impl FnMut(Run<'a>)) -> Result<()> {
    let (mut segment_base, mut linear_base) = (0u64, 0u64);
    for piece in pieces {
        let mut data = bytes(elf, piece)?;
        let mut address = piece.lma;
        while !data.is_empty() {
            if address < segment_base
                || address - segment_base < linear_base
                || address - segment_base - linear_base > 0xffff
            {
                if linear_base == 0 && address <= 0xf_ffff {
                    segment_base = address & 0xf_0000;
                    add(Run::Segment((segment_base >> 4) as u16));
                } else {
                    if segment_base != 0 {
                        add(Run::Segment(0));
                        segment_base = 0;
                    }
                    linear_base = address & 0xffff_0000;
                    if address > linear_base + 0xffff || address > u64::from(u32::MAX) {
                        bail!("address {address:#x} out of range for Intel Hex file");
                    }
                    add(Run::Linear((linear_base >> 16) as u16));
                }
            }
            let at = (address - linear_base - segment_base) as usize;
            let now = data.len().min(0x1_0000 - at);
            add(Run::Ihex(at as u16, &data[..now]));
            address += now as u64;
            data = &data[now..];
        }
    }
    Ok(())
}

fn ihex_end(out: &mut Vec<u8>, entry: u64) {
    if entry != 0 {
        if entry <= 0xf_ffff {
            let segment = ((entry & 0xf_0000) >> 12) as u8;
            ihex_record::<3>(out, 0, &[segment, 0, (entry >> 8) as u8, entry as u8]);
        } else {
            ihex_record::<5>(out, 0, &(entry as u32).to_be_bytes());
        }
    }
    ihex_record::<1>(out, 0, &[]);
}

fn srec_record(out: &mut Vec<u8>, kind: u8, address: u64, data: &[u8]) {
    // The S0 filename is capped at forty bytes; data records carry sixteen.
    let mut record = [0u8; 96];
    record[0] = b'S';
    record[1] = b'0' + kind;
    let address_bytes = match kind {
        3 | 7 => 4,
        2 | 8 => 3,
        _ => 2,
    };
    let count = (address_bytes + data.len() + 1) as u8;
    hex(&mut record[2..4], count);
    let mut sum = count;
    let mut end = 4;
    for shift in (0..address_bytes).rev() {
        let byte = (address >> (shift * 8)) as u8;
        hex(&mut record[end..end + 2], byte);
        end += 2;
        sum = sum.wrapping_add(byte);
    }
    for &byte in data {
        hex(&mut record[end..end + 2], byte);
        end += 2;
        sum = sum.wrapping_add(byte);
    }
    hex(&mut record[end..end + 2], !sum);
    record[end + 2..end + 4].copy_from_slice(b"\r\n");
    append_record(out, &record[..end + 4]);
}

/// Motorola S-records, as BFD's `srec_write_object_contents` writes them:
/// an S0 header naming the file, 16-byte data records of the narrowest
/// address width every piece fits (S1, S2 or S3), and the matching
/// terminator carrying the entry point.
pub fn srec(elf: &[u8], pieces: &[Piece], entry: u64, name: &str) -> Result<Vec<u8>> {
    let mut out = Vec::new();
    append_srec(&mut out, elf, pieces, entry, name)?;
    Ok(out)
}

fn append_srec(out: &mut Vec<u8>, elf: &[u8], pieces: &[Piece], entry: u64, name: &str) -> Result<()> {
    let kind = srec_start(out, pieces, name);
    srec_runs(elf, pieces, kind, |run| run.append(out))?;
    srec_record(out, 10 - kind, entry, &[]);
    Ok(())
}

fn srec_start(out: &mut Vec<u8>, pieces: &[Piece], name: &str) -> u8 {
    let kind = pieces
        .iter()
        .map(|piece| match piece.lma + piece.size - 1 {
            0..=0xffff => 1,
            0x1_0000..=0xff_ffff => 2,
            _ => 3,
        })
        .max()
        .unwrap_or(1);
    let name = name.as_bytes();
    srec_record(out, 0, 0, &name[..name.len().min(40)]);
    kind
}

fn srec_runs<'a>(elf: &'a [u8], pieces: &[Piece], kind: u8, mut add: impl FnMut(Run<'a>)) -> Result<()> {
    for piece in pieces {
        let data = bytes(elf, piece)?;
        // Split large pieces only on complete 16-byte record boundaries.
        for (i, chunk) in data.chunks(64 << 10).enumerate() {
            add(Run::Srec(kind, piece.lma + (i as u64) * (64 << 10), chunk));
        }
    }
    Ok(())
}

#[derive(Clone, Copy)]
enum Run<'a> {
    Segment(u16),
    Linear(u16),
    Ihex(u16, &'a [u8]),
    Srec(u8, u64, &'a [u8]),
}

impl Run<'_> {
    fn append(self, out: &mut Vec<u8>) {
        match self {
            Self::Segment(base) => ihex_record::<2>(out, 0, &base.to_be_bytes()),
            Self::Linear(base) => ihex_record::<4>(out, 0, &base.to_be_bytes()),
            Self::Ihex(address, data) => {
                for (i, chunk) in data.chunks(16).enumerate() {
                    ihex_record::<0>(out, address + (16 * i) as u16, chunk);
                }
            }
            Self::Srec(kind, address, data) => {
                for (i, chunk) in data.chunks(16).enumerate() {
                    srec_record(out, kind, address + i as u64 * 16, chunk);
                }
            }
        }
    }

    // Two digits per data byte plus the framing, address, checksum
    // and CRLF of each line. S1, S2 and S3 use 2, 3 and 4 address bytes.
    fn size(self) -> usize {
        match self {
            Self::Segment(_) | Self::Linear(_) => 17,
            Self::Ihex(_, data) => 13 * data.len().div_ceil(16) + 2 * data.len(),
            Self::Srec(kind, _, data) => (10 + 2 * usize::from(kind)) * data.len().div_ceil(16) + 2 * data.len(),
        }
    }
}

/// Render independently writable batches in final record order. S-record
/// output supplies its file name and a possibly empty symbolsrec prelude.
pub fn render_parts(
    par: &bald_par::Par,
    elf: &[u8],
    srec: Option<(&str, Vec<u8>)>,
    files: &[FileRef<'_>],
    outsecs: &[OutputSection],
    placements: &[&mut [Placement]],
    writes: &[ScriptWrite],
) -> Result<Vec<Vec<u8>>> {
    let pieces = pieces_with_writes(files, outsecs, placements, writes);
    parts(par, elf, &pieces, entry(elf), srec)
}

fn parts<'a>(
    par: &bald_par::Par,
    elf: &'a [u8],
    pieces: &[Piece],
    entry: u64,
    srec: Option<(&str, Vec<u8>)>,
) -> Result<Vec<Vec<u8>>> {
    use rayon::prelude::*;
    let len = pieces.iter().fold(0u64, |sum, p| sum.saturating_add(p.size));
    if len < 1 << 20 || rayon::current_num_threads() < 2 {
        if let Some((name, mut prefix)) = srec {
            append_srec(&mut prefix, elf, pieces, entry, name)?;
            return Ok(vec![prefix]);
        }
        return Ok(vec![ihex(elf, pieces, entry)?]);
    }
    // Batch by encoded length. The piece starts, address records and
    // incomplete final lines are already fixed before parallel encoding.
    let mut groups = Vec::<(usize, Vec<Run<'_>>)>::new();
    let mut add = |run: Run<'a>| {
        if groups.last().is_none_or(|(size, _)| *size >= 512 << 10) {
            groups.push((0, Vec::new()));
        }
        let (size, batch) = groups.last_mut().unwrap();
        *size += run.size();
        batch.push(run);
    };
    let mut result = Vec::new();
    let mut end = Vec::new();
    if let Some((name, mut prefix)) = srec {
        let kind = srec_start(&mut prefix, pieces, name);
        srec_runs(elf, pieces, kind, &mut add)?;
        srec_record(&mut end, 10 - kind, entry, &[]);
        result.push(prefix);
    } else {
        ihex_runs(elf, pieces, &mut add)?;
        ihex_end(&mut end, entry);
    }
    let encode = |(size, runs): &(usize, Vec<Run<'_>>)| {
        let mut out = Vec::with_capacity(*size);
        for run in runs {
            run.append(&mut out);
        }
        debug_assert_eq!(out.len(), *size);
        out
    };
    let encoded: Vec<_> = par.iter(&groups).with_max_len(1).map(encode).collect();
    result.extend(encoded);
    result.push(end);
    Ok(result)
}

fn bytes<'a>(elf: &'a [u8], piece: &Piece) -> Result<&'a [u8]> {
    let start = usize::try_from(piece.offset).map_err(|e| int_context(e, "section offset exceeds address space"))?;
    let size = usize::try_from(piece.size).map_err(|e| int_context(e, "section size exceeds address space"))?;
    elf.get(start..start + size).context("loaded section extends past the staged ELF file")
}

/// The staged ELF's entry point.
fn entry(elf: &[u8]) -> u64 {
    let little = elf.get(5) == Some(&1);
    let read = |range: std::ops::Range<usize>| {
        let mut bytes = [0u8; 8];
        let source = elf.get(range).unwrap_or_default();
        let len = source.len();
        if little {
            bytes[..len].copy_from_slice(source);
            u64::from_le_bytes(bytes)
        } else {
            bytes[8 - len..].copy_from_slice(source);
            u64::from_be_bytes(bytes)
        }
    };
    if elf.get(4) == Some(&2) { read(24..32) } else { read(24..28) }
}

/// Replace the staged ELF at `path` with its records.
pub fn write(
    path: &Path,
    srec_name: Option<&str>,
    files: &[FileRef<'_>],
    outsecs: &[OutputSection],
    placements: &[&mut [Placement]],
    writes: &[ScriptWrite],
) -> Result<()> {
    let elf = std::fs::read(path).with_context(|| format!("re-reading {}", path.display()))?;
    let records = render(&elf, srec_name, files, outsecs, placements, writes)?;
    std::fs::write(path, records).with_context(|| format!("writing {}", path.display()))
}

/// Build the records directly from a completed ELF mapping.
pub fn render(
    elf: &[u8],
    srec_name: Option<&str>,
    files: &[FileRef<'_>],
    outsecs: &[OutputSection],
    placements: &[&mut [Placement]],
    writes: &[ScriptWrite],
) -> Result<Vec<u8>> {
    let pieces = pieces_with_writes(files, outsecs, placements, writes);
    let entry = entry(elf);
    match srec_name {
        Some(name) => srec(elf, &pieces, entry, name),
        None => ihex(elf, &pieces, entry),
    }
}

/// GNU's symbolsrec target adds a textual symbol prelude to ordinary S-records.
#[expect(clippy::too_many_arguments, reason = "the S-record prelude reads independent layout tables")]
pub fn write_symbols(
    (path, name): (&Path, &str),
    files: &[FileRef<'_>],
    outsecs: &[OutputSection],
    placements: &[&mut [Placement]],
    symbols: &bald_layout_types::SymtabPlan<'_>,
    order: &[bald_layout_merge_types::OutputSectionId],
    tls: Option<&bald_layout_types::TlsInfo>,
    writes: &[ScriptWrite],
) -> Result<()> {
    let elf = std::fs::read(path)?;
    let records = render_symbols((&elf, name), files, outsecs, placements, symbols, order, tls, writes)?;
    std::fs::write(path, records)?;
    Ok(())
}

/// Build the symbol prelude and S-records in the same buffer.
#[expect(clippy::too_many_arguments, reason = "the S-record prelude reads independent layout tables")]
pub fn render_symbols(
    (elf, name): (&[u8], &str),
    files: &[FileRef<'_>],
    outsecs: &[OutputSection],
    placements: &[&mut [Placement]],
    symbols: &bald_layout_types::SymtabPlan<'_>,
    order: &[bald_layout_merge_types::OutputSectionId],
    tls: Option<&bald_layout_types::TlsInfo>,
    writes: &[ScriptWrite],
) -> Result<Vec<u8>> {
    let mut records = symbol_prelude(name, outsecs, symbols, order, tls)?;
    append_srec(&mut records, elf, &pieces_with_writes(files, outsecs, placements, writes), entry(elf), name)?;
    Ok(records)
}

/// The symbol lines before the first S0 record in symbolsrec output.
pub fn symbol_prelude(
    name: &str,
    outsecs: &[OutputSection],
    symbols: &bald_layout_types::SymtabPlan<'_>,
    order: &[bald_layout_merge_types::OutputSectionId],
    tls: Option<&bald_layout_types::TlsInfo>,
) -> Result<Vec<u8>> {
    use std::io::Write as _;
    let mut records = Vec::new();
    writeln!(records, "$$ {name}\r")?;
    for (symbol, name) in symbols.local_chunks.iter().flat_map(|chunk| chunk.iter()).chain(symbols.global_syms.iter()) {
        if !name.is_empty()
            && !name.starts_with(b".")
            && !matches!(symbol.sym_type(), bald_elf_types::STT_FILE | bald_elf_types::STT_SECTION)
        {
            records.extend_from_slice(b"  ");
            records.extend_from_slice(name);
            let index = if symbol.st_shndx == bald_elf_types::SHN_XINDEX {
                symbol.st_name as usize
            } else {
                symbol.st_shndx as usize
            };
            let value = order
                .get(index.wrapping_sub(1))
                .filter(|_| {
                    index != 0
                        && (symbol.st_shndx < bald_elf_types::SHN_LORESERVE
                            || symbol.st_shndx == bald_elf_types::SHN_XINDEX)
                })
                .map_or(symbol.st_value, |id| {
                    let section = &outsecs[id.index()];
                    let address = symbol.st_value.wrapping_add(if symbol.sym_type() == bald_elf_types::STT_TLS {
                        tls.map_or(0, |tls| tls.vaddr)
                    } else {
                        0
                    });
                    section.lma.get().wrapping_add(address.wrapping_sub(section.addr))
                });
            writeln!(records, " ${value:x}\r")?;
        }
    }
    records.extend_from_slice(b"$$ \r\n");
    Ok(records)
}

#[cfg(test)]
mod tests {
    use super::{Piece, ihex, srec};

    fn reference_record(prefix: &str, fields: &[u8], checksum: u8) -> Vec<u8> {
        let mut text = prefix.to_owned();
        for byte in fields.iter().chain(std::iter::once(&checksum)) {
            text.push_str(&format!("{byte:02X}"));
        }
        text.push_str("\r\n");
        text.into_bytes()
    }

    #[test]
    fn record_buffers_match_independent_hex_and_checksum_encoding() {
        for seed in 0..=255u8 {
            let data: Vec<_> = (0..40u8).map(|i| seed.wrapping_add(i.wrapping_mul(73))).collect();
            for len in 0..=16 {
                for (kind, record) in [
                    super::ihex_record::<0> as fn(&mut Vec<u8>, u16, &[u8]),
                    super::ihex_record::<1>,
                    super::ihex_record::<2>,
                    super::ihex_record::<3>,
                    super::ihex_record::<4>,
                    super::ihex_record::<5>,
                ]
                .into_iter()
                .enumerate()
                {
                    let address = u16::from(seed) * 257;
                    let mut fields = vec![len as u8, seed, seed, kind as u8];
                    fields.extend_from_slice(&data[..len]);
                    let sum = fields.iter().fold(0u8, |sum, b| sum.wrapping_add(*b));
                    let mut output = Vec::new();
                    record(&mut output, address, &data[..len]);
                    assert_eq!(output, reference_record(":", &fields, sum.wrapping_neg()));
                }
            }
            for kind in [0, 1, 2, 3, 7, 8, 9] {
                let width = match kind {
                    3 | 7 => 4,
                    2 | 8 => 3,
                    _ => 2,
                };
                for len in 0..=if kind == 0 { 40 } else { 16 } {
                    let address = u64::from(seed) * 0x0101_0101;
                    let mut fields = vec![(width + len + 1) as u8];
                    fields.extend_from_slice(&address.to_be_bytes()[8 - width..]);
                    fields.extend_from_slice(&data[..len]);
                    let sum = fields.iter().fold(0u8, |sum, b| sum.wrapping_add(*b));
                    let mut output = Vec::new();
                    super::srec_record(&mut output, kind, address, &data[..len]);
                    assert_eq!(output, reference_record(&format!("S{kind}"), &fields, !sum));
                }
            }
        }
    }

    #[test]
    fn srec_header_truncates_long_names_at_forty_bytes() {
        for len in [0, 1, 39, 40, 41, 80] {
            let name = "x".repeat(len);
            let output = srec(&[], &[], 0, &name).unwrap();
            let mut fields = vec![(len.min(40) + 3) as u8, 0, 0];
            fields.extend_from_slice(&name.as_bytes()[..len.min(40)]);
            let sum = fields.iter().fold(0u8, |sum, b| sum.wrapping_add(*b));
            let mut expected = reference_record("S0", &fields, !sum);
            expected.extend_from_slice(b"S9030000FC\r\n");
            assert_eq!(output, expected);
        }
    }

    #[test]
    fn parallel_batches_preserve_address_transitions_short_lines_and_the_symbol_prefix() {
        let elf: Vec<_> = (0..1_100_000).map(|i| (i ^ (i >> 11)) as u8).collect();
        let pieces = [
            Piece { lma: 0xfff8, offset: 0, size: 23 },
            Piece { lma: 0x10007, offset: 23, size: 1_080_003 },
            Piece { lma: 0x01000001, offset: 1_080_026, size: 7 },
        ];
        let entry = pieces[0].lma;
        let hex = ihex(&elf, &pieces, entry).unwrap();
        let prefix = b"$$ out\r\n  sym $fff8\r\n$$ \r\n";
        let mut records = prefix.to_vec();
        records.extend(srec(&elf, &pieces, entry, "out").unwrap());
        for threads in [1, 4] {
            let pool = rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap();
            bald_test_support_par::install(&pool, |par| {
                let encoded = super::parts(par, &elf, &pieces, entry, None).unwrap();
                assert_eq!(encoded.len() > 1, threads > 1);
                assert!(encoded.concat() == hex);
                let encoded = super::parts(par, &elf, &pieces, entry, Some(("out", prefix.to_vec()))).unwrap();
                assert_eq!(encoded.len() > 1, threads > 1);
                assert!(encoded.concat() == records);
            });
        }
    }

    #[test]
    fn records_match_binutils() {
        // Records GNU ld wrote for a two-byte `.text` at 0x400000.
        let elf = [0xeb, 0xfe];
        let pieces = [Piece { lma: 0x40_0000, offset: 0, size: 2 }];
        let text = String::from_utf8(ihex(&elf, &pieces, 0x40_0000).unwrap()).unwrap();
        assert_eq!(text, ":020000040040BA\r\n:02000000EBFE15\r\n:0400000500400000B7\r\n:00000001FF\r\n");
        let text = String::from_utf8(srec(&elf, &pieces, 0x40_0000, "hx.srec").unwrap()).unwrap();
        assert_eq!(text, "S00A000068782E737265633A\r\nS206400000EBFED0\r\nS804400000BB\r\n");
    }
}
