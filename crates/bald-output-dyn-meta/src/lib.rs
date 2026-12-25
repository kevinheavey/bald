use anyhow::{Context, Result, bail};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_elf_abi::Sym;
use bald_elf_hash::{GNU_HASH_SHIFT2, GnuHashShape, elf_hash, gnu_hash_cstr};
use bald_elf_types::Arch;
use bald_error::implementation::{integer_context as int_context, integer_context_message as int_context_message};
use bald_input_types::DynamicSymbolId;
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_types::{DynStringOffset, DynamicSymbolHash, VerDef, VerNeed, VersionRequirement};
use bald_parallel_write::image::ImageMut;

#[derive(Clone, Copy)]
pub struct HashLayout<'a> {
    pub arch: Arch,
    pub outsecs: &'a [OutputSection],
    pub dynstr: &'a [u8],
    pub dynsym_hashes: &'a [DynamicSymbolHash],
    pub hash_sec: Option<OutputSectionId>,
    pub gnu_hash_sec: Option<OutputSectionId>,
    pub gnu_hash_symoffset: DynamicSymbolId,
    pub gnu_hash_nexports: u32,
}

pub fn write_hash_tables(out: &mut ImageMut<'_>, layout: HashLayout<'_>, dynsyms: &[Sym]) -> Result<()> {
    let word = usize::try_from(layout.arch.word_size()).map_err(|e| int_context(e, "ELF word size exceeds usize"))?;
    // .hash: nbucket = nsym, standard SysV chains (covers aliases too — the
    // loader must find them to bind DSO-internal writes to the copies).
    let nsym = u32::try_from(dynsyms.len()).map_err(|e| int_context(e, "ELF dynamic-symbol count exceeds u32"))?;
    let nbucket = nsym.max(1);
    if !layout.dynsym_hashes.is_empty() && layout.dynsym_hashes.len().checked_add(1) != Some(dynsyms.len()) {
        bail!("dynamic-symbol hash count does not match .dynsym");
    }
    if let Some(hash_sec) = layout.hash_sec.filter(|&id| !layout.outsecs[id].is_nobits()) {
        let nbucket_usize =
            usize::try_from(nbucket).map_err(|e| int_context(e, "ELF hash bucket count exceeds usize"))?;
        let required = 8usize
            .checked_add(nbucket_usize.checked_mul(4).context("ELF hash bucket table overflows usize")?)
            .and_then(|size| dynsyms.len().checked_mul(4).and_then(|n| size.checked_add(n)))
            .context("ELF hash-table size overflows usize")?;
        let h0 = section_start(out.len(), layout.outsecs, hash_sec, required, ".hash")?;
        let hash_of = |i: usize| elf_hash_of(layout, dynsyms, i);
        write_sysv_table(&mut out[h0..h0 + required], nbucket, nsym, hash_of)?;
        // Widen the table in place to s390x's eight-byte words, last word
        // first so no word is read after being overwritten.
        if layout.arch == Arch::S390x {
            let words = 2 + nbucket_usize + dynsyms.len();
            if h0 + words * 8 > out.len() {
                bail!(".hash is too small for eight-byte words");
            }
            for i in (0..words).rev() {
                let at = h0 + i * 4;
                let value = Le::get_at::<u32>(&out[at..at + 4], 0);
                Le::put_at(out, h0 + i * 8, u64::from(value));
            }
        }
    }

    // .gnu.hash over the exported symbols (the dynsym tail from
    // gnu_hash_symoffset onward), shaped as lld shapes it; layout ordered
    // that tail by bucket so each bucket's chain is one consecutive run.
    if let Some(gh_sec) = layout.gnu_hash_sec.filter(|&id| !layout.outsecs[id].is_nobits()) {
        let symoffset = layout.gnu_hash_symoffset.get();
        let symoffset_usize =
            usize::try_from(symoffset).map_err(|e| int_context(e, "GNU hash dynamic-symbol offset exceeds usize"))?;
        let nexp = layout.gnu_hash_nexports;
        let nexp_usize = usize::try_from(nexp).map_err(|e| int_context(e, "GNU hash export count exceeds usize"))?;
        let export_end = symoffset_usize.checked_add(nexp_usize).context("GNU hash export range overflows usize")?;
        if export_end > dynsyms.len() {
            bail!("GNU hash export range exceeds .dynsym");
        }
        if !layout.dynsym_hashes.is_empty() && nexp != 0 && symoffset == 0 {
            bail!("GNU hash exports cannot include the null dynamic symbol");
        }
        let bits = u32::try_from(word * 8).map_err(|e| int_context(e, "ELF bloom width exceeds u32"))?;
        let shape = GnuHashShape::new(nexp, bits);
        let required = usize::try_from(shape.table_size(nexp, word as u64))
            .map_err(|e| int_context(e, "GNU hash-table size overflows usize"))?;
        let g0 = section_start(out.len(), layout.outsecs, gh_sec, required, ".gnu.hash")?;
        let hash_of = |k: usize| gnu_hash_of(layout, dynsyms, symoffset_usize + k);
        write_gnu_table(&mut out[g0..g0 + required], shape, bits, symoffset, nexp_usize, hash_of)?;
    }
    Ok(())
}

/// The SysV hash of the name of dynamic symbol `index`, which is not the null symbol.
#[inline(always)]
fn elf_hash_of(layout: HashLayout<'_>, dynsyms: &[Sym], index: usize) -> Result<u32> {
    if layout.dynsym_hashes.is_empty() {
        Ok(elf_hash(dynamic_name(layout.dynstr, dynsyms[index].st_name)?))
    } else {
        Ok(layout.dynsym_hashes[index - 1].elf)
    }
}

/// The name at `offset` in `.dynstr`, without its end.
fn dynamic_name(dynstr: &[u8], offset: u32) -> Result<&[u8]> {
    let offset = usize::try_from(offset).map_err(|e| int_context(e, "dynamic-string offset exceeds usize"))?;
    let rest = dynstr.get(offset..).context("dynamic-string offset is outside .dynstr")?;
    let end = rest.iter().position(|&b| b == 0).context("unterminated dynamic-string name")?;
    Ok(&rest[..end])
}

/// Fill the `.hash` section `table` for `count` symbols. `hash_of` gives the hash of each but the first, which
/// is the null symbol. `table` has exactly the size that this takes with four-byte words, and holds zeros.
#[inline(always)]
fn write_sysv_table(table: &mut [u8], nbucket: u32, count: u32, hash_of: impl Fn(usize) -> Result<u32>) -> Result<()> {
    Le::put_at::<u32>(table, 0, nbucket);
    Le::put_at::<u32>(table, 4, count);
    let chains = 8 + nbucket as usize * 4;
    for i in 1..count {
        let bucket = 8 + (hash_of(i as usize)? % nbucket) as usize * 4;
        // The newest symbol of a bucket is the first of its chain.
        let head = Le::get_at::<u32>(table, bucket);
        Le::put_at::<u32>(table, bucket, i);
        Le::put_at::<u32>(table, chains + i as usize * 4, head);
    }
    Ok(())
}

/// The GNU hash of the name of dynamic symbol `index`.
#[inline(always)]
fn gnu_hash_of(layout: HashLayout<'_>, dynsyms: &[Sym], index: usize) -> Result<u32> {
    if layout.dynsym_hashes.is_empty() {
        let name = usize::try_from(dynsyms[index].st_name)
            .map_err(|e| int_context(e, "dynamic-string offset exceeds usize"))?;
        Ok(gnu_hash_cstr(layout.dynstr.get(name..).context("dynamic-string offset is outside .dynstr")?))
    } else {
        let hash_index = index.checked_sub(1).context("GNU hash index precedes the first dynamic symbol")?;
        Ok(layout.dynsym_hashes.get(hash_index).context("GNU hash export range exceeds precomputed hashes")?.gnu)
    }
}

/// Fill the `.gnu.hash` section `table` for `count` symbols from `first` on, in bucket order. `hash_of` gives
/// the hash of each. `table` has exactly the size of its shape, and may hold anything.
#[inline(always)]
fn write_gnu_table(
    table: &mut [u8],
    shape: GnuHashShape,
    bits: u32,
    first: u32,
    count: usize,
    hash_of: impl Fn(usize) -> Result<u32>,
) -> Result<()> {
    // Bloom WORDs: eight bytes at 64 bits, four at 32, which is the
    // width the loader reads.
    let word = (bits / 8) as usize;
    let mask_words = shape.mask_words as usize;
    let bloom_off = 16;
    let bucket_off = bloom_off + word * mask_words;
    let chain_off = bucket_off + 4 * shape.nbucket as usize;
    Le::put_at::<u32>(table, 0, shape.nbucket);
    Le::put_at::<u32>(table, 4, first);
    Le::put_at::<u32>(table, 8, shape.mask_words);
    Le::put_at::<u32>(table, 12, GNU_HASH_SHIFT2);
    // Empty buckets hold 0; the output may be a reused file.
    table[bucket_off..chain_off].fill(0);
    let mut bloom = vec![0u64; mask_words];
    let mut previous_bucket = None;
    for k in 0..count {
        let h = hash_of(k)?;
        let bucket = h % shape.nbucket;
        if previous_bucket.is_some_and(|previous| previous > bucket) {
            bail!("GNU hash exports are not ordered by bucket");
        }
        if previous_bucket != Some(bucket) {
            // A new bucket ends the preceding chain. Mark it here so
            // each symbol's bucket is computed only once.
            if k != 0 {
                table[chain_off + (k - 1) * 4] |= 1;
            }
            Le::put_at::<u32>(table, bucket_off + 4 * bucket as usize, first + k as u32);
        }
        previous_bucket = Some(bucket);
        let word_index = (h / bits) as usize & (mask_words - 1);
        bloom[word_index] |= 1u64 << (h % bits);
        bloom[word_index] |= 1u64 << ((h >> GNU_HASH_SHIFT2) % bits);
        Le::put_at::<u32>(table, chain_off + k * 4, h & !1);
    }
    if count != 0 {
        table[chain_off + (count - 1) * 4] |= 1;
    }
    for (index, value) in bloom.iter().enumerate() {
        let at = bloom_off + index * word;
        table[at..at + word].copy_from_slice(&value.to_le_bytes()[..word]);
    }
    Ok(())
}

fn section_start(
    image_len: usize,
    outsecs: &[OutputSection],
    section: OutputSectionId,
    required: usize,
    name: &str,
) -> Result<usize> {
    let section =
        outsecs.get(section.index()).with_context(|| format!("{name} output-section index is out of range"))?;
    let declared = usize::try_from(section.size).map_err(|conversion_error| {
        int_context_message(conversion_error, format!("{name} section size exceeds usize"))
    })?;
    if required > declared {
        bail!("{name} reserved {declared} bytes, but emission needs {required}");
    }
    let start = usize::try_from(section.offset).map_err(|conversion_error| {
        int_context_message(conversion_error, format!("{name} section offset exceeds usize"))
    })?;
    let end = start.checked_add(required).with_context(|| format!("{name} output range overflows usize"))?;
    if end > image_len {
        bail!("{name} output range exceeds the image");
    }
    Ok(start)
}

#[derive(Clone, Copy)]
pub struct VersionLayout<'a> {
    pub outsecs: &'a [OutputSection],
    pub gnu_version_sec: Option<OutputSectionId>,
    pub gnu_version_r_sec: Option<OutputSectionId>,
    pub gnu_version_d_sec: Option<OutputSectionId>,
    pub versym: &'a [u16],
    pub verneeds: &'a [VerNeed],
    pub verdefs: &'a [VerDef],
}

pub fn write_version_tables(out: &mut ImageMut<'_>, layout: VersionLayout<'_>) -> Result<()> {
    // .gnu.version: one u16 per .dynsym entry (parallel to `dynsyms`).
    if let Some(vs) = layout.gnu_version_sec {
        let required = layout.versym.len().checked_mul(2).context(".gnu.version size overflows usize")?;
        let off = section_start(out.len(), layout.outsecs, vs, required, ".gnu.version")?;
        write_symbol_versions(&mut out[off..off + required], layout.versym);
    }
    // .gnu.version_r: Verneed + Vernaux chains, one Verneed per DSO.
    if let Some(vr) = layout.gnu_version_r_sec {
        let required = needs_size(layout.verneeds)?;
        let base = section_start(out.len(), layout.outsecs, vr, required, ".gnu.version_r")?;
        write_needs(&mut out[base..base + required], layout.verneeds)?;
    }
    // .gnu.version_d: Verdef + Verdaux chains, one Verdef per defined version.
    if let Some(vd) = layout.gnu_version_d_sec {
        let required = definitions_size(layout.verdefs)?;
        let base = section_start(out.len(), layout.outsecs, vd, required, ".gnu.version_d")?;
        write_definitions(&mut out[base..base + required], layout.verdefs)?;
    }
    Ok(())
}

fn write_symbol_versions(table: &mut [u8], versions: &[u16]) {
    for (i, &version) in versions.iter().enumerate() {
        Le::put_at::<u16>(table, i * 2, version);
    }
}

/// The bytes of a table with these records. Each has counts and distances that its fields can hold.
fn needs_size(needs: &[VerNeed]) -> Result<usize> {
    let mut total = 0usize;
    for need in needs {
        let count = need.auxes.len();
        u16::try_from(count).map_err(|e| int_context(e, "ELF version-need aux count exceeds u16"))?;
        let record = count
            .checked_mul(16)
            .and_then(|size| size.checked_add(16))
            .context("ELF version-need record size overflows usize")?;
        u32::try_from(record).map_err(|e| int_context(e, "ELF version-need record size exceeds u32"))?;
        total = total.checked_add(record).context("ELF version-need table size overflows usize")?;
    }
    Ok(total)
}

/// Fill the `.gnu.version_r` section `table`, which has the size of [`needs_size`].
fn write_needs(table: &mut [u8], needs: &[VerNeed]) -> Result<()> {
    let mut off = 0;
    for (vi, need) in needs.iter().enumerate() {
        let size = 16 + need.auxes.len() * 16;
        let count = u16::try_from(need.auxes.len())
            .map_err(|error| int_context(error, "ELF version-need aux count exceeds u16"))?;
        let next = u32::try_from(if vi + 1 == needs.len() { 0 } else { size })
            .map_err(|error| int_context(error, "ELF version-need record size exceeds u32"))?;
        write_need(&mut table[off..off + 16], count, need.soname_off.get(), next);
        write_requirements(&mut table[off + 16..off + size], &need.auxes);
        off += size;
    }
    Ok(())
}

/// One `Verneed`. Its first `Vernaux` follows at once.
#[inline(always)]
fn write_need(record: &mut [u8], count: u16, file: u32, next: u32) {
    Le::put_at::<u16>(record, 0, 1);
    Le::put_at::<u16>(record, 2, count);
    Le::put_at::<u32>(record, 4, file);
    Le::put_at::<u32>(record, 8, 16);
    Le::put_at::<u32>(record, 12, next);
}

#[inline(always)]
fn write_requirements(table: &mut [u8], requirements: &[VersionRequirement]) {
    for (ai, requirement) in requirements.iter().enumerate() {
        let next = if ai + 1 == requirements.len() { 0 } else { 16 };
        write_requirement(&mut table[ai * 16..ai * 16 + 16], requirement, next);
    }
}

/// One `Vernaux`.
#[inline(always)]
fn write_requirement(record: &mut [u8], requirement: &VersionRequirement, next: u32) {
    Le::put_at::<u32>(record, 0, requirement.hash);
    Le::put_at::<u16>(record, 4, requirement.flags);
    Le::put_at::<u16>(record, 6, requirement.index);
    Le::put_at::<u32>(record, 8, requirement.name.get());
    Le::put_at::<u32>(record, 12, next);
}

fn definitions_size(definitions: &[VerDef]) -> Result<usize> {
    let mut total = 0usize;
    for definition in definitions {
        total = total
            .checked_add(28 + definition.parent_name_offsets.len() * 8)
            .context("ELF version-definition table size overflows usize")?;
    }
    Ok(total)
}

/// Fill the `.gnu.version_d` section `table`, which has the size of [`definitions_size`].
fn write_definitions(table: &mut [u8], definitions: &[VerDef]) -> Result<()> {
    let mut off = 0;
    for (vi, definition) in definitions.iter().enumerate() {
        let parents = &definition.parent_name_offsets;
        let size = 28 + parents.len() * 8;
        let count = u16::try_from(parents.len() + 1)
            .map_err(|error| int_context(error, "ELF version-definition auxiliary count exceeds u16"))?;
        let next = u32::try_from(if vi + 1 == definitions.len() { 0 } else { size })
            .map_err(|error| int_context(error, "ELF version-definition record size exceeds u32"))?;
        write_definition(&mut table[off..off + 20], definition, count, next);
        // The first name is that of the version itself. Those of its parents follow.
        let more = if parents.is_empty() { 0 } else { 8 };
        write_name(&mut table[off + 20..off + 28], definition.name_off.get(), more);
        write_parents(&mut table[off + 28..off + size], parents);
        off += size;
    }
    Ok(())
}

/// One `Verdef`. Its first `Verdaux` follows at once.
#[inline(always)]
fn write_definition(record: &mut [u8], definition: &VerDef, count: u16, next: u32) {
    Le::put_at::<u16>(record, 0, 1);
    Le::put_at::<u16>(record, 2, definition.flags);
    Le::put_at::<u16>(record, 4, definition.ndx);
    Le::put_at::<u16>(record, 6, count);
    Le::put_at::<u32>(record, 8, definition.hash);
    Le::put_at::<u32>(record, 12, 20);
    Le::put_at::<u32>(record, 16, next);
}

#[inline(always)]
fn write_parents(table: &mut [u8], parents: &[DynStringOffset]) {
    for (index, name) in parents.iter().enumerate() {
        let next = if index + 1 == parents.len() { 0 } else { 8 };
        write_name(&mut table[index * 8..index * 8 + 8], name.get(), next);
    }
}

/// One `Verdaux`.
#[inline(always)]
fn write_name(record: &mut [u8], name: u32, next: u32) {
    Le::put_at::<u32>(record, 0, name);
    Le::put_at::<u32>(record, 4, next);
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_address_domains::FileOffset;

    fn section(offset: u64, size: u64) -> OutputSection {
        OutputSection {
            inputs: bald_output_section_bits::HostedInputs::NONE,
            offset: FileOffset::new(offset),
            ..bald_test_support_output_section::section(b"", 0, 0, size, 1, 0)
        }
    }

    fn symbol(name: u32) -> Sym {
        Sym { st_name: name, st_info: 0, st_other: 0, st_shndx: 0, st_value: 0, st_size: 0 }
    }

    #[test]
    fn writes_checked_sysv_and_gnu_hash_tables() {
        let sections = [section(0, 24), section(24, 32)];
        let symbols = [symbol(0), symbol(1)];
        let mut out = vec![0; 56];
        write_hash_tables(
            &mut ImageMut::new(&mut out),
            HashLayout {
                arch: Arch::X86_64,
                outsecs: &sections,
                dynstr: b"\0foo\0",
                dynsym_hashes: &[],
                hash_sec: Some(OutputSectionId::from_u32(0)),
                gnu_hash_sec: Some(OutputSectionId::from_u32(1)),
                gnu_hash_symoffset: DynamicSymbolId::from_u32(1),
                gnu_hash_nexports: 1,
            },
            &symbols,
        )
        .unwrap();
        assert_eq!(&out[..8], &[2, 0, 0, 0, 2, 0, 0, 0]);
        assert_eq!(&out[24..32], &[1, 0, 0, 0, 1, 0, 0, 0]);
    }

    #[test]
    fn rejects_bad_hash_ranges_and_names() {
        let symbols = [symbol(0), symbol(2)];
        let sections = [section(0, 8)];
        let mut out = vec![0; 8];
        let layout = HashLayout {
            arch: Arch::X86_64,
            outsecs: &sections,
            dynstr: b"\0x",
            dynsym_hashes: &[],
            hash_sec: Some(OutputSectionId::from_u32(0)),
            gnu_hash_sec: None,
            gnu_hash_symoffset: DynamicSymbolId::from_u32(0),
            gnu_hash_nexports: 0,
        };
        assert!(write_hash_tables(&mut ImageMut::new(&mut out), layout, &symbols).is_err());

        let sections = [section(0, 24)];
        let layout = HashLayout { outsecs: &sections, ..layout };
        assert!(write_hash_tables(&mut ImageMut::new(&mut [0; 24]), layout, &symbols).is_err());
    }

    #[test]
    fn rejects_a_hash_list_of_another_length() {
        let symbols = [symbol(0), symbol(1), symbol(1)];
        let sections = [section(0, 36), section(36, 36)];
        for hashes in [1, 3] {
            let hashes = vec![DynamicSymbolHash::from((1, 1)); hashes];
            for (hash_sec, gnu_hash_sec) in [(Some(0), None), (None, Some(1))] {
                let mut out = vec![7; 72];
                let layout = HashLayout {
                    arch: Arch::X86_64,
                    outsecs: &sections,
                    dynstr: b"\0x\0",
                    dynsym_hashes: &hashes,
                    hash_sec: hash_sec.map(OutputSectionId::from_u32),
                    gnu_hash_sec: gnu_hash_sec.map(OutputSectionId::from_u32),
                    gnu_hash_symoffset: DynamicSymbolId::from_u32(1),
                    gnu_hash_nexports: 2,
                };
                let error = write_hash_tables(&mut ImageMut::new(&mut out), layout, &symbols).unwrap_err();
                assert!(error.to_string().contains("hash count does not match"));
                assert_eq!(out, [7; 72]);
            }
        }
    }

    #[test]
    fn writes_checked_version_symbol_table() {
        let sections = [section(0, 4)];
        let mut out = vec![0; 4];
        write_version_tables(
            &mut ImageMut::new(&mut out),
            VersionLayout {
                outsecs: &sections,
                gnu_version_sec: Some(OutputSectionId::from_u32(0)),
                gnu_version_r_sec: None,
                gnu_version_d_sec: None,
                versym: &[0, 2],
                verneeds: &[],
                verdefs: &[],
            },
        )
        .unwrap();
        assert_eq!(out, [0, 0, 2, 0]);
    }
}
