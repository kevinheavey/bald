#!/usr/bin/env bash
# Emit the RELA part of the replacement reader and writer into decode.rs.
# The surrounding module already contains Image, Writes, Area and Rela.
set -euo pipefail
root=$1
abi="$root/crates/bald-elf-abi/src/lib.rs"
binary="$root/crates/bald-binary-read/src/lib.rs"
elf="$root/crates/bald-elf-replace-elf/src/lib.rs"
img="$root/crates/bald-elf-replace-image/src/lib.rs"
dynsym="$root/crates/bald-elf-replace-dynsym/src/lib.rs"
tables="$root/crates/bald-elf-replace-tables/src/lib.rs"
# The in-place writer and its two macros, cut from the crate root so the
# patterns below see only that region.
sparse=$(mktemp)
trap 'rm -f -- "$sparse"' EXIT
awk '/^macro_rules! table_extent \{/ { on = 1 } on { print } on && /^fn in_place\(/ { body = 1 } body && /^\}$/ { exit }' "$tables" >"$sparse"
tls="$root/crates/bald-elf-replace-tls/src/lib.rs"
types="$root/crates/bald-elf-types/src/lib.rs"

# Reject unsupported Android packed relocation tags before editing.
echo "fn supported(dynamic: &Option<Dynamic>) -> Result<(), &'static str> {"
sed -n '/^        if dynamic.as_ref().is_some_and(/,/^        }$/p' "$img" | sed 's/\.into()//'
echo '    Ok(()) }'

# dynsym_section projects the index to its row. Observe rewrite's early
# return before trying to read that row's data or its linked string table.
echo "fn export_table(section: Option<&Section>) -> Result<Option<&Section>, &'static str> {"
sed -n '/^    let Some(table) = image.dynsym else {/,/^    };/p' "$dynsym" |
    sed 's/image.dynsym/section/'
echo '    Ok(Some(table)) }'

# Specialize pod::<Rela> to the packed ELF64 ABI. Keep the checked slice
# and model bytemuck's unaligned copy with native-order field loads.
# Keep the Rust target's endian conversions and guard the field layout.
grep -Fxq 'pub const RELA_SIZE: usize = std::mem::size_of::<bald_elf_abi::Rela>();' "$elf"
diff -u <(cat <<'RS'
#[repr(C, packed)]
pub struct Rela {
    pub r_offset: u64,
    pub r_info: u64,
    pub r_addend: i64,
}
RS
) <(grep -B1 -A4 -Fx 'pub struct Rela {' "$abi") >&2
sed -n '/^pub fn slice(/,/^}/p' "$binary"
echo '#[derive(Clone,Copy)]'
sed -n '/^pub struct Rela {/,/^}/p; /^impl Rela {/,/^}/p' "$abi" | sed 's/\bRela\b/RawRela/g'
sed -n '/^pub fn u64_at(/,/^}/p' "$elf" |
    sed 's/pub fn u64_at/fn native_at/;s/from_le_bytes/from_ne_bytes/'
cat <<'RS'
fn read_unaligned(data: &[u8]) -> RawRela {
    RawRela {
        r_offset: native_at(data, 0).unwrap(),
        r_info: native_at(data, 8).unwrap(),
        r_addend: native_at(data, 16).unwrap() as i64,
    }
}
RS
sed -n '/^pub fn pod</,/^}/p' "$binary" |
    sed 's/<T: bytemuck::Pod>//;s/Option<T>/Option<RawRela>/;s/bytemuck::pod_read_unaligned/read_unaligned/;s/core::mem::size_of::<T>()/RELA_SIZE/'
# Preserve the field assignments, packed r_info projections and map in Rela::read.
for field in r_offset r_info r_addend; do
    ty=u64
    [[ $field != r_addend ]] || ty=i64
    grep -Fxq "            $field: $ty::from_le(row.$field)," "$elf"
done
sed -n '/^impl From<bald_elf_abi::Rela> for Rela {/,/^}/p' "$elf" | sed 's/bald_elf_abi::Rela/RawRela/g'
echo 'impl Rela {'
sed -n '/^impl Rela {/,/^}/ { /^    fn from_le(/,/^    }/p; /^    pub fn read(/,/^    }/p; }' "$elf" |
    sed -E 's/bald_elf_abi::Rela/RawRela/g;s/bald_binary_read::pod/pod/'
echo '}'
sed -n -E '/^pub const (DT_RELA|DT_RELASZ|DT_RELACOUNT):/p' "$types"
# The bulk reader casts just the complete prefix to packed rows. The ABI
# checked above has alignment one. Both iterators copy the rows in index
# order and use the same conversion as the unaligned single-row reader.
# Check these cuts before projecting each copy to a checked read at i * 24.
diff -u <(cat <<'RS'
pub fn rela_records(bytes: &[u8]) -> Option<&[Rela]> {
    bytemuck::try_cast_slice(bytes).ok()
}
RS
) <(sed -n '/^pub fn rela_records(/,/^}/p' "$root/crates/bald-reloc-records/src/lib.rs") >&2
diff -u <(cat <<'RS'
    pub fn records(par: Option<&Par>, table: &[u8]) -> Option<Vec<Self>> {
        use rayon::iter::ParallelIterator as _;
        let rows = bald_reloc_records::rela_records(table.as_chunks::<RELA_SIZE>().0.as_flattened())?;
        let Some(par) = par.filter(|_| rows.len() >= 1 << 16) else {
            return Some(rows.iter().copied().map(Rela::from_le).collect());
        };
        Some(par.iter(rows).copied().map(Rela::from_le).collect())
    }
RS
) <(sed -n '/^    pub fn records(par:/,/^    }$/ { /^[[:space:]]*\/\//d; p; }' "$elf") >&2
grep -Fxq '        bald_binary_read::pod(data, at).map(Self::from_le)' "$elf"
grep -Fxq '        Some((address, Rela::records(par, bytes)?))' "$img"
echo "impl Image<'_> {"
sed -n '/^    pub fn rela_dyn_in(/,/^    }$/p' "$img" | sed '
    s/rela_dyn_in(&self, par: Option<&Par>)/rela_dyn(\&self)/
    s/bald_elf_replace_elf:://g
    /^        Some((address, Rela::records(par, bytes)?))$/c\
        let records = (0..bytes.len() / RELA_SIZE)\
            .map(|i| Rela::read(bytes, i * RELA_SIZE))\
            .collect::<Option<Vec<_>>>()?;\
        Some((address, records))'
echo '}'
# Observe the fallback just before the rebuild. A missing table with no
# residual entries returns success and preserves the existing RELR work.
echo "fn current(image: &Image<'_>, new: &[Rela]) -> Result<Option<Vec<Rela>>, &'static str> {"
sed -n '/^    let Some((_, current)) = image\.rela_dyn_in(Some(par)) else {/,/^    };/p' "$tables" |
    sed 's/rela_dyn_in(Some(par))/rela_dyn()/;s/Ok((None, relr))/Ok(None)/;s/\.into()//'
echo '    Ok(Some(current)) }'

# Lift the local tag setter, preserving its lookup, address arithmetic
# and append. Keep both sets of calls and the optional count branch.
echo "fn set_tag(image: &Image<'_>, writes: &mut Writes, tag: i64, value: u64) -> Result<(), &'static str> {"
sed -n '/^    let set = |writes: /,/^    };/ { /let set = /d; /^    };/d; p; }' "$tables"
echo '}'
grep -Fxq '        state.rela_dyn = updated;' "$tables"
grep -Fxq '    Ok((Some(LoadedTable::from_area(state.rela_dyn, size)), relr))' "$tables"
echo "fn publish_sparse(image: &Image<'_>, writes: &mut Writes, updated: Area, relative: u64) -> Result<(), &'static str> {"
sed -n '/^    if let Some((updated, relative)) = changed {/,/^        return Ok((Some(LoadedTable/ {
    /^        let size = updated.used();/p
    /^        state.rela_dyn = updated;/,/^        return Ok((Some(LoadedTable/ {
        /state.rela_dyn = updated;/d
        /return Ok/d
        p
    }
}' "$tables" | sed 's/set(writes, /set_tag(image, writes, /'
echo '    Ok(()) }'

# Keep the entire publication, including the capacity refusal before the
# first write. The moved state field is a local returned by value.
echo "fn publish_whole(image: &Image<'_>, writes: &mut Writes, mut area: Area, ordered: &Ordered<'_>) -> Result<Area, &'static str> {"
sed -n '/^    let Some((_, current)) = image\.rela_dyn_in(Some(par)) else {/,/^    Ok((Some(LoadedTable/ {
    /^    let dynamic = image.dynamic.as_ref()/p
    /^    let bytes = encode(par, ordered\.records);$/,/^    Ok((Some(LoadedTable/ {
        /^    Ok((Some(LoadedTable/d
        p
    }
}' "$tables" | sed 's/set(writes, /set_tag(image, writes, /;s/state.rela_dyn/area/g;
    s/encode(par, ordered\.records)/serialize_rows(ordered.records)/'
echo '    Ok(area) }'
echo 'fn put_sparse(writes: &mut Writes, area: Area, at: usize, record: &Rela) {'
sed -n 's/^        |at: usize, record: &Rela| \(writes.put(.*)\),$/    \1;/p' "$sparse"
echo '}'
echo 'fn put_tail(writes: &mut Writes, area: Area, relatives: usize, bytes: Vec<u8>) {'
sed -n '/^    writes.put(area.offset()/p' "$sparse"
echo '}'
grep -Fq 'let entries = table.as_chunks::<RELA_SIZE>().0.iter().map(|record| Rela::read(record, 0));' "$tls"
grep -Fq 'entries.into_iter().position(|record| record.is_some_and(|record| matches_slot(&record, own.slot, kind)))' "$tls"
echo 'fn put_lazy(writes: &mut Writes, offset: u64, at: usize, addend: i64) {'
sed -n '/^        writes.put(lazy_offset(/p' "$tls"
echo '}'

# Rayon on an indexed range retains order. Project the parallel filter
# onto its sequential iterator, keeping the record closure and predicate.
grep -Fq 'Some(self.dynamic.as_ref()?.get(DT_RELACOUNT as u64)?.1)' "$img"
grep -Fq '(state.rela_dyn, (dynamic.get(DT_RELA as u64)?.1, dynamic.get(DT_RELASZ as u64)?.1))' "$sparse"
grep -Fq 'table_extent!(image.elf.data, area, tagged, image.relative_count(), table, count, split);' "$sparse"
grep -Fxq '    const SIZE: usize = bald_elf_replace_elf::RELA_SIZE;' "$sparse"
grep -Fxq '    let relative = image.machine?.kinds().relative;' "$sparse"
grep -Fq 'Some((area.with_used(size)?, relatives as u64))' "$sparse"
echo 'fn sparse_holes(table: &[u8], split: usize, gone: impl Fn(u64) -> bool) -> Vec<usize> {'
sed -n '/^    let record = /,/^    let holes: /p' "$sparse" |
    sed 's/par.into_iter(0..split).with_min_len(1 << 12)/(0..split)/'
echo '    holes }'
echo 'fn incoming(new: &[Rela], relative: u32) -> (Vec<Rela>, Vec<Rela>) {'
sed -n '/^    let (coming, mut others):/p' "$sparse" | sed 's/mut others/others/'
echo '    (coming, others) }'
echo 'fn sparse_others(table: &[u8], split: usize, count: usize, gone: impl Fn(u64) -> bool) -> Vec<Rela> {'
sed -n '/^    let record = /p; /^    let kept = /p' "$sparse"
grep -Fxq '    others.splice(0..0, kept);' "$sparse"
echo '    kept.collect() }'

# Check the indexed parallel writer before using its sequential branch.
# Chunk i receives exactly the encoding of record i. The sparse tail must
# still use the same iterator as this branch of the whole-table writer.
grep -Fxq '    let bytes = encode(par, ordered.records);' "$tables"
diff -u <(cat <<'RS'
fn encode(par: &bald_par::Par, records: &[Rela]) -> Vec<u8> {
    use bald_elf_replace_elf::RELA_SIZE;
    if records.len() < 1 << 16 {
        return records.iter().flat_map(|r| r.encode()).collect();
    }
    let mut bytes = vec![0; records.len() * RELA_SIZE];
    par.chunks_mut(&mut bytes, RELA_SIZE)
        .zip(par.iter(records))
        .for_each(|(at, row)| at.copy_from_slice(&row.encode()));
    bytes
}
RS
) <(sed -n '/^fn encode(par:/,/^}$/p' "$tables") >&2
whole=$(sed -n 's/^        return records\.\(.*\);$/\1/p' "$tables")
tail=$(sed -n 's/^    let bytes: Vec<u8> = others\.\(.*\);$/\1/p' "$sparse" | sed 's/\brecord\b/r/g')
[[ -n "$whole" && "$whole" = "$tail" ]] || { echo 'RELA serialization changed' >&2; exit 1; }
echo "fn serialize_rows(records: &[Rela]) -> Vec<u8> { records.$whole }"
