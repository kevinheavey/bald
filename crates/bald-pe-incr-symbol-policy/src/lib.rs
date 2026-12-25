use bald_cache_codec::{Cursor, write_blob};
use bald_coff::CoffObject;
use bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL;
use bald_pe_names::names::NameMap;
use bald_pe_write_plan::Def;
use rayon::prelude::*;
use rustc_hash::FxHashSet;
fn u32_at<const AT: usize>(bytes: &[u8]) -> Option<u32> {
    Some(u32::from_le_bytes(bytes.get(AT..AT.checked_add(4)?)?.try_into().ok()?))
}
/// Symbol-table options needed when replacing individual contributions.
/// No policy payload is needed when the output has no symbol table.
pub fn encode(opts: &bald_pe_write_plan::PeOptions) -> Vec<u8> {
    if !opts.coff_symbols && !opts.gnu_symbols {
        return Vec::new();
    }
    let mut out = vec![
        u8::from(opts.coff_symbols)
            | (u8::from(opts.discard_local_symbols) << 1)
            | (u8::from(opts.gnu_symbols) << 3)
            | (u8::from(!opts.gnu_symbols) << 4),
    ];
    out.extend_from_slice(&(opts.retain_symbols.as_ref().map_or(0, Vec::len) as u32).to_le_bytes());
    if let Some(retain) = &opts.retain_symbols {
        out[0] |= 4;
        for name in retain {
            out.extend_from_slice(&(name.len() as u32).to_le_bytes());
            out.extend_from_slice(name);
        }
    }
    out.extend_from_slice(&[0; 12]);
    out
}

/// Source definitions are the ordinary case. Record the small set of linker
/// definitions that must be treated differently, rather than every source name.
/// GNU bounds without a symbol table need just their possible input overrides.
pub fn record(
    par: &bald_par::Par,
    initial: &[u8],
    objects: &[CoffObject<'_>],
    definitions: &NameMap<'_, Def>,
    name_key: impl Fn(&[u8]) -> u128 + Sync,
    direct: impl IntoIterator<Item = u128>,
    source_absolute: impl IntoIterator<Item = u128>,
) -> Vec<u8> {
    if initial.is_empty() {
        return Vec::new();
    }
    let flags = initial[0];
    let mut out = initial[..initial.len() - 12].to_vec();
    let mut linker = Vec::new();
    let mut absolute = Vec::new();
    if flags & 1 != 0 {
        linker = definitions
            .par_iter(par)
            .filter(|(_, definition)| definition.source().is_none())
            .map(|(name, _)| name_key(name))
            .collect();
        linker.extend(direct);
        absolute.extend(source_absolute);
    } else if flags & 8 != 0 {
        for name in [
            b"__data_start__".as_slice(),
            b"__data_end__",
            b"__bss_start__",
            b"__bss_end__",
            b"___tls_start__",
            b"___tls_end__",
            b"__IAT_start__",
            b"__IAT_end__",
        ] {
            if definitions.get(name).is_some_and(|d| d.source().is_some()) {
                linker.push(name_key(name));
            }
        }
    }
    for keys in [&mut linker, &mut absolute] {
        keys.sort_unstable();
        keys.dedup();
        out.extend_from_slice(&(keys.len() as u32).to_le_bytes());
        for key in keys {
            out.extend_from_slice(&key.to_le_bytes());
        }
    }
    let labels: Vec<_> = if lists_locals(flags) {
        par.iter(objects).enumerate().flat_map_iter(|(owner, object)| labels(flags, owner, object, &name_key)).collect()
    } else {
        Vec::new()
    };
    write_labels(&mut out, &labels);
    out
}

fn lists_locals(flags: u8) -> bool {
    flags & 3 == 1
}

/// Whether a full link lists `symbol`, a local with a place in the image: GNU ld's table has
/// assembler labels as statics, and LLD's neither those nor any static with an auxiliary record.
pub fn lists_local(flags: u8, symbol: &bald_coff_types::Symbol) -> bool {
    let lld = flags & 16 != 0;
    match symbol.storage_class {
        bald_coff_types::IMAGE_SYM_CLASS_STATIC => symbol.aux_count == 0 || symbol.sym_type != 0 && !lld,
        bald_coff_types::IMAGE_SYM_CLASS_LABEL => !lld,
        _ => false,
    }
}

/// What names the absolute local `symbol` among the table's labels: its name
/// and value. LLD lists such a symbol as an external one, in no section.
pub fn absolute_local(object: &CoffObject<'_>, symbol: &bald_coff_types::Symbol) -> Option<Vec<u8>> {
    let name = object.symbol_name(symbol);
    let listed = symbol.section_number == -1
        && symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_STATIC
        && symbol.aux_count == 0
        && !name.is_empty()
        && !unlisted(name);
    listed.then(|| absolute_label(name, symbol.value))
}
pub fn absolute_label(name: &[u8], value: u32) -> Vec<u8> {
    [name, b"\0", &value.to_le_bytes()].concat()
}
/// The compiler's marks, which LLD leaves out of the table.
pub fn unlisted(name: &[u8]) -> bool {
    matches!(name, b"@feat.00" | b"@comp.id")
}

/// The local labels of `object` at the end of a section, as an empty
/// section's all are. Their addresses belong to what follows. In LLD's table
/// also its absolute locals.
fn labels(flags: u8, owner: usize, object: &CoffObject<'_>, name_key: impl Fn(&[u8]) -> u128) -> Vec<(u32, u128)> {
    let mut labels = Vec::new();
    let mut at = 0;
    while let Some(symbol) = object.symbols.get(at) {
        at += 1 + usize::from(symbol.aux_count);
        if flags & 16 != 0
            && let Some(label) = absolute_local(object, &symbol)
        {
            labels.push((owner as u32, name_key(&label)));
        }
        if !lists_local(flags, &symbol) || symbol.section_number <= 0 {
            continue;
        }
        let section = object.sections.get(symbol.section_number as usize - 1);
        if section.is_some_and(|s| symbol.value >= s.size_of_raw_data.max(s.virtual_size)) {
            labels.push((owner as u32, name_key(object.symbol_name(&symbol))));
        }
    }
    labels
}

/// The count comes last, so that the labels can be split off the policy.
fn write_labels(out: &mut Vec<u8>, labels: &[(u32, u128)]) {
    for (owner, key) in labels {
        out.extend_from_slice(&owner.to_le_bytes());
        out.extend_from_slice(&key.to_le_bytes());
    }
    out.extend_from_slice(&(labels.len() as u32).to_le_bytes());
}

/// A policy's part that patches keep, and its labels, which they change.
pub fn split_labels(policy: &[u8]) -> (&[u8], &[u8]) {
    let count = policy.last_chunk::<4>().map_or(0, |count| u32::from_le_bytes(*count) as usize);
    policy.split_at(policy.len().saturating_sub(4 + 20 * count))
}

/// Record what a patch's `objects` now hold.
pub fn refresh(
    policy: &mut Vec<u8>,
    shapes: &mut Vec<[u8; 16]>,
    count: usize,
    objects: &[(usize, CoffObject<'_>)],
    name_key: impl Fn(&[u8]) -> u128,
) -> Result<(), String> {
    let Some(&flags) = policy.first().filter(|&&flags| flags & 1 != 0) else {
        return Ok(());
    };
    shapes.resize(count, [0; 16]);
    for (index, object) in objects {
        shapes[*index] = symbol_shape(object);
    }
    if lists_locals(flags) {
        let old = decode(policy)?.labels;
        let kept = old.iter().filter(|(owner, _)| objects.iter().all(|(index, _)| *index as u32 != *owner));
        let mut now: Vec<_> = kept.copied().collect();
        now.extend(objects.iter().flat_map(|(index, object)| labels(flags, *index, object, &name_key)));
        if now != old {
            policy.truncate(split_labels(policy).0.len());
            write_labels(policy, &now);
        }
    }
    Ok(())
}
/// Only linker definitions and explicitly declared absolute symbols need
/// exceptions to ordinary source ownership and reference-based listing.
pub struct Policy<'a> {
    pub flags: u8,
    pub retain: FxHashSet<&'a [u8]>,
    pub linker: FxHashSet<u128>,
    pub absolute: FxHashSet<u128>,
    /// The local labels at a section's end: (object, name).
    pub labels: Vec<(u32, u128)>,
}
fn keys(rest: &mut &[u8]) -> Result<FxHashSet<u128>, String> {
    let count = u32_at::<0>(rest).ok_or("short COFF identity count")? as usize;
    let end = count.checked_mul(16).and_then(|n| n.checked_add(4)).ok_or("COFF identities overflow")?;
    let bytes = rest.get(4..end).ok_or("short COFF identities")?;
    let keys = bytes.as_chunks::<16>().0.iter().map(|key| u128::from_le_bytes(*key)).collect();
    *rest = &rest[end..];
    Ok(keys)
}
pub fn decode(bytes: &[u8]) -> Result<Policy<'_>, String> {
    let Some(&flags) = bytes.first() else {
        return Ok(Policy {
            flags: 0,
            retain: FxHashSet::default(),
            linker: FxHashSet::default(),
            absolute: FxHashSet::default(),
            labels: Vec::new(),
        });
    };
    if flags & !31 != 0 {
        return Err("unknown COFF symbol policy flags".into());
    }
    let count = u32_at::<1>(bytes).ok_or("short COFF symbol policy")?;
    let mut rest = &bytes[5..];
    let mut retain = FxHashSet::default();
    for _ in 0..count {
        let n = u32_at::<0>(rest).ok_or("short COFF retained name")? as usize;
        let end = 4usize.checked_add(n).ok_or("COFF policy overflow")?;
        retain.insert(rest.get(4..end).ok_or("short COFF retained name")?);
        rest = &rest[end..];
    }
    let linker = keys(&mut rest)?;
    let absolute = keys(&mut rest)?;
    let (rows, count) = rest.split_last_chunk::<4>().ok_or("short COFF label count")?;
    let (rows, rest) = rows.as_chunks::<20>();
    if rows.len() != u32::from_le_bytes(*count) as usize || !rest.is_empty() {
        return Err("trailing COFF symbol policy bytes".into());
    }
    let labels = rows.iter().map(|row| {
        let (owner, key) = row.split_first_chunk::<4>().unwrap();
        (u32::from_le_bytes(*owner), u128::from_le_bytes(key.try_into().unwrap()))
    });
    Ok(Policy { flags, retain, linker, absolute, labels: labels.collect() })
}

/// The source symbols which can appear in a COFF debugger overlay. Code and
/// relocation contents are deliberately absent; symbol coordinates and kinds
/// are paired with the patch's actual contribution-placement proof.
pub fn symbol_shape(object: &CoffObject<'_>) -> [u8; 16] {
    let mut bytes = Vec::new();
    let mut at = 0;
    while at < object.symbols.len() {
        let symbol = &object.symbols.at(at);
        at += 1 + usize::from(symbol.aux_count);
        if !matches!(symbol.storage_class, IMAGE_SYM_CLASS_EXTERNAL | bald_coff_types::IMAGE_SYM_CLASS_WEAK_EXTERNAL)
            && !(symbol.section_number > 0
                && matches!(
                    symbol.storage_class,
                    bald_coff_types::IMAGE_SYM_CLASS_STATIC | bald_coff_types::IMAGE_SYM_CLASS_LABEL
                ))
            && absolute_local(object, symbol).is_none()
        {
            continue;
        }
        let name = object.symbol_name(symbol);
        if name.is_empty()
            || (symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_STATIC
                && symbol.aux_count != 0
                && symbol.sym_type == 0)
        {
            continue;
        }
        write_blob(&mut bytes, name);
        bytes.extend_from_slice(&symbol.section_number.to_le_bytes());
        bytes.extend_from_slice(&symbol.value.to_le_bytes());
        bytes.extend_from_slice(&symbol.sym_type.to_le_bytes());
        bytes.push(symbol.storage_class);
    }
    // A section's name and flags can keep it out of the image.
    for (index, section) in object.sections.iter().enumerate() {
        write_blob(&mut bytes, object.section_name_at(index));
        bytes.extend_from_slice(&section.characteristics.to_le_bytes());
    }
    twox_hash::XxHash3_128::oneshot(&bytes).to_le_bytes()
}

/// The shapes and the policy's labels, which patches change. Ordinary images
/// omit symbol-overlay facts entirely, including their count.
pub fn write_shapes(out: &mut Vec<u8>, policy: &[u8], shapes: &[[u8; 16]]) {
    if policy.first().is_some_and(|flags| flags & 1 != 0) {
        bald_cache_codec::write_usize(out, shapes.len());
        for shape in shapes {
            out.extend_from_slice(shape);
        }
        write_blob(out, split_labels(policy).1);
    }
}
/// Gives `policy`, stored without its labels, those written with the shapes.
pub fn read_shapes(cursor: &mut Cursor<'_>, policy: &mut Vec<u8>, expected: usize) -> Option<Vec<[u8; 16]>> {
    if policy.first().is_some_and(|flags| flags & 1 != 0) {
        let count = cursor.count::<16>()?;
        if count != expected {
            return None;
        }
        let shapes = (0..count).map(|_| cursor.array::<16>()).collect::<Option<_>>()?;
        policy.extend_from_slice(cursor.blob()?);
        Some(shapes)
    } else {
        if !policy.is_empty() {
            write_labels(policy, &[]);
        }
        Some(Vec::new())
    }
}

/// The COMDATs some copy of which selects by size or contents, even one a larger
/// displaced: an ANY copy then merges into that selection (`bald_pe_comdat`).
pub fn content_comdats(
    par: &bald_par::Par,
    objects: &[CoffObject<'_>],
    comdats: &[Vec<Option<bald_pe_comdat::Comdat>>],
    name_key: impl Fn(&[u8]) -> u128 + Sync,
) -> Vec<u128> {
    use bald_pe_comdat::Comdat;
    let name_key = &name_key;
    let mut keys: Vec<u128> = par
        .iter(comdats)
        .zip(objects)
        .flat_map_iter(|(roles, object)| {
            roles.iter().filter_map(move |role| match role {
                Some(Comdat::Leader { key, selection }) if selection.content_sensitive() => {
                    Some(name_key(key.name(object)))
                }
                Some(Comdat::LocalOnly { key }) => Some(name_key(key.name(object))),
                _ => None,
            })
        })
        .collect();
    par.sort_unstable(&mut keys);
    keys.dedup();
    keys
}
