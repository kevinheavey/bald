mod offsets;

use bald_macho_atom_cut::{holds_numbers, number_size};
use bald_macho_input::{MachoObject, MachoSection};
use bald_macho_types::S_ATTR_PURE_INSTRUCTIONS;
use offsets::{Narrow, can_split, is_large_bss};
use rayon::prelude::*;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum IcfMode {
    None,
    Safe,
    All,
    /// ld64's deduplication, on unless `-O0` or `-no_deduplicate`:
    /// fold identical functions no other image can see: local and hidden
    /// ones, and the auto-hidden weak definitions of C++ inline and
    /// template code.
    Deduplicate,
}

impl IcfMode {
    /// Whether this mode folds code atoms, and so needs them split.
    pub fn folds_code(self) -> bool {
        self != Self::None
    }
}

/// Folded atom -> the representative whose output bytes it shares.
pub type Folds = bald_macho_folds::Folds;

/// Whether a section may be cut into atoms for identical-code folding.
///
/// Code only. Folding data would need proof that nothing depends on two
/// objects having distinct addresses, and the literal sections (`__cstring`
/// and friends) have their own merging rules; neither is this pass's job.
#[doc(hidden)]
pub fn splittable(sec: &MachoSection) -> bool {
    sec.flags & S_ATTR_PURE_INSTRUCTIONS != 0 && can_split(sec)
}

/// Cut every code section into one section per symbol-delimited atom.
///
/// Only objects that set `MH_SUBSECTIONS_VIA_SYMBOLS` are touched: without
/// that promise a section's pieces may depend on their relative placement,
/// and splitting would be a miscompile rather than an optimization.
///
/// Runs for dead stripping or full ICF.
pub fn split_atoms(par: &bald_par::Par, objects: &mut [MachoObject]) {
    par.iter_mut(objects).for_each(|object| split_object::<false>(object, None));
}

/// Full code folding needs code atoms, but can borrow intact exception
/// tables. Avoid their data fragments when no stripping, ordering or patch
/// slots require them; weak table definitions still receive normal atoms.
pub fn split_icf_atoms(par: &bald_par::Par, objects: &mut [MachoObject]) {
    par.iter_mut(objects).for_each(|object| split_object::<true>(object, None));
}

/// Cut only around weak functions: each weak definition in a code section
/// becomes its own atom, and everything else stays whole. That is all
/// ld64's coalescing of weak copies and its deduplication need.
///
/// With `unexported`, local and hidden functions get atoms too, for
/// deduplication, which folds whatever no other image can see.
pub fn split_weak_functions<const LITERALS: bool>(par: &bald_par::Par, objects: &mut [MachoObject], unexported: bool) {
    let mode =
        if LITERALS { Narrow::WithLiterals { unexported, shared: None } } else { Narrow::Functions { unexported } };
    par.iter_mut(objects).for_each(|object| split_object::<false>(object, Some(mode)));
}

/// `split_weak_functions` with every literal, for a link that neither
/// strips nor orders atoms nor patches them in place later. Only a C
/// string or a number that occurs twice can fold, so only those get atoms
/// of their own:
/// a run of unique strings stays one atom, placed byte for byte as its
/// strings would be. Splitting every string made each later pass walk
/// tens of thousands more sections.
///
/// Returns, per object, the literal atoms holding a literal that occurs
/// twice: no other atom can have the same bytes as one of the rest.
pub fn split_weak_functions_and_shared_strings(
    par: &bald_par::Par,
    objects: &mut [MachoObject],
    unexported: bool,
) -> Vec<Vec<u32>> {
    let shared = shared_strings(par, objects);
    (par.iter_mut(objects).zip(&shared))
        .map(|(object, shared)| {
            split_object::<false>(object, Some(Narrow::WithLiterals { unexported, shared: Some(shared) }));
            may_fold(object, shared)
        })
        .collect()
}

/// The atoms of `object` that hold the start of a literal `shared` marks.
/// An original section's atoms are adjacent and cover it in order.
fn may_fold(object: &MachoObject, shared: &[Vec<bool>]) -> Vec<u32> {
    let mut atoms = Vec::new();
    let mut first = 0;
    for pieces in object.sections.chunk_by(|a, b| a.input_section == b.input_section) {
        let index = first;
        first += pieces.len();
        let Some(flags) = shared.get(pieces[0].input_section.index()).filter(|flags| flags.contains(&true)) else {
            continue;
        };
        let size: u64 = pieces.iter().map(|piece| piece.size).sum();
        let bytes = &object.data[pieces[0].offset as usize..][..size as usize];
        let mut starts = (literal_ranges(pieces[0].sect_type(), bytes).zip(flags))
            .filter(|(_, shared)| **shared)
            .map(|((start, _), _)| start as u64);
        let mut next = starts.next();
        for (offset, piece) in pieces.iter().enumerate() {
            let end = piece.alignment_offset - pieces[0].alignment_offset + piece.size;
            if next.is_some_and(|start| start < end) {
                atoms.push((index + offset) as u32);
                while next.is_some_and(|start| start < end) {
                    next = starts.next();
                }
            }
        }
    }
    atoms
}

/// Per object and section, for each literal of a section of literals,
/// whether another in the link may have the same bytes. Literals are compared by hash: a collision only costs an extra cut.
fn shared_strings(par: &bald_par::Par, objects: &[MachoObject]) -> Vec<Vec<Vec<bool>>> {
    use std::hash::Hasher;
    let hash = |bytes: &[u8]| {
        let mut hasher = rustc_hash::FxHasher::default();
        hasher.write(bytes);
        hasher.finish()
    };
    let hashes: Vec<Vec<Vec<u64>>> = (par.iter(objects))
        .map(|object| {
            (object.sections.iter())
                .map(|section| {
                    if section.sect_type() != 0x2 && !holds_numbers(section) || section.size == 0 {
                        return Vec::new();
                    }
                    let bytes = &object.data[section.offset as usize..][..section.size as usize];
                    literal_ranges(section.sect_type(), bytes).map(|(start, end)| hash(&bytes[start..end])).collect()
                })
                .collect()
        })
        .collect();
    let seen = bald_repeats::Hashes::new(par, hashes.iter().flatten().map(Vec::len).sum());
    let places: Vec<Vec<Vec<u32>>> = (par.iter(&hashes))
        .map(|sections| (sections.iter()).map(|hashes| hashes.iter().map(|&hash| seen.add(hash)).collect()).collect())
        .collect();
    // Every C string counts, but only a byte-aligned section keeps runs.
    (par.iter(&places))
        .map(|sections| {
            (sections.iter()).map(|places| places.iter().map(|&place| seen.repeats(place)).collect()).collect()
        })
        .collect()
}

/// Each literal's range in a section of `sect_type`.
fn literal_ranges(sect_type: u32, bytes: &[u8]) -> impl Iterator<Item = (usize, usize)> + '_ {
    let size = number_size(sect_type).unwrap_or(1) as usize;
    let numbers = number_size(sect_type).map(|_| (0..bytes.len() / size).map(move |at| (at * size, (at + 1) * size)));
    let strings = numbers.is_none().then(|| string_ranges(bytes));
    numbers.into_iter().flatten().chain(strings.into_iter().flatten())
}

/// Each C string's range: up to and including its terminator. A section
/// whose last byte is not a terminator ends with a string without one.
fn string_ranges(bytes: &[u8]) -> impl Iterator<Item = (usize, usize)> + '_ {
    let interior = &bytes[..bytes.len().saturating_sub(1)];
    let ends = memchr::memchr_iter(0, interior).map(|index| index + 1).chain(std::iter::once(bytes.len()));
    ends.scan(0, |start, end| {
        let range = (*start, end);
        *start = end;
        Some(range)
    })
}

fn split_object<const KEEP_LSDA: bool>(obj: &mut MachoObject, narrow: Option<Narrow<'_>>) {
    // ld64 allocates large zero-fill symbols individually even without
    // subsections_via_symbols, so small data stays within RIP-relative reach.
    let large_bss = obj.sections.iter().any(is_large_bss);
    if !offsets::may_cut(obj, narrow, large_bss) {
        return;
    }
    let old = std::mem::take(&mut obj.sections);
    let keep_whole = offsets::kept(obj, &old, KEEP_LSDA);
    let cuts = offsets::offsets(obj, narrow, &old, &keep_whole, large_bss);
    bald_macho_atom_cut::cut(obj, old, &keep_whole, cuts);
}

#[cfg(test)]
mod tests {
    use bald_binary_read::endian::{ByteOrder, Le};
    use bald_macho_ids::InputSectionId;

    #[test]
    fn unsplit_aliases_preserve_relocations_and_allow_later_objects_to_split() {
        use super::*;
        use bald_macho_input::parse_bytes;
        use bald_macho_types::{
            CPU_TYPE_ARM64, MH_MAGIC_64, MH_OBJECT, MH_SUBSECTIONS_VIA_SYMBOLS, N_EXT, N_SECT, Nlist64, RelocationInfo,
        };

        let mut data = [0u8; 48];
        Le::put_at::<u32>(&mut data, 0, MH_MAGIC_64);
        Le::put_at(&mut data, 4, CPU_TYPE_ARM64);
        Le::put_at::<u32>(&mut data, 12, MH_OBJECT);
        Le::put_at::<u32>(&mut data, 24, MH_SUBSECTIONS_VIA_SYMBOLS);
        let object = |values: [u64; 2]| {
            let mut obj = parse_bytes("atoms.o".into(), &data).unwrap();
            obj.sections.push(MachoSection {
                segname: bald_macho_section_name::SectionName::literal("__TEXT"),
                sectname: bald_macho_section_name::SectionName::literal("__text"),
                addr: 0,
                size: 16,
                offset: 32,
                align_pow2: 2,
                flags: S_ATTR_PURE_INSTRUCTIONS,
                alignment_offset: 0,
                input_section: InputSectionId::from_u32(0),
                relocs: vec![RelocationInfo { r_address: 8, r_info: 1 | (3 << 25) }],
                extras: None,
            });
            obj.symbols = values
                .into_iter()
                .map(|n_value| Nlist64 { n_strx: 0, n_type: N_SECT | N_EXT, n_sect: 1, n_desc: 0, n_value })
                .collect();
            obj.sym_sect = vec![InputSectionId::from_usize_unchecked(0); 2];
            obj
        };
        let mut objects = [object([0, 0]), object([0, 8])];
        bald_test_support_par::par(|par| split_atoms(par, &mut objects));

        let unchanged = &objects[0];
        assert_eq!(unchanged.sections.len(), 1);
        assert_eq!(unchanged.sections[0].size, 16);
        assert_eq!(unchanged.sections[0].relocs[0].r_address, 8);
        assert_eq!(unchanged.sections[0].relocs[0].r_info, 1 | (3 << 25));
        assert!(unchanged.sym_sect.iter().all(|section| section.index() == 0));

        let split = &objects[1];
        assert_eq!(split.sections.len(), 2);
        assert_eq!(split.sections[0].size, 8);
        assert_eq!(split.sections[1].size, 8);
        assert_eq!(split.sym_sect[1].index(), 1);
        assert!(split.sections[0].relocs.is_empty());
        assert_eq!(split.sections[1].relocs[0].r_address, 0);
        assert_eq!(split.sections[1].relocs[0].symbolnum(), 1);
    }

    /// Only strings another object repeats get atoms of their own; an
    /// aligned section still splits at every string.
    #[test]
    fn unique_c_strings_stay_together_around_shared_ones() {
        use super::*;
        use bald_macho_input::parse_bytes;
        use bald_macho_types::{CPU_TYPE_ARM64, MH_MAGIC_64, MH_OBJECT, MH_SUBSECTIONS_VIA_SYMBOLS};

        let object = |data: &'static [u8], strings: &[u8], align_pow2: u32| {
            let mut obj = parse_bytes("strings.o".into(), data).unwrap();
            obj.sections.push(MachoSection {
                segname: bald_macho_section_name::SectionName::literal("__TEXT"),
                sectname: bald_macho_section_name::SectionName::literal("__cstring"),
                addr: 0,
                size: strings.len() as u64,
                offset: 32,
                align_pow2,
                flags: 0x2,
                alignment_offset: 0,
                input_section: InputSectionId::from_u32(0),
                relocs: vec![],
                extras: None,
            });
            obj
        };
        let data = |strings: &[u8]| -> &'static [u8] {
            let mut data = vec![0u8; 32];
            Le::put_at::<u32>(&mut data, 0, MH_MAGIC_64);
            Le::put_at(&mut data, 4, CPU_TYPE_ARM64);
            Le::put_at::<u32>(&mut data, 12, MH_OBJECT);
            Le::put_at::<u32>(&mut data, 24, MH_SUBSECTIONS_VIA_SYMBOLS);
            data.extend_from_slice(strings);
            data.leak()
        };
        let sizes = |object: &MachoObject| object.sections.iter().map(|section| section.size).collect::<Vec<_>>();
        let strings: [&[u8]; 4] = [b"aa\0bb\0cc\0dd\0", b"xx\0bb\0yy\0zz\0", b"pp\0qq\0", b"rr\0ss\0"];
        let mut objects = [
            object(data(strings[0]), strings[0], 0),
            object(data(strings[1]), strings[1], 0),
            object(data(strings[2]), strings[2], 0),
            object(data(strings[3]), strings[3], 4),
        ];
        let candidates =
            bald_test_support_par::par(|par| split_weak_functions_and_shared_strings(par, &mut objects, false));
        // Only the atoms holding "bb" may fold; the rest are unique.
        assert_eq!(candidates, [vec![1], vec![1], vec![], vec![]]);
        assert_eq!(sizes(&objects[0]), [3, 3, 6]);
        assert_eq!(sizes(&objects[1]), [3, 3, 6]);
        assert_eq!(sizes(&objects[2]), [6]);
        assert_eq!(sizes(&objects[3]), [3, 3]);
        assert_eq!(objects[0].sections[1].addr, 3);
        assert_eq!(objects[0].sections[2].offset, 32 + 6);
    }

    /// Without `MH_SUBSECTIONS_VIA_SYMBOLS` only literals are cut, also
    /// where a weak symbol names an exception table.
    #[test]
    fn exception_tables_stay_whole_without_subsections() {
        use super::*;
        use bald_macho_section_name::SectionName;
        use bald_macho_types::{CPU_TYPE_ARM64, MH_MAGIC_64, MH_OBJECT, N_EXT, N_SECT, N_WEAK_DEF, Nlist64};

        let mut data = [0u8; 56];
        Le::put_at::<u32>(&mut data, 0, MH_MAGIC_64);
        Le::put_at(&mut data, 4, CPU_TYPE_ARM64);
        Le::put_at::<u32>(&mut data, 12, MH_OBJECT);
        data[32..40].copy_from_slice(b"abc\0def\0");
        let mut object = bald_macho_input::parse_bytes("tables.o".into(), &data).unwrap();
        let section = |sectname, addr, size, flags, index| MachoSection {
            segname: SectionName::literal("__TEXT"),
            sectname: SectionName::literal(sectname),
            addr,
            size,
            offset: 32 + addr as u32,
            align_pow2: 0,
            flags,
            alignment_offset: 0,
            input_section: InputSectionId::from_u32(index),
            relocs: vec![],
            extras: None,
        };
        object.sections = vec![section("__cstring", 0, 8, 2, 0), section("__gcc_except_tab", 8, 16, 0, 1)];
        object.symbols =
            vec![Nlist64 { n_strx: 0, n_type: N_SECT | N_EXT, n_sect: 2, n_desc: N_WEAK_DEF, n_value: 16 }];
        object.sym_sect = vec![InputSectionId::from_u32(1)];
        let mut objects = [object];
        bald_test_support_par::par(|par| split_icf_atoms(par, &mut objects));
        let sizes: Vec<_> = objects[0].sections.iter().map(|section| section.size).collect();
        assert_eq!(sizes, [4, 4, 16]);
        assert_eq!(objects[0].sym_sect[0].index(), 2);
    }
}
