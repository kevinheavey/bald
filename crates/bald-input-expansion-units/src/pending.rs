//! Private parallel scans; no member unit is published until GNU names certify.

use anyhow::Result;
use bald_input_archive::Member;
use bald_input_archive_index::Index;
use bald_input_scan::{MemberScan, is_bitcode, scan_member_retained};
use bald_input_storage::LinkStorage;
use bald_input_types::LazySym;
use bald_par::ParIteratorExt;
use rayon::prelude::*;
pub(super) enum Disposition<'a> {
    Excluded,
    Unscanned,
    Scanned(MemberScan<'a>),
}

struct Pending<'a> {
    member: Member<'a>,
    offset: bald_input_archive::HeaderOffset,
    disposition: Disposition<'a>,
}

/// The only way to reach construction for indexed inputs is to certify
/// every symbol against a retained native scan or validate the name table.
pub(super) struct Ready<'i, 'a> {
    pending: Vec<Pending<'a>>,
    names: Option<&'i Index<'a>>,
}

impl<'a> Ready<'_, 'a> {
    pub(super) fn expand<T: Send>(
        self,
        par: &bald_par::Par,
        min_len: usize,
        construct: impl Fn(
            &bald_par::Par,
            Member<'a>,
            bald_input_archive::HeaderOffset,
            Disposition<'a>,
            Option<&Index<'a>>,
        ) -> Result<T>
        + Sync
        + Send,
    ) -> Result<Vec<T>> {
        let Self { pending, names } = self;
        let one = |par: &bald_par::Par, p: Pending<'a>| construct(par, p.member, p.offset, p.disposition, names);
        if rayon::current_num_threads() == 1 {
            pending.into_iter().map(|p| one(par, p)).collect()
        } else {
            par.into_iter(pending).with_min_len(min_len).map_par(one).collect()
        }
    }
}

pub(super) fn prepare<'i, 'a>(
    par: &bald_par::Par,
    storage: &'a LinkStorage,
    pairs: bald_input_archive::MemberPairs<'a>,
    (path, index): (&str, &'i Index<'a>),
    rlib: bool,
    min_len: usize,
) -> Result<Ready<'i, 'a>> {
    if index.groups().is_none() {
        anyhow::ensure!(index.validate(par).is_some(), "malformed GNU archive index");
    }
    let pending = pairs
        .with_min_len(min_len)
        .map_par(|par, (member, (offset, _))| {
            let elf = member.data.starts_with(b"\x7fELF");
            let nonrel = elf
                && member.data.get(16..18).is_some_and(|kind| {
                    if member.data[5] == bald_elf_types::ELFDATA2MSB { kind != [0, 1] } else { kind != [1, 0] }
                });
            let disposition = if index.is_empty(par, offset.get()) {
                Disposition::Excluded
            } else if !nonrel && (elf || is_bitcode(member.data)) && !(rlib && member.name.ends_with("(lib.rmeta)")) {
                Disposition::Scanned(scan_member_retained(par, storage, member.name, member.data)?)
            } else {
                Disposition::Unscanned
            };
            Ok(Pending { member, offset, disposition })
        })
        .collect::<Result<Vec<_>>>()?;
    let names = if certify(par, index, &pending) {
        None
    } else {
        anyhow::ensure!(index.validate(par).is_some(), "{path}: malformed GNU archive index");
        Some(index)
    };
    Ok(Ready { pending, names })
}
/// Name tables from this size are compared on the pool.
const PARALLEL: usize = 1 << 18;

fn certify(par: &bald_par::Par, index: &Index<'_>, pending: &[Pending<'_>]) -> bool {
    let pooled = index.bytes().len() >= PARALLEL && rayon::current_num_threads() > 1;
    certify_on(pooled.then_some(par), index, pending)
}
fn certify_on(pool: Option<&bald_par::Par>, index: &Index<'_>, pending: &[Pending<'_>]) -> bool {
    let Some(groups) = index.groups() else {
        return false;
    };
    let scanned = |offset: usize| {
        let at = pending.binary_search_by_key(&offset, |pending| pending.offset.get()).ok()?;
        let record = &pending[at];
        match &record.disposition {
            Disposition::Scanned(scan) if !scan.is_lto() => Some((record, scan)),
            Disposition::Scanned(_) | Disposition::Excluded | Disposition::Unscanned => None,
        }
    };
    let mut bytes = index.bytes();
    let Some(par) = pool else {
        for (offset, rows) in groups {
            let Some(rest) = scanned(*offset).and_then(|(record, scan)| group(record, scan, bytes, rows.len())) else {
                return false;
            };
            bytes = rest;
        }
        // Each declared row consumed exactly one native non-NUL name and its
        // NUL. Trailing bytes beyond the header count retain GNU's old treatment.
        return true;
    };
    // A member's names are consecutive, so their lengths say where each
    // member's part of the table starts.
    let Some(lengths): Option<Vec<usize>> = par
        .iter(groups)
        .map(|(offset, _)| {
            let (_, scan) = scanned(*offset)?;
            Some(scan.symbols.lazy().iter().filter_map(defined).map(|name| name.len() + 1).sum())
        })
        .collect()
    else {
        return false;
    };
    let mut parts = Vec::with_capacity(groups.len());
    for ((offset, rows), length) in groups.iter().zip(lengths) {
        let Some((part, rest)) = bytes.split_at_checked(length) else { return false };
        parts.push((*offset, rows.len(), part));
        bytes = rest;
    }
    par.iter(&parts).all(|&(offset, rows, part)| {
        scanned(offset).and_then(|(record, scan)| group(record, scan, part, rows)).is_some_and(<[u8]>::is_empty)
    })
}
/// The name an archive index lists for a symbol.
fn defined<'a>(symbol: &LazySym<'a>) -> Option<&'a [u8]> {
    match *symbol {
        LazySym::Def(name) | LazySym::StrongDef(name) | LazySym::Common(name) => Some(name),
        LazySym::StrongUndef(_) | LazySym::WeakUndef(_) => None,
    }
}
#[inline(always)]
fn group<'a>(record: &Pending<'_>, scan: &MemberScan<'_>, mut bytes: &'a [u8], expected: usize) -> Option<&'a [u8]> {
    let mut count = 0;
    for symbol in scan.symbols.lazy() {
        let Some(name) = defined(symbol) else { continue };
        let (prefix, rest) = bytes.split_at_checked(name.len() + 1)?;
        let data = record.member.data;
        let start = name.as_ptr().addr().checked_sub(data.as_ptr().addr())?;
        let encoded = data.get(start..)?.get(..prefix.len())?;
        if encoded.last() != Some(&0) || !equal(encoded, prefix) {
            return None;
        }
        bytes = rest;
        count += 1;
    }
    (count == expected).then_some(bytes)
}
#[inline(always)]
fn equal(left: &[u8], right: &[u8]) -> bool {
    let length = left.len();
    if length > 16 {
        // Keep a single final byte from forcing another libc SIMD block.
        if length > 32 && length % 32 == 1 {
            return left[length - 1] == right[length - 1] && left[..length - 1] == right[..length - 1];
        }
        return left == right;
    }
    if length >= 8 {
        left.first_chunk::<8>() == right.first_chunk::<8>() && left.last_chunk::<8>() == right.last_chunk::<8>()
    } else if length >= 4 {
        left.first_chunk::<4>() == right.first_chunk::<4>() && left.last_chunk::<4>() == right.last_chunk::<4>()
    } else {
        left == right
    }
}

#[cfg(test)]
fn header() -> bald_input_archive::HeaderOffset {
    use bald_input_archive::lto::{LiteralName, parts};
    let storage = bald_input_storage::LinkStorage::new();
    let name = storage.retain("a(member)".to_owned()).as_str();
    storage.note_lto_archive_member(name, 1, 64);
    parts(LiteralName(name), 1).unwrap().2
}

#[cfg(test)]
fn certify_alone(index: &Index<'_>, pending: &[Pending<'_>]) -> bool {
    let serial = certify_on(None, index, pending);
    assert_eq!(serial, bald_test_support_par::par(|par| certify_on(Some(par), index, pending)));
    serial
}

#[cfg(test)]
mod tests {
    use super::{Disposition, Pending, certify_alone, equal};
    use bald_input_archive::Member;
    use bald_input_archive_index::Index;
    use bald_input_scan::MemberScan;
    use bald_input_types::{GsymMeta, LazySym};
    #[test]
    fn cached_rows_certify_arbitrary_native_offsets_and_reject_every_bad_group() {
        let data = b"\0left\0right\0";
        let symbols =
            [LazySym::StrongDef(&data[6..11]), LazySym::StrongUndef(b"outside"), LazySym::StrongDef(&data[1..5])];
        let mut metadata = [GsymMeta { len: 0, flags: 0, h: 0, c: 0 }; 3];
        metadata[0].flags = GsymMeta::PLAIN_NATIVE_MEMBER;
        let scan = MemberScan {
            symbols: bald_input_types::MemberSymbols::checked(&symbols, &metadata),
            summary: bald_input_scan::Summary::Native,
            has_deplibs: false,
            has_object_only: false,
        };
        for (names, count, offset, accepted) in [
            (b"right\0left\0".as_slice(), 2u32, 64u32, true),
            (b"right\0other\0", 2, 64, false),
            (b"right\0left\0extra\0", 3, 64, false),
            (b"right\0left\0", 2, 80, false),
            (b"left\0right\0", 2, 64, false),
        ] {
            let mut bytes = count.to_be_bytes().to_vec();
            for _ in 0..count {
                bytes.extend(offset.to_be_bytes());
            }
            bytes.extend(names);
            let index = bald_test_support_par::par(|par| Index::parse(par, &bytes, false)).unwrap();
            let records = [Pending {
                member: Member { name: "a(member)", data },
                offset: super::header(),
                disposition: Disposition::Scanned(scan),
            }];
            assert_eq!(certify_alone(&index, &records), accepted, "{names:?}");
            if accepted {
                // Even a certified plain name must include its NUL in this member.
                for truncated in [&data[..11], &data[6..]] {
                    let pending = Pending {
                        member: Member { name: "a(member)", data: truncated },
                        offset: super::header(),
                        disposition: Disposition::Scanned(scan),
                    };
                    assert!(!certify_alone(&index, &[pending]));
                }
            }
            for disposition in [
                Disposition::Excluded,
                Disposition::Unscanned,
                Disposition::Scanned(MemberScan { summary: bald_input_scan::Summary::KnownLto, ..scan }),
            ] {
                let pending =
                    Pending { member: Member { name: "a(member)", data }, offset: super::header(), disposition };
                assert!(!certify_alone(&index, &[pending]));
            }
        }
        let unproven = [GsymMeta { len: 0, flags: 0, h: 0, c: 0 }; 3];
        let scan = MemberScan { symbols: bald_input_types::MemberSymbols::checked(&symbols, &unproven), ..scan };
        let bytes = [1u32.to_be_bytes().as_slice(), 64u32.to_be_bytes().as_slice(), b"right\0"].concat();
        let index = bald_test_support_par::par(|par| Index::parse(par, &bytes, false)).unwrap();
        assert!(!certify_alone(
            &index,
            &[Pending {
                member: Member { name: "a(member)", data },
                offset: super::header(),
                disposition: Disposition::Scanned(scan)
            }]
        ));
    }
    #[test]
    fn encoded_equality_is_exact_at_every_word_and_long_name_boundary() {
        for length in 0..=513 {
            let bytes: Vec<u8> = (0..length).map(|i| ((i * 73 + length) % 256) as u8).collect();
            assert!(equal(&bytes, &bytes));
            for at in 0..length {
                let mut changed = bytes.clone();
                changed[at] ^= 0x80;
                assert!(!equal(&bytes, &changed), "length {length} byte {at}");
            }
        }
    }
}

#[cfg(test)]
mod native_tests {
    use super::{Disposition, Pending, certify_alone};
    use bald_binary_read::endian::{ByteOrder, Le};
    use bald_input_archive::Member;
    use bald_input_archive_index::Index;
    use bald_input_scan::scan_member_retained;
    use bald_input_storage::LinkStorage;
    use bald_input_types::{GsymMeta, LazySym};
    fn object(name: &[u8], info: u8, section: u16) -> Vec<u8> {
        let names = b"\0.text\0.strtab\0.symtab\0.shstrtab\0.group\0";
        let text = 64 + 6 * 64;
        let strings = text + 1;
        let symbols = (strings + name.len() + 2 + 7) & !7;
        let shstr = symbols + 48;
        let group = (shstr + names.len() + 3) & !3;
        let mut data = vec![0; group + 8];
        data[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
        Le::put_at(&mut data, 16, 1u16);
        Le::put_at(&mut data, 18, 62u16);
        Le::put_at(&mut data, 20, 1u32);
        Le::put_at(&mut data, 40, 64u64);
        for (at, value) in [(52, 64u16), (58, 64), (60, 6), (62, 4)] {
            Le::put_at::<u16>(&mut data, at, value);
        }
        data[text] = 0xc3;
        data[strings + 1..strings + 1 + name.len()].copy_from_slice(name);
        Le::put_at(&mut data, symbols + 24, 1u32);
        data[symbols + 28] = info;
        Le::put_at::<u16>(&mut data, symbols + 30, section);
        data[shstr..shstr + names.len()].copy_from_slice(names);
        Le::put_at(&mut data, group, 1u32);
        Le::put_at(&mut data, group + 4, 1u32);
        let grouped = info >> 4 == 2;
        for (i, nm, kind, flags, at, size, link, first, entry) in [
            (1, 1u32, 1u32, if grouped { 518u64 } else { 6 }, text, 1, 0u32, 0u32, 0u64),
            (2, 7, 3, 0, strings, name.len() + 2, 0, 0, 0),
            (3, 15, 2, 0, symbols, 48, 2, 1, 24),
            (4, 23, 3, 0, shstr, names.len(), 0, 0, 0),
            (5, 33, if grouped { 17 } else { 0 }, 0, group, 8, 3, 1, 4),
        ] {
            let h = 64 + i * 64;
            Le::put_at::<u32>(&mut data, h, nm);
            Le::put_at::<u32>(&mut data, h + 4, kind);
            Le::put_at::<u64>(&mut data, h + 8, flags);
            Le::put_at(&mut data, h + 24, at as u64);
            Le::put_at(&mut data, h + 32, size as u64);
            Le::put_at::<u32>(&mut data, h + 40, link);
            Le::put_at::<u32>(&mut data, h + 44, first);
            Le::put_at::<u64>(&mut data, h + 56, entry);
        }
        data
    }
    #[test]
    fn native_weak_comdat_common_and_version_metadata_survive_exact_proof() {
        for (name, info, section) in [(b"weak".as_slice(), 0x22, 1), (b"weak@@VER", 0x22, 1), (b"common", 0x11, 0xfff2)]
        {
            let data = object(name, info, section);
            let storage = LinkStorage::new();
            let scan =
                bald_test_support_par::par(|par| scan_member_retained(par, &storage, "native.o", &data)).unwrap();
            let row = scan.symbols.metadata()[0];
            let before = (row.len, row.flags, row.h, row.c);
            assert_eq!(row.flags & GsymMeta::PLAIN_NATIVE_MEMBER, 0);
            if info == 0x22 {
                assert_ne!(row.flags & GsymMeta::GROUPED_DEFINITION, 0);
            }
            if name == b"weak@@VER" {
                assert_ne!(row.flags & GsymMeta::DEFAULT_VERSION, 0);
            }
            let mut bytes = [1u32.to_be_bytes(), 64u32.to_be_bytes()].concat();
            bytes.extend(name);
            bytes.push(0);
            let index = bald_test_support_par::par(|par| Index::parse(par, &bytes, false)).unwrap();
            let records = [Pending {
                member: Member { name: "a(native.o)", data: &data },
                offset: super::header(),
                disposition: Disposition::Scanned(scan),
            }];
            assert!(certify_alone(&index, &records));
            let row = scan.symbols.metadata()[0];
            assert_eq!((row.len, row.flags, row.h, row.c), before);
            assert!(matches!(scan.symbols.rows()[0], LazySym::Def(_) | LazySym::Common(_)));
            let outside = [if matches!(scan.symbols.rows()[0], LazySym::Def(_)) {
                LazySym::Def(b"outside")
            } else {
                LazySym::Common(b"outside")
            }];
            let fake = bald_input_scan::MemberScan {
                symbols: bald_input_types::MemberSymbols::checked(&outside, scan.symbols.metadata()),
                ..scan
            };
            let bytes = [1u32.to_be_bytes().as_slice(), 64u32.to_be_bytes().as_slice(), b"outside\0"].concat();
            let index = bald_test_support_par::par(|par| Index::parse(par, &bytes, false)).unwrap();
            assert!(!certify_alone(
                &index,
                &[Pending {
                    member: Member { name: "a(native.o)", data: &data },
                    offset: super::header(),
                    disposition: Disposition::Scanned(fake),
                }]
            ));
        }
    }
}
