use anyhow::{Context, Result, bail};
#[cfg(test)]
use bald_macho_types::MH_MAGIC_64;
use bald_macho_types::{CPU_SUBTYPE_ARM64_ALL, CPU_SUBTYPE_X86_64_ALL, CPU_TYPE_ARM64, CPU_TYPE_X86_64};

const FAT_MAGIC: u32 = 0xcafe_babe;
const FAT_MAGIC_64: u32 = 0xcafe_babf;
/// Capability bits (pointer auth, etc.) — not part of a subtype's identity.
const CPU_SUBTYPE_MASK: i32 = 0xff00_0000u32 as i32;

fn be32(data: &[u8], off: usize) -> Result<u32> {
    bald_binary_read::read_u32_be(data, off).with_context(|| format!("truncated universal header at {off:#x}"))
}

#[derive(Clone, Copy)]
enum IndexFormat {
    Fat32,
    Fat64,
}
impl IndexFormat {
    fn from_magic(magic: u32) -> Option<Self> {
        match magic {
            FAT_MAGIC => Some(Self::Fat32),
            FAT_MAGIC_64 => Some(Self::Fat64),
            _ => None,
        }
    }

    fn stride(self) -> usize {
        match self {
            Self::Fat32 => 20,
            Self::Fat64 => 32,
        }
    }

    /// The width of a slice's offset and size.
    fn word(self) -> usize {
        match self {
            Self::Fat32 => 4,
            Self::Fat64 => 8,
        }
    }
}

/// Does this begin with a universal-file magic?
///
/// 0xcafebabe is also the magic of a Java class file, which is why this is a
/// hint and not a verdict: everything `fat_slice` reads afterwards is
/// bounds-checked, so a misidentified file produces an error naming the file
/// rather than a panic or a wrong slice.
pub fn is_fat(data: &[u8]) -> bool {
    data.len() >= 8 && bald_binary_read::read_u32_be(data, 0).and_then(IndexFormat::from_magic).is_some()
}

pub fn cputype_name(ct: i32) -> String {
    match ct {
        CPU_TYPE_ARM64 => "arm64".to_string(),
        bald_macho_types::CPU_TYPE_ARM => "armv7".to_string(),
        CPU_TYPE_X86_64 => "x86_64".to_string(),
        other => format!("cputype {other}"),
    }
}

/// The slice of a universal file built for `cputype`.
///
/// Where several slices share a cputype (arm64 and arm64e; x86_64 and the
/// Haswell x86_64h), the baseline subtype wins — arm64e is a different ABI,
/// and x86_64h assumes instructions the baseline target may not have. Any
/// other matching slice is taken only if the baseline one is absent.
pub fn fat_slice<'a>(name: &str, data: &'a [u8], cputype: i32) -> Result<&'a [u8]> {
    fat_slice_for(name, data, cputype, None)
}

/// `fat_slice`, preferring the `cpusubtype` slice over the baseline one when
/// the link targets a non-baseline ABI: an arm64e link takes an archive's
/// arm64e objects, falling back to arm64 only if the file has none.
pub fn fat_slice_for<'a>(name: &str, data: &'a [u8], cputype: i32, cpusubtype: Option<i32>) -> Result<&'a [u8]> {
    match select_slice(name, data, cputype, cpusubtype)? {
        Ok(slice) => Ok(slice),
        Err(why) => bail!("{why}"),
    }
}

/// [`fat_slice_for`], with a universal file that has no slice for the target
/// told apart: `Ok(Err(message))`, which ld64 and ld64.lld skip with that
/// warning.
pub fn select_slice<'a>(
    name: &str,
    data: &'a [u8],
    cputype: i32,
    cpusubtype: Option<i32>,
) -> Result<std::result::Result<&'a [u8], String>> {
    let format =
        IndexFormat::from_magic(be32(data, 0)?).with_context(|| format!("{name}: invalid universal-file magic"))?;
    let nfat = be32(data, 4)? as usize;
    // A real universal file holds a handful of slices. The cap stops a corrupt
    // (or merely misidentified) header from spinning a huge loop before the
    // per-entry bounds checks below reject it.
    if nfat > 64 {
        bail!("{name}: not a usable universal file ({nfat} slices claimed)");
    }
    let want = Wanted { cputype, subtype: wanted_subtype(cputype, cpusubtype) };
    let found = choose(data, format, nfat, want).map_err(|why| match why {
        Refused::Table => anyhow::anyhow!("{name}: truncated universal architecture table"),
        Refused::Overlap => anyhow::anyhow!("{name}: universal slice overlaps its index or is empty"),
        Refused::Slice => anyhow::anyhow!("{name}: truncated universal slice"),
    })?;
    if let Some((start, end)) = found {
        return Ok(Ok(&data[start..end]));
    }
    Ok(Err(missing(name, data, format, nfat, cputype)?))
}

/// The message for a file without a slice for the target.
#[cold]
fn missing(name: &str, data: &[u8], format: IndexFormat, nfat: usize, cputype: i32) -> Result<String> {
    let present = (0..nfat)
        .map(|index| Ok(cputype_name(be32(data, 8 + index * format.stride())? as i32)))
        .collect::<Result<Vec<_>>>()?;
    Ok(format!(
        "{name}: ignoring file because it is universal ({}) but does not contain the {} architecture",
        if present.is_empty() { "none".to_string() } else { present.join(", ") },
        cputype_name(cputype),
    ))
}

/// The subtype whose slice a link takes first.
fn wanted_subtype(cputype: i32, cpusubtype: Option<i32>) -> i32 {
    match (cpusubtype, cputype) {
        (Some(sub), _) => sub & !CPU_SUBTYPE_MASK,
        (None, CPU_TYPE_ARM64) => CPU_SUBTYPE_ARM64_ALL,
        (None, bald_macho_types::CPU_TYPE_ARM) => bald_macho_types::CPU_SUBTYPE_ARM_V7,
        (None, CPU_TYPE_X86_64) => CPU_SUBTYPE_X86_64_ALL,
        (None, _) => 0,
    }
}

#[derive(Clone, Copy)]
struct Wanted {
    cputype: i32,
    subtype: i32,
}

/// Why no slice of a universal file can be used.
enum Refused {
    Table,
    Overlap,
    Slice,
}

/// The start and end of the first of `count` slices with the wanted CPU type
/// and subtype, or else of the first with that CPU type.
fn choose(
    data: &[u8],
    format: IndexFormat,
    count: usize,
    want: Wanted,
) -> std::result::Result<Option<(usize, usize)>, Refused> {
    let first = 8 + count * format.stride();
    if data.len() < first {
        return Err(Refused::Table);
    }
    let mut fallback = None;
    let mut index = 0;
    while index < count {
        let entry = 8 + index * format.stride();
        let cputype = bald_binary_read::read_u32_be(data, entry).ok_or(Refused::Table)? as i32;
        let subtype = bald_binary_read::read_u32_be(data, entry + 4).ok_or(Refused::Table)? as i32;
        if cputype == want.cputype {
            let slice = span(data, format, entry + 8, first)?;
            if subtype & !CPU_SUBTYPE_MASK == want.subtype {
                return Ok(Some(slice));
            }
            if fallback.is_none() {
                fallback = Some(slice);
            }
        }
        index += 1;
    }
    Ok(fallback)
}

/// The start and end of the slice whose offset and size are at `at`. It has to
/// be behind `first`, the end of the index.
fn span(data: &[u8], format: IndexFormat, at: usize, first: usize) -> std::result::Result<(usize, usize), Refused> {
    let start = coordinate(data, format, at)?;
    let size = coordinate(data, format, at + format.word())?;
    if start < first || size == 0 {
        return Err(Refused::Overlap);
    }
    let end = start.checked_add(size).ok_or(Refused::Slice)?;
    if end > data.len() { Err(Refused::Slice) } else { Ok((start, end)) }
}

fn coordinate(data: &[u8], format: IndexFormat, at: usize) -> std::result::Result<usize, Refused> {
    match format {
        IndexFormat::Fat32 => Ok(bald_binary_read::read_u32_be(data, at).ok_or(Refused::Table)? as usize),
        IndexFormat::Fat64 => {
            let value = bald_binary_read::read_u64_be(data, at).ok_or(Refused::Table)?;
            usize::try_from(value).map_err(|_| Refused::Slice)
        }
    }
}

/// A dylib's (or, for a bundle loader, an executable's) image for the
/// target, out of a universal file if it is in one.
pub fn dylib_slice<'a, const EXECUTABLE: bool>(
    name: &str,
    whole: &'a [u8],
    cputype: i32,
    subtype: Option<i32>,
) -> Result<&'a [u8]> {
    let data = if is_fat(whole) { fat_slice_for(name, whole, cputype, subtype)? } else { whole };
    let kind = bald_macho_read::filetype(data);
    if !matches!(kind, bald_macho_types::MH_DYLIB | bald_macho_types::MH_DYLIB_STUB)
        && !(EXECUTABLE && matches!(kind, bald_macho_types::MH_EXECUTE | bald_macho_types::MH_BUNDLE))
    {
        bail!("{name}: not a Mach-O {}", if EXECUTABLE { "executable" } else { "dylib" });
    }
    Ok(data)
}

#[cfg(test)]
mod fat_tests {
    use super::*;
    use bald_binary_read::endian::{Be, ByteOrder};

    const CPU_SUBTYPE_ARM64E: i32 = 2;
    const CPU_SUBTYPE_X86_64_H: i32 = 8;

    /// Assemble a universal file from (cputype, cpusubtype, payload) slices.
    fn fat(magic64: bool, slices: &[(i32, i32, &[u8])]) -> Vec<u8> {
        let magic = if magic64 { FAT_MAGIC_64 } else { FAT_MAGIC };
        let mut out = Vec::new();
        out.extend_from_slice(&magic.to_be_bytes());
        out.extend_from_slice(&(slices.len() as u32).to_be_bytes());
        // Payloads start past any index this builder produces.
        let mut off = 0x1000usize;
        let mut placed = Vec::new();
        for (ct, sub, data) in slices {
            out.extend_from_slice(&ct.to_be_bytes());
            out.extend_from_slice(&sub.to_be_bytes());
            if magic64 {
                out.extend_from_slice(&(off as u64).to_be_bytes());
                out.extend_from_slice(&(data.len() as u64).to_be_bytes());
                out.extend_from_slice(&14u32.to_be_bytes()); // align
                out.extend_from_slice(&0u32.to_be_bytes()); // reserved
            } else {
                out.extend_from_slice(&(off as u32).to_be_bytes());
                out.extend_from_slice(&(data.len() as u32).to_be_bytes());
                out.extend_from_slice(&14u32.to_be_bytes()); // align
            }
            placed.push((off, *data));
            off += data.len();
        }
        out.resize(off, 0);
        for (o, d) in placed {
            out[o..o + d.len()].copy_from_slice(d);
        }
        out
    }

    #[test]
    fn universal_slice_is_chosen_by_cputype_not_by_position() {
        let f = fat(
            false,
            &[(CPU_TYPE_X86_64, CPU_SUBTYPE_X86_64_ALL, b"intel"), (CPU_TYPE_ARM64, CPU_SUBTYPE_ARM64_ALL, b"apple")],
        );
        assert!(is_fat(&f));
        assert_eq!(fat_slice("u", &f, CPU_TYPE_ARM64).unwrap(), b"apple");
        assert_eq!(fat_slice("u", &f, CPU_TYPE_X86_64).unwrap(), b"intel");
    }

    #[test]
    fn universal_slice_prefers_the_baseline_subtype_in_either_order() {
        // arm64e is a different ABI and x86_64h assumes Haswell: picking one
        // because it came first in the index would be silently wrong, so the
        // order must not matter. libclang_rt.osx.a ships both pairs.
        let pac = (CPU_TYPE_ARM64, CPU_SUBTYPE_ARM64E, &b"pac"[..]);
        let base = (CPU_TYPE_ARM64, CPU_SUBTYPE_ARM64_ALL, &b"base"[..]);
        let e_first = fat(false, &[pac, base]);
        let base_first = fat(false, &[base, pac]);
        assert_eq!(fat_slice("u", &e_first, CPU_TYPE_ARM64).unwrap(), b"base");
        assert_eq!(fat_slice("u", &base_first, CPU_TYPE_ARM64).unwrap(), b"base");
        let f = fat(
            false,
            &[
                (CPU_TYPE_X86_64, CPU_SUBTYPE_X86_64_H, &b"haswell"[..]),
                (CPU_TYPE_X86_64, CPU_SUBTYPE_X86_64_ALL, &b"base"[..]),
            ],
        );
        assert_eq!(fat_slice("u", &f, CPU_TYPE_X86_64).unwrap(), b"base");
    }

    #[test]
    fn a_non_baseline_target_prefers_its_own_slice() {
        let pac = (CPU_TYPE_ARM64, CPU_SUBTYPE_ARM64E, &b"pac"[..]);
        let base = (CPU_TYPE_ARM64, CPU_SUBTYPE_ARM64_ALL, &b"base"[..]);
        let both = fat(false, &[base, pac]);
        let arm64e = Some(CPU_SUBTYPE_ARM64E);
        assert_eq!(fat_slice_for("u", &both, CPU_TYPE_ARM64, arm64e).unwrap(), b"pac");
        let only_base = fat(false, &[base]);
        assert_eq!(fat_slice_for("u", &only_base, CPU_TYPE_ARM64, arm64e).unwrap(), b"base");
    }

    #[test]
    fn universal_slice_falls_back_to_a_nonbaseline_subtype() {
        // Only arm64e present: taking it beats refusing to link.
        let f = fat(false, &[(CPU_TYPE_ARM64, CPU_SUBTYPE_ARM64E, &b"pac"[..])]);
        assert_eq!(fat_slice("u", &f, CPU_TYPE_ARM64).unwrap(), b"pac");
    }

    #[test]
    fn universal_slice_reads_the_64_bit_index_form() {
        let f = fat(
            true,
            &[
                (CPU_TYPE_X86_64, CPU_SUBTYPE_X86_64_ALL, &b"intel"[..]),
                (CPU_TYPE_ARM64, CPU_SUBTYPE_ARM64_ALL, &b"apple"[..]),
            ],
        );
        assert!(is_fat(&f));
        assert_eq!(fat_slice("u", &f, CPU_TYPE_ARM64).unwrap(), b"apple");
    }

    #[test]
    fn the_magic_controls_entry_stride_and_coordinate_width() {
        for (wide, stride) in [(false, 20), (true, 32)] {
            let mut file = fat(wide, &[(CPU_TYPE_ARM64, CPU_SUBTYPE_ARM64_ALL, b"x")]);
            let err = fat_slice("u", &file[..8 + stride - 1], CPU_TYPE_ARM64).unwrap_err();
            assert!(err.to_string().contains("truncated universal architecture table"));
            if wide {
                Be::put_at::<u64>(&mut file, 16, (1u64 << 32) + 0x1000);
                assert!(
                    fat_slice("u", &file, CPU_TYPE_ARM64)
                        .unwrap_err()
                        .to_string()
                        .contains("truncated universal slice")
                );
            }
        }
    }

    #[test]
    fn universal_file_without_the_target_arch_names_what_it_has() {
        let f = fat(false, &[(CPU_TYPE_X86_64, CPU_SUBTYPE_X86_64_ALL, &b"intel"[..])]);
        let e = fat_slice("lib.a", &f, CPU_TYPE_ARM64).unwrap_err().to_string();
        // The message must say what is missing AND what the file holds.
        assert!(e.contains("lib.a") && e.contains("arm64") && e.contains("x86_64"), "{e}");
    }

    /// A slice starts wherever the index says — including at an ODD offset,
    /// so nothing downstream may assume the header is 4-byte aligned.
    #[test]
    fn a_slice_at_an_odd_offset_is_read_not_panicked_on() {
        let f = bald_test_support_codecs::fixtures::odd_macho_object();

        let s = fat_slice("odd.a", &f, CPU_TYPE_ARM64).unwrap();
        // If this were even, the test would prove nothing.
        assert_eq!(s.as_ptr() as usize % 4, 1, "the slice must actually be misaligned");
        assert_eq!(&s[..4], &MH_MAGIC_64.to_le_bytes());
    }

    /// A malformed universal header must error, never panic: these files come
    /// off the command line, and this crate is fuzzed.
    #[test]
    fn a_lying_universal_header_errors_instead_of_panicking() {
        // Slice offset/size past the end of the file.
        let mut f = fat(false, &[(CPU_TYPE_ARM64, CPU_SUBTYPE_ARM64_ALL, &b"apple"[..])]);
        Be::put_at::<u32>(&mut f, 8 + 8, 0xffff_0000u32);
        assert!(fat_slice("u", &f, CPU_TYPE_ARM64).is_err());

        // An index claiming more slices than any real file has.
        let mut f = fat(false, &[(CPU_TYPE_ARM64, CPU_SUBTYPE_ARM64_ALL, &b"apple"[..])]);
        Be::put_at::<u32>(&mut f, 4, 0xffff_ffffu32);
        assert!(fat_slice("u", &f, CPU_TYPE_ARM64).is_err());

        // Truncated to the magic alone, and to nothing.
        assert!(fat_slice("u", &FAT_MAGIC.to_be_bytes(), CPU_TYPE_ARM64).is_err());
        assert!(fat_slice("u", &[], CPU_TYPE_ARM64).is_err());

        // 0xcafebabe is also a Java class file's magic. It must be rejected,
        // not mistaken for a slice index.
        let mut java = vec![0xca, 0xfe, 0xba, 0xbe, 0, 0, 0, 52];
        java.extend_from_slice(&[0u8; 64]);
        assert!(fat_slice("Foo.class", &java, CPU_TYPE_ARM64).is_err());
    }
    #[test]
    fn selection_does_not_hide_a_truncated_architecture_table() {
        let mut image = fat(false, &[(CPU_TYPE_ARM64, CPU_SUBTYPE_ARM64_ALL, b"apple")]);
        Be::put_at(&mut image, 4, 64u32);
        image.truncate(28);
        Be::put_at(&mut image, 16, 0u32);
        assert!(fat_slice("short-index", &image, CPU_TYPE_ARM64).is_err());
    }

    #[test]
    fn invalid_magic_is_rejected_even_with_a_matching_architecture() {
        let mut image = fat(false, &[(CPU_TYPE_ARM64, CPU_SUBTYPE_ARM64_ALL, b"apple")]);
        image[..4].fill(0);
        assert!(fat_slice("bad-magic", &image, CPU_TYPE_ARM64).is_err());
    }

    #[test]
    fn slices_cannot_overlap_the_universal_header_or_index() {
        for offset in [0u32, 8, 27] {
            let mut image = fat(false, &[(CPU_TYPE_ARM64, CPU_SUBTYPE_ARM64_ALL, b"apple")]);
            Be::put_at::<u32>(&mut image, 16, offset);
            assert!(fat_slice("overlap", &image, CPU_TYPE_ARM64).is_err());
        }
    }

    #[test]
    fn an_empty_slice_is_not_a_usable_architecture() {
        let image = fat(true, &[(CPU_TYPE_ARM64, CPU_SUBTYPE_ARM64_ALL, b"")]);
        assert!(fat_slice("empty", &image, CPU_TYPE_ARM64).is_err());
    }
}
