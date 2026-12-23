//! Source identity survives parsing without interpreting display-name punctuation.
pub mod native;
use std::borrow::Cow;

/// An archive display name's exact prefix length (zero for ordinary
/// objects), and the input's place in GNU ld's archive scan.
#[derive(Clone, Copy, Debug, Default)]
pub struct Origin {
    archive_name_len: u32,
    rank: u32,
    extraction_order: u32,
}

impl Origin {
    #[inline]
    pub fn extraction_order(self) -> u32 {
        if self.extraction_order & 0x8000_0000 != 0 { self.load_order() } else { 0 }
    }
    pub fn without_load_order(self) -> Self {
        Self { extraction_order: 0, ..self }
    }

    /// Exact native load rank when the extraction shape needs it.
    #[inline]
    pub fn load_order(self) -> u32 {
        self.extraction_order & 0x7fff_ffff
    }
    /// Validate before narrowing a native rank or setting the extraction bit.
    #[inline]
    pub fn try_with_load_order(self, order: usize, extracted: bool) -> Option<Self> {
        if order >= 0x8000_0000 {
            return None;
        }
        Some(Self { extraction_order: order as u32 | if extracted { 0x8000_0000 } else { 0 }, ..self })
    }
    /// Loaded because something asked for a name it defines.
    #[inline]
    pub fn extracted(self) -> bool {
        self.extraction_order & 0x8000_0000 != 0
    }
    /// Extracted, where the link keeps no load order: `extraction_order` stays 0.
    #[inline]
    pub fn with_extracted(self) -> Self {
        Self { extraction_order: self.extraction_order | 0x8000_0000, ..self }
    }
    pub fn loaded_before(self, other: Self) -> bool {
        self.load_order() != 0 && other.load_order() != 0 && self.load_order() < other.load_order()
    }
    #[inline]
    pub fn archive_name_len(self) -> u32 {
        self.archive_name_len & 0x7fff_ffff
    }

    #[inline]
    pub fn with_archive_name_len(self, archive_name_len: u32) -> Self {
        assert!(archive_name_len < 0x8000_0000, "archive name too long");
        Self { archive_name_len: archive_name_len | (self.archive_name_len & 0x8000_0000), ..self }
    }

    /// Native paths use a cold side table without growing hot source records.
    pub fn with_native(mut self, native: bool) -> Self {
        self.archive_name_len = (self.archive_name_len & 0x7fff_ffff) | if native { 0x8000_0000 } else { 0 };
        self
    }
    #[inline]
    pub fn native(self, name: &str) -> Option<std::sync::Arc<native::NativeName>> {
        if self.archive_name_len & 0x8000_0000 == 0 {
            return None;
        }
        native::get(name)
    }
    /// Command-line inputs outside `--start-group` rank in order, one each;
    /// an archive's members share its rank, and so do a group's inputs.
    /// GNU ld can extract an archive member for a reference only from an
    /// archive of the same or a later rank.
    #[inline]
    pub fn rank(self) -> u32 {
        self.rank
    }

    #[inline]
    pub fn with_rank(self, rank: u32) -> Self {
        Self { rank, ..self }
    }
}

/// A filename and the provenance that distinguishes objects from archive members.
#[derive(Clone, Copy)]
pub struct Source<'a> {
    name: &'a str,
    pub origin: Origin,
}

impl Origin {
    #[inline]
    pub fn source(self, name: &str) -> Source<'_> {
        Source { name, origin: self }
    }
}

impl<'a> Source<'a> {
    /// Match the native registry's fallback for an incomplete spelling.
    /// An archive prefix alone never identifies a member.
    #[inline]
    fn archive_member(self) -> Option<(&'a str, &'a str)> {
        let length = self.origin.archive_name_len() as usize;
        if length == 0 {
            return None;
        }
        let (archive, suffix) = self.name.split_at_checked(length)?;
        let member = suffix.strip_prefix('(')?.strip_suffix(')')?;
        Some((archive, member))
    }

    /// The encoded file (or archive) and member names: this link's keys for
    /// grouping and lookup. Decode them, or use [`Self::display_bytes`],
    /// before showing them.
    #[inline]
    pub fn encoded_parts(self) -> (&'a str, Option<&'a str>) {
        match self.archive_member() {
            Some((archive, member)) => (archive, Some(member)),
            None => (self.name, None),
        }
    }
    /// The native archive and member bytes, split by provenance rather than
    /// by display punctuation. UTF-8 names borrow; only native ones decode.
    pub fn native_parts(self) -> (Cow<'a, [u8]>, Option<Cow<'a, [u8]>>) {
        let (archive, member) = self.encoded_parts();
        (bald_input_file_name::decode(archive), member.map(bald_input_file_name::decode))
    }

    /// Borrow cold GNU report spellings while their registry owner is live.
    /// Maps print a member once per section; cloning its path at every row
    /// would make GNU thin-archive maps pay repeatedly for the same name.
    pub fn with_gnu_display_bytes<R>(self, print: impl FnOnce(&[u8]) -> R) -> R {
        if self.origin.archive_name_len() != 0
            && let Some(native) = native::get(self.name)
            && let Some(path) = &native.gnu_thin_name
        {
            return print(path);
        }
        print(&self.display_bytes())
    }

    /// GNU displays a thin member by its opened path rather than archive(member).
    /// This cold lookup is confined to requested reports, never link planning.
    pub fn gnu_display_bytes(self) -> Cow<'a, [u8]> {
        if let Some(native) = native::get(self.name)
            && let Some(path) = &native.gnu_thin_name
        {
            return Cow::Owned(path.clone());
        }
        self.display_bytes()
    }

    /// The bytes GNU ld and LLD print for this input, `archive(member)` for
    /// a member, never the link-internal encoding of a native name.
    pub fn display_bytes(self) -> Cow<'a, [u8]> {
        match self.native_parts() {
            (Cow::Borrowed(_), None | Some(Cow::Borrowed(_))) => self.name.as_bytes().into(),
            (archive, None) => archive,
            (archive, Some(member)) => [&archive[..], b"(", &member, b")"].concat().into(),
        }
    }
}

impl Source<'_> {
    /// Calls `f` with the file (or archive) and member names as native
    /// bytes, which selectors match: never the display spelling or the
    /// link's encoding of a non-UTF-8 name.
    pub fn with_native_parts<R>(self, f: impl FnOnce(&[u8], Option<&[u8]>) -> R) -> R {
        self.with_selector_parts::<false, R>(f)
    }
    /// GNU qualifies thin members by the path opened relative to their archive.
    pub fn with_gnu_selector_parts<R>(self, f: impl FnOnce(&[u8], Option<&[u8]>) -> R) -> R {
        self.with_selector_parts::<true, R>(f)
    }
    fn with_selector_parts<const GNU: bool, R>(self, f: impl FnOnce(&[u8], Option<&[u8]>) -> R) -> R {
        if let Some(native) = self.origin.native(self.name) {
            let (archive, member) = native.parts();
            return f(archive, if GNU { native.gnu_thin_name.as_deref().or(member) } else { member });
        }
        let (archive, member) = self.encoded_parts();
        let member = member.map(bald_input_file_name::decode);
        f(&bald_input_file_name::decode(archive), member.as_deref())
    }
    /// This source kept beyond the input it borrows from.
    pub fn to_owned_source(self) -> OwnedSource {
        OwnedSource { name: self.name.to_owned(), origin: self.origin }
    }
    /// The identity of the exact name buffer this source borrows, for
    /// registries that recorded that buffer.
    pub fn buffer_key(self) -> (usize, usize) {
        (self.name.as_ptr() as usize, self.name.len())
    }
}

/// A [`Source`] that owns its name.
#[derive(Clone, Debug)]
pub struct OwnedSource {
    name: String,
    origin: Origin,
}

impl OwnedSource {
    pub fn source(&self) -> Source<'_> {
        self.origin.source(&self.name)
    }
}

impl<'a> From<&'a str> for Source<'a> {
    #[inline]
    fn from(name: &'a str) -> Self {
        Origin::default().source(name)
    }
}

/// GNU accepts actual archive basenames, rather than library-search aliases:
/// `libfoo.a` or, as GNU ld's `check_excluded_libs` also matches it, `libfoo`.
/// ld.lld (`lld`) compares the basename exactly.
#[inline]
pub fn archive_member_is_excluded(name: &str, archive_name_len: u32, libs: &[String], lld: bool) -> bool {
    if libs.is_empty() || archive_name_len == 0 {
        return false;
    }
    let Some(archive) = name.get(..archive_name_len as usize) else { return false };
    let base = archive.rsplit('/').next().unwrap_or(archive);
    let stem = base.strip_suffix(".a").filter(|_| !lld);
    libs.iter().any(|entry| entry == "ALL" || entry == base || stem == Some(entry.as_str()))
}

const _: [(); 12] = [(); std::mem::size_of::<Origin>()];

#[cfg(test)]
mod tests {
    use super::archive_member_is_excluded;

    #[test]
    fn load_ranks_preserve_extracted_identity() {
        let eager = super::Origin::default().try_with_load_order(1, false).unwrap();
        let extracted = super::Origin::default().try_with_load_order(2, true).unwrap();
        assert_eq!(eager.extraction_order(), 0);
        assert_eq!(extracted.extraction_order(), 2);
        assert!(eager.loaded_before(extracted));
        assert!(!extracted.loaded_before(eager));
        assert!(extracted.extracted() && !eager.extracted());
        let unordered = super::Origin::default().with_extracted();
        assert!(unordered.extracted());
        assert_eq!((unordered.extraction_order(), unordered.load_order()), (0, 0));
    }
    #[test]
    fn source_splits_by_encoded_byte_length() {
        let archive = "λ(lib).a";
        let origin = super::Origin::default().with_archive_name_len(archive.len() as u32);
        assert_eq!(origin.source("λ(lib).a(a(b).o)").encoded_parts(), (archive, Some("a(b).o")));
        assert_eq!(super::Origin::default().source("a(b).o").encoded_parts(), ("a(b).o", None));
    }

    #[test]
    fn incomplete_spelling_cannot_produce_a_member_view() {
        for (name, len) in [("λ.a(o)", 1), ("ab.o", 5), ("a.o", 1), ("a(b", 1)] {
            let source = super::Origin::default().with_archive_name_len(len).source(name);
            assert_eq!(source.encoded_parts(), (name, None));
            assert_eq!(source.native_parts(), (name.as_bytes().into(), None));
            assert!(matches!(source.display_bytes(), std::borrow::Cow::Borrowed(_)));
        }
    }

    #[test]
    fn excluded_library_matches_basename_or_its_stem() {
        let name = "dir/libfoo.a(foo.o)";
        let len = "dir/libfoo.a".len() as u32;
        let excluded = |entry: &str| archive_member_is_excluded(name, len, &[entry.to_string()], false);
        assert!(excluded("libfoo.a"));
        assert!(excluded("libfoo"));
        assert!(excluded("ALL"));
        assert!(!excluded("foo"));
        assert!(!excluded("libfo"));
        assert!(!excluded("libfoo."));
    }

    #[test]
    fn lld_excluded_library_matches_the_exact_basename() {
        let excluded = |name: &str, entry: &str| {
            let len = name.find('(').unwrap() as u32;
            archive_member_is_excluded(name, len, &[entry.to_string()], true)
        };
        assert!(excluded("dir/libfoo.a(foo.o)", "libfoo.a"));
        assert!(excluded("dir/libfoo.a(foo.o)", "ALL"));
        assert!(!excluded("dir/libfoo.a(foo.o)", "libfoo"));
        assert!(excluded("dir/libfoo(foo.o)", "libfoo"));
    }

    #[test]
    fn display_bytes_split_by_provenance_and_decode_native_parts() {
        use super::Origin;
        let object = Origin::default().source("x(y)");
        assert_eq!(object.native_parts(), (b"x(y)".as_slice().into(), None));
        let member = Origin::default().with_archive_name_len(5).source("lib.a(a(b).o)");
        let (archive, name) = member.native_parts();
        assert_eq!((&*archive, name.as_deref()), (&b"lib.a"[..], Some(&b"a(b).o"[..])));
        assert!(matches!(member.display_bytes(), std::borrow::Cow::Borrowed(_)));
        let raw = bald_input_file_name::encode(b"c\xff.o");
        let decoy = "lib.a(c\u{fffd}.o)";
        let joined = format!("lib.a({raw})");
        let source = |name| Origin::default().with_archive_name_len(5).source(name);
        assert_eq!(&*source(&joined).display_bytes(), b"lib.a(c\xff.o)");
        assert_ne!(source(&joined).display_bytes(), source(decoy).display_bytes());
        let archive = bald_input_file_name::encode(b"l\xff.a");
        let joined = format!("{archive}(m.o)");
        let source = Origin::default().with_archive_name_len(archive.len() as u32).source(&joined);
        assert_eq!(&*source.display_bytes(), b"l\xff.a(m.o)");
    }
}
