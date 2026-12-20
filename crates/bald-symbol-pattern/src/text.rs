//! Names as scripts spell them: owned bytes, or a span of a large script
//! that stays mapped, so its hundreds of thousands of names are not copied.
use std::sync::Arc;

/// The mapping that owns a script's bytes. Each worker puts a clone in
/// its own `Arc` so taking a span only updates that worker's reference count.
/// Align the allocation to keep this frequently incremented count off
/// cache lines read by other workers. Only the per-run owner grows. Each
/// name still stores one pointer and a start and length.
#[derive(Clone)]
#[repr(align(64))]
pub struct Segment(Arc<memmap2::Mmap>);

impl Segment {
    pub fn new(mapping: Arc<memmap2::Mmap>) -> Self {
        Self(mapping)
    }
    #[inline]
    pub fn bytes(&self) -> &[u8] {
        &self.0
    }
}

#[derive(Clone)]
enum Repr {
    Owned(Box<[u8]>),
    Shared { segment: Arc<Segment>, start: u32, len: u32 },
}

/// A name's bytes, owned or shared with its script.
#[derive(Clone)]
pub struct Text(Repr);

impl Text {
    /// `segment[start..start + len]`, or a copy if it is out of a span's reach.
    #[inline]
    pub fn shared(segment: &Arc<Segment>, start: usize, len: usize) -> Self {
        let bytes = &segment.bytes()[start..start + len];
        match (u32::try_from(start), u32::try_from(len)) {
            (Ok(start), Ok(len)) => Text(Repr::Shared { segment: segment.clone(), start, len }),
            _ => Text::from(bytes),
        }
    }
    pub fn as_slice(&self) -> &[u8] {
        self
    }
    pub fn into_vec(self) -> Vec<u8> {
        match self.0 {
            Repr::Owned(bytes) => bytes.into_vec(),
            Repr::Shared { .. } => self.to_vec(),
        }
    }
}

impl Default for Text {
    fn default() -> Self {
        Text(Repr::Owned(Box::default()))
    }
}

impl std::ops::Deref for Text {
    type Target = [u8];
    #[inline]
    fn deref(&self) -> &[u8] {
        match &self.0 {
            Repr::Owned(bytes) => bytes,
            Repr::Shared { segment, start, len } => &segment.bytes()[*start as usize..][..*len as usize],
        }
    }
}

impl From<&[u8]> for Text {
    fn from(bytes: &[u8]) -> Self {
        Text(Repr::Owned(bytes.into()))
    }
}
impl<const N: usize> From<&[u8; N]> for Text {
    fn from(bytes: &[u8; N]) -> Self {
        Text::from(bytes.as_slice())
    }
}
impl From<&str> for Text {
    fn from(text: &str) -> Self {
        Text::from(text.as_bytes())
    }
}
impl From<Vec<u8>> for Text {
    fn from(bytes: Vec<u8>) -> Self {
        Text(Repr::Owned(bytes.into_boxed_slice()))
    }
}
impl From<String> for Text {
    fn from(text: String) -> Self {
        Text::from(text.into_bytes())
    }
}

impl PartialEq for Text {
    fn eq(&self, other: &Self) -> bool {
        **self == **other
    }
}
impl Eq for Text {}
impl PartialEq<[u8]> for Text {
    fn eq(&self, other: &[u8]) -> bool {
        **self == *other
    }
}
impl PartialEq<str> for Text {
    fn eq(&self, other: &str) -> bool {
        **self == *other.as_bytes()
    }
}
impl PartialEq<&str> for Text {
    fn eq(&self, other: &&str) -> bool {
        **self == *other.as_bytes()
    }
}

impl std::fmt::Debug for Text {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(bstr::BStr::new(&**self), f)
    }
}

/// An exact pattern's name: [`Text`] known to be UTF-8.
#[derive(Clone, Default, PartialEq, Eq)]
pub struct Name(Text);

impl Name {
    /// Keep a literal ASCII name in its original owned or shared storage.
    #[inline]
    pub fn from_ascii(text: Text) -> Option<Self> {
        text.is_ascii().then(|| Self(text))
    }
    /// A mapped span in the common alphabet of mangled names. Check the
    /// alphabet and establish ASCII in one pass before cloning the owner.
    #[inline]
    pub fn from_mangled(segment: &Arc<Segment>, start: usize, len: usize) -> Option<Self> {
        let text = &segment.bytes()[start..start + len];
        // Keep the byte checks branchless so this loop vectorizes.
        let simple = text.iter().fold(true, |all, &byte| {
            let letter = (byte | 0x20).wrapping_sub(b'a') < 26;
            all & (letter | (byte.wrapping_sub(b'0') < 10) | (byte == b'_') | (byte == b'$') | (byte == b'.'))
        });
        simple.then(|| Self(Text::shared(segment, start, len)))
    }
    /// Hashing and matching use bytes directly, including for mapped names.
    #[inline]
    pub fn as_bytes(&self) -> &[u8] {
        &self.0
    }
    pub fn as_str(&self) -> &str {
        self
    }
    pub fn into_bytes(self) -> Vec<u8> {
        self.0.into_vec()
    }
}

impl std::ops::Deref for Name {
    type Target = str;
    #[inline]
    fn deref(&self) -> &str {
        std::str::from_utf8(self.as_bytes()).expect("exact names are UTF-8")
    }
}

impl From<String> for Name {
    fn from(text: String) -> Self {
        Name(text.into())
    }
}
impl From<&str> for Name {
    fn from(text: &str) -> Self {
        Name(text.into())
    }
}
impl PartialEq<str> for Name {
    fn eq(&self, other: &str) -> bool {
        self.as_bytes() == other.as_bytes()
    }
}
impl PartialEq<&str> for Name {
    fn eq(&self, other: &&str) -> bool {
        self.as_bytes() == other.as_bytes()
    }
}
impl std::fmt::Debug for Name {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&**self, f)
    }
}
impl std::fmt::Display for Name {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Display::fmt(&**self, f)
    }
}
