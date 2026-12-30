#[derive(Clone, Copy)]
pub struct Rec<'a, const N: usize> {
    bytes: &'a [u8; N],
}
impl<'a, const N: usize> Rec<'a, N> {
    pub fn new(bytes: &'a [u8]) -> Option<Self> {
        Some(Self { bytes: bytes.try_into().ok()? })
    }
    pub const fn bytes(self) -> &'a [u8; N] {
        self.bytes
    }
    pub const fn u8<const AT: usize>(self) -> u8 {
        self.bytes[AT]
    }
}
#[derive(Clone, Copy)]
pub struct Table<'a, const N: usize> {
    bytes: &'a [u8],
    len: usize,
}
impl<'a, const N: usize> Table<'a, N> {
    pub fn new(bytes: &'a [u8]) -> Self {
        Table { bytes, len: bytes.len() / N }
    }
    pub fn iter(self) -> Iter<'a, N> {
        Iter { bytes: &self.bytes[..self.len * N] }
    }
    pub fn get(self, i: usize) -> Option<Rec<'a, N>> {
        Rec::new(self.bytes.get(i * N..(i + 1) * N)?)
    }
}
pub struct Iter<'a, const N: usize> {
    bytes: &'a [u8],
}
impl<'a, const N: usize> Iterator for Iter<'a, N> {
    type Item = Rec<'a, N>;
    fn next(&mut self) -> Option<Self::Item> {
        let (record, rest) = self.bytes.split_first_chunk::<N>()?;
        self.bytes = rest;
        Some(Rec { bytes: record })
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        let n = self.bytes.len() / N;
        (n, Some(n))
    }
}
impl<const N: usize> ExactSizeIterator for Iter<'_, N> {}
pub struct Wide<'a> {
    rec: Rec<'a, 40>,
}
impl<'a> Wide<'a> {
    fn new(rec: Rec<'a, 40>) -> Self {
        Wide { rec }
    }
    fn a(&self) -> u8 {
        self.rec.u8::<33>()
    }
}
pub fn wides<'a>(t: Table<'a, 40>) -> impl ExactSizeIterator<Item = Wide<'a>> {
    t.iter().map(Wide::new)
}
#[test]
fn records() {
    let bytes: Vec<u8> = (0..120).collect();
    let t = Table::<40>::new(&bytes);
    assert_eq!(t.iter().map(|r| r.u8::<39>()).collect::<Vec<_>>(), [39, 79, 119]);
    assert_eq!(wides(t).map(|w| w.a()).collect::<Vec<_>>(), [33, 73, 113]);
    assert!(wides(t).find(|w| w.a() > 70).is_some());
    let all: Vec<_> = wides(t).collect();
    assert_eq!((all.len(), all[1].a()), (3, 73));
    assert_eq!((t.get(1).map(|r| r.bytes()[0]), t.get(3).is_none()), (Some(40), true));
    let mut it = t.iter();
    it.next();
    assert_eq!(it.next().unwrap().u8::<0>(), 40);
    for (i, r) in t.iter().enumerate() {
        assert_eq!(r.bytes()[1] as usize, i * 40 + 1);
    }
}
