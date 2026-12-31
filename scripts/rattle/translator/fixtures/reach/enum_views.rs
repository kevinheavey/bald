use core::ops::Deref;

enum Piece<'input, 'work, Value>
where
    Value: ?Sized + 'static,
{
    Input(&'input Value),
    Scratch(&'work Value),
}
impl<'a, 'b, Item> Deref for Piece<'a, 'b, Item>
where
    Item: ?Sized + 'static,
{
    type Target = Item;
    fn deref(&self) -> &Self::Target {
        match *self {
            Piece::Input(a) => a,
            Piece::Scratch(b) => b,
        }
    }
}

struct Source<'a> {
    input: &'a [u8],
    calls: usize,
}

impl<'a> Source<'a> {
    fn select<'s, P, F>(&'s mut self, scratch: &'s mut Vec<u8>, copy: bool, convert: F) -> Result<Piece<'a, 's, P>, u8>
    where
        P: ?Sized + 's,
        F: for<'x> FnOnce(&'s Self, &'x [u8]) -> Result<&'x P, u8>,
    {
        self.calls += 1;
        if copy {
            scratch.clear();
            scratch.extend_from_slice(self.input);
            convert(self, scratch).map(Piece::Scratch)
        } else {
            let original = self.input;
            convert(self, original).map(Piece::Input)
        }
    }
    fn text<'s>(&'s mut self, scratch: &'s mut Vec<u8>, copy: bool) -> Result<Piece<'a, 's, str>, u8> {
        self.select(scratch, copy, decode)
    }
    fn raw<'s>(&'s mut self, scratch: &'s mut Vec<u8>, copy: bool) -> Result<Piece<'a, 's, [u8]>, u8> {
        self.select(scratch, copy, |_, bytes| Ok(bytes))
    }
}
fn decode<'x>(_: &Source<'_>, data: &'x [u8]) -> Result<&'x str, u8> {
    core::str::from_utf8(data).map_err(|_| 7)
}

pub fn check(input: &[u8], copy: bool, valid: bool) {
    let mut source = Source { input, calls: 0 };
    let mut scratch = Vec::with_capacity(input.len() + 1);
    let expected = if copy { scratch.as_ptr() } else { input.as_ptr() };
    match source.text(&mut scratch, copy) {
        Ok(value) => {
            let text: &str = &*value;
            assert!(valid);
            assert!(text.as_bytes() == input);
            assert!(text.as_ptr() == expected);
        }
        Err(e) => assert!(!valid && e == 7),
    }
    {
        let value = source.raw(&mut scratch, copy).unwrap();
        let bytes: &[u8] = &*value;
        assert!(bytes == input);
        assert!(bytes.as_ptr() == expected);
    }
    assert!(source.calls == 2);
    assert!(scratch.len() == if copy { input.len() } else { 0 });
}
