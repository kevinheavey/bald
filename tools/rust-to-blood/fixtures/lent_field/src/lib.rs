//! A struct with a `&mut` field, made by a function that returns it. Every
//! write through the field must reach the original, on every way out.

#[derive(Default)]
struct State {
    seen: Vec<u32>,
    made: String,
    count: u32,
}

struct Reader<'a, 's> {
    input: &'a str,
    full_len: usize,
    pos: usize,
    state: &'s mut State,
    marks: [u32; 4],
    error: bool,
}

impl State {
    /// The result views the input or the state.
    fn parse<'a>(&'a mut self, input: &'a [u8]) -> Option<&'a str> {
        if input.len() > 20 {
            return None;
        }
        let (valid, mut p) = self.reader(input)?;
        let len = p.symbol()?;
        if p.error || input[..p.pos].iter().any(|c| *c < 32) {
            return None;
        }
        let state = p.state;
        state.count += 100;
        Some(state.name(valid, len))
    }

    fn end(&mut self, input: &[u8]) -> Option<usize> {
        if !input.starts_with(b"?") {
            return None;
        }
        let (_, mut p) = self.reader(input)?;
        p.pos = 1;
        p.symbol()?;
        (!p.error).then_some(p.pos)
    }

    fn name<'a>(&'a self, input: &'a str, len: usize) -> &'a str {
        if len == 0 { &self.made } else { &input[..len] }
    }

    fn reader<'a>(&'a mut self, input: &'a [u8]) -> Option<(&'a str, Reader<'a, 'a>)> {
        self.seen.clear();
        self.made.clear();
        let valid = match std::str::from_utf8(input) {
            Ok(s) => s,
            Err(_) => std::str::from_utf8(&input[..1]).ok()?,
        };
        let reader = Reader { input: valid, full_len: input.len(), pos: 0, state: self, marks: [0; 4], error: false };
        Some((valid, reader))
    }
}

impl Reader<'_, '_> {
    /// `x` returns early after a write, `!` sets a flag, `0` makes text.
    fn symbol(&mut self) -> Option<usize> {
        let c = *self.input.as_bytes().get(self.pos)?;
        self.pos += 1;
        self.state.seen.push(c.into());
        self.state.count += 1;
        if c == b'!' {
            self.error = true;
        }
        if c == b'x' {
            return None;
        }
        self.marks[self.state.seen.len() % 4] = self.state.count;
        if c == b'0' {
            self.state.made.push_str("made");
            return Some(0);
        }
        if self.pos < self.input.len() {
            let len = self.symbol()?;
            self.put(self.state.count, self.state.seen.len());
            return Some(len);
        }
        Some(self.pos.min(self.full_len))
    }

    /// The arguments are read before the writes.
    fn put(&mut self, count: u32, len: usize) {
        self.state.count += 10;
        self.state.seen.push(count * 100 + len as u32);
    }

    fn text(&self) -> &str {
        &self.state.made
    }

    /// Lends parts of the state, and the state beside the reader's own fields.
    fn parts(&mut self) -> u32 {
        let State { seen, made, .. } = &mut *self.state;
        grow(seen, made.len());
        grow(&mut self.state.seen, self.pos);
        bump(self.state, &mut self.pos);
        bump(self.state, &mut self.pos);
        self.state.seen.iter().sum()
    }

    /// Stops in the middle of a loop that has written.
    fn until(&mut self, stop: u32) -> u32 {
        for i in 0..10 {
            self.state.count += i;
            if i == stop {
                break;
            }
            if self.state.count > 40 {
                return self.state.count;
            }
        }
        self.state.count * 2
    }

    fn checked(&mut self, limit: u32) {
        self.state.count += 5;
        self.state.seen.push(9);
        assert!(self.state.count < limit, "count {} seen {:?}", self.state.count, self.state.seen);
    }

    /// A second reader borrows the state while this one waits.
    fn nested(&mut self, input: &str) -> Option<usize> {
        let mut inner = Reader { input, full_len: input.len(), pos: 0, state: self.state, marks: [0; 4], error: false };
        let len = inner.symbol()?;
        self.state.count += 1000;
        self.pos += len;
        Some(self.pos)
    }
}

fn grow(seen: &mut Vec<u32>, by: usize) {
    seen.push(by as u32);
}

fn bump(state: &mut State, pos: &mut usize) {
    state.count += *pos as u32;
    *pos += 1;
}

#[test]
fn results() {
    let mut s = State::default();
    assert_eq!(s.parse(b"abc"), Some("abc"));
    assert_eq!(s.seen, [97, 98, 99, 303, 1304]);
    assert_eq!(s.count, 123);
    assert_eq!(s.parse(b"ab0"), Some("made"));
    assert_eq!(s.parse(b"a\xffz"), Some("a"));
    assert_eq!((s.seen.as_slice(), s.count), ([97].as_slice(), 347));
}

#[test]
fn writes_before_an_early_return() {
    let mut s = State::default();
    s.seen.push(7);
    assert_eq!(s.parse(&[65; 30]), None);
    assert_eq!(s.seen, [7]);
    assert_eq!(s.parse(b"\xff"), None);
    assert!(s.seen.is_empty());
    assert_eq!(s.count, 0);
    assert_eq!(s.parse(b"x"), None);
    assert_eq!((s.seen.as_slice(), s.count), ([120].as_slice(), 1));
}

#[test]
fn writes_before_a_question_mark() {
    let mut s = State::default();
    assert_eq!(s.parse(b"abx"), None);
    assert_eq!((s.seen.as_slice(), s.count), ([97, 98, 120].as_slice(), 3));
    assert_eq!(s.parse(b"a!"), None);
    assert_eq!(s.seen, [97, 33, 502]);
    assert_eq!(s.count, 15);
}

#[test]
fn ends() {
    let mut s = State::default();
    assert_eq!(s.end(b"abc"), None);
    assert_eq!(s.end(b"?bc"), Some(3));
    assert_eq!(s.end(b"?x"), None);
    assert_eq!((s.seen.as_slice(), s.count), ([120].as_slice(), 13));
}

#[test]
fn parts_and_loops() {
    let mut s = State::default();
    let (_, mut p) = s.reader(b"ab0").unwrap();
    assert_eq!(p.symbol(), Some(0));
    assert_eq!(p.text(), "made");
    assert_eq!(p.parts(), 1857);
    assert_eq!(p.pos, 5);
    assert_eq!(p.until(2), 66);
    assert_eq!(p.until(9), 43);
    assert_eq!(p.marks, [0, 1, 2, 3]);
    assert_eq!(s.count, 43);
    assert_eq!(s.seen.last(), Some(&3));
}

#[test]
fn nested_readers() {
    let mut s = State::default();
    let (_, mut p) = s.reader(b"ab").unwrap();
    assert_eq!(p.nested("cd"), Some(2));
    assert_eq!(p.nested("cx"), None);
    assert_eq!(p.symbol(), None);
    assert_eq!(s.count, 1014);
    assert_eq!(s.seen, [99, 100, 202, 99, 120]);
}

#[test]
#[should_panic(expected = "count 10 seen [97, 9, 9]")]
fn writes_before_a_panic() {
    let mut s = State::default();
    let (_, mut p) = s.reader(b"a").unwrap();
    p.symbol();
    p.state.count -= 1;
    p.checked(10);
    p.checked(10);
}
