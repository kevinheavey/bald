// Run the same loop and frame contract over bounded storage. Every access,
// push and pop below is checked. No index supplied by expand_all is assumed.
use super::{OUTER_TEXT, Quoting, Source, Span, same_span, same_spans, token_bytes as same_bytes};
type Result<T> = std::result::Result<T, std::convert::Infallible>;

// The longest result is "a x y r z". A frame has at most three spans.
// No code observes the unused suffix.
struct Vec<T> {
    data: [T; 5],
    len: usize,
}

impl Vec<Span> {
    fn new() -> Self {
        Self { data: [Span::buffer(0, 0, 0); 5], len: 0 }
    }

    fn push(&mut self, span: Span) {
        self.data[self.len] = span;
        self.len += 1;
    }

    fn extend_from_slice(&mut self, spans: &[Span]) {
        // At most three elements in a command or response frame.
        assert!(spans.len() <= 3);
        if !spans.is_empty() {
            self.push(spans[0]);
        }
        if spans.len() > 1 {
            self.push(spans[1]);
        }
        if spans.len() > 2 {
            self.push(spans[2]);
        }
    }
}

impl std::ops::Deref for Vec<Span> {
    type Target = [Span];
    fn deref(&self) -> &[Span] {
        &self.data[..self.len]
    }
}

impl std::ops::DerefMut for Vec<Span> {
    fn deref_mut(&mut self) -> &mut [Span] {
        &mut self.data[..self.len]
    }
}

impl<'a> IntoIterator for &'a mut Vec<Span> {
    type Item = &'a mut Span;
    type IntoIter = std::slice::IterMut<'a, Span>;
    fn into_iter(self) -> Self::IntoIter {
        self.data[..self.len].iter_mut()
    }
}

// The same command bytes and response files as invocation and frame, retained
// immutably. Only installed buffers can be addressed by production text().
struct Buffers {
    data: [&'static str; 3],
    len: usize,
}

impl Buffers {
    fn push(&mut self, text: &'static str) {
        self.data[self.len] = text;
        self.len += 1;
    }
}

impl std::ops::Deref for Buffers {
    type Target = [&'static str];
    fn deref(&self) -> &[&'static str] {
        &self.data[..self.len]
    }
}

trait Decode {
    fn extend_from_slice(&mut self, text: &'static [u8]);
}

impl Decode for &'static [u8] {
    fn extend_from_slice(&mut self, text: &'static [u8]) {
        assert!(self.is_empty());
        *self = text;
    }
}

pub(crate) struct Arguments {
    buffers: Buffers,
    expanded: Vec<Span>,
    decoded: &'static [u8],
    quoting: Quoting,
    native_argv: bool,
    gnu_response: bool,
    pe_frontend: bool,
    isolated: Option<()>,
}

impl Arguments {
    fn program(&self) -> Option<&std::ffi::OsStr> {
        Some(std::ffi::OsStr::new("ld.lld"))
    }

    fn push_joined(&mut self, _: &[String]) -> Vec<Span> {
        panic!("escaped a non-native command")
    }

    fn expand_response(&mut self, argument: Span, depth: usize) -> Result<Option<(Vec<Span>, usize)>> {
        frame(self, argument, depth)
    }
}

// Inline equivalent of the LIFO used by expand_all. The command, outer
// and inner frames fit in three slots. Overflow or overwriting a live
// frame is a proof failure. The production loop still chooses every
// push, pop, optional child and resumption offset.
type Row = (Vec<Span>, usize, usize);
struct Stack {
    rows: [Option<Row>; 3],
    len: usize,
}

impl Stack {
    fn push(&mut self, item: Row) {
        assert!(self.rows[self.len].is_none());
        self.rows[self.len] = Some(item);
        self.len += 1;
    }

    fn pop(&mut self) -> Option<Row> {
        self.len = self.len.checked_sub(1)?;
        assert!(self.rows[self.len].is_some());
        self.rows[self.len].take()
    }

    fn extend(&mut self, child: Option<Row>) {
        if let Some(item) = child {
            self.push(item);
        }
    }
}

// expand_all walks the pending frames only when the transport switches on.
impl<'a> IntoIterator for &'a mut Stack {
    type Item = &'a mut Row;
    type IntoIter = std::iter::Flatten<std::slice::IterMut<'a, Option<Row>>>;
    fn into_iter(self) -> Self::IntoIter {
        self.rows[..self.len].iter_mut().flatten()
    }
}

macro_rules! vec {
    (($spans:ident, 0, $depth:ident)) => {{
        Stack { rows: [Some(($spans, 0, $depth)), None, None], len: 1 }
    }};
    ($($token:expr),+) => {{
        let mut spans = Vec::new();
        $(spans.push($token);)+
        spans
    }};
}

include!("frame.rs");
impl Arguments {
    response_expansion!(tokens);
    response_expansion!(files);
}

pub(crate) fn expanded(case: usize) -> Arguments {
    let command = ["a@0z", "a@1z", "a@2z", "a@3z", "a@4z"][case];
    let mut actual = Arguments {
        buffers: Buffers { data: [command, "", ""], len: 1 },
        expanded: Vec::new(),
        decoded: b"",
        quoting: Quoting::Undecided,
        native_argv: false,
        gnu_response: false,
        pe_frontend: false,
        isolated: None,
    };
    let spans = vec![Span::buffer(0, 0, 1), Span::buffer(0, 1, 3), Span::buffer(0, 3, 4)];
    let Ok(()) = actual.expand_all(spans, 0);
    actual
}

// Both discovery policies decode two six-byte tokens after the same
// seven-byte prefix. Neither word can start with '@'. Check the two
// possible frame shapes with the shared traversal and bounded storage.
struct Pass {
    expanded: Vec<Span>,
    native_argv: bool,
    nested: bool,
}

impl Pass {
    fn text(&self, span: Span) -> &str {
        match span.source {
            Source::Buffer(0) => &"@a@b"[span.start..span.end],
            Source::Buffer(1) => &"W@b"[span.start..span.end],
            Source::Decoded => "inputx",
            _ => panic!("unexpected buffer"),
        }
    }

    fn push_joined(&mut self, _: &[String]) -> Vec<Span> {
        panic!("escaped the initial command")
    }

    fn expand_response(&mut self, argument: Span, depth: usize) -> Result<Option<(Vec<Span>, usize)>> {
        if self.expanded.is_empty() {
            same_span(argument, Span::buffer(0, 0, 2));
            assert!(depth == 0);
            let outer = Span::decoded(7, 13);
            let words = if self.nested { vec![outer, Span::buffer(1, 1, 3)] } else { vec![outer] };
            Ok(Some((words, 1)))
        } else {
            assert!(self.expanded.len() == 1);
            if self.nested {
                same_span(argument, Span::buffer(1, 1, 3));
                assert!(depth == 1);
            } else {
                same_span(argument, Span::buffer(0, 2, 4));
                assert!(depth == 0);
            }
            Ok(Some((vec![Span::decoded(13, 19)], depth + 1)))
        }
    }

    response_expansion!(files);
}

pub(super) fn expand_pass(nested: bool, output: &mut std::vec::Vec<Span>) {
    let mut pass = Pass { expanded: Vec::new(), native_argv: false, nested };
    let first = Span::buffer(0, 0, 2);
    let command = if nested { vec![first] } else { vec![first, Span::buffer(0, 2, 4)] };
    let Ok(()) = pass.expand_all(command, 0);
    output.extend_from_slice(&pass.expanded);
}
