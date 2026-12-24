#![forbid(unsafe_code)]
//! The version-script grammar: tokens to version nodes' names, parents and
//! pattern lists, for GNU ld and ld.lld scope rules.
use bald_error::message;
use bald_error_core::ErrorKind;
use bald_symbol_pattern::Pattern;
use bald_version_script_lex::Tok;
use bstr::BString;
/// One parsed node: `NAME { global: ...; local: ...; } PARENT;`
#[derive(Debug, Default)]
pub struct ParsedNode {
    pub name: Option<BString>,
    pub parents: Vec<BString>,
    pub globals: Vec<Pattern>,
    pub locals: Vec<Pattern>,
    pub cpp_globals: Vec<Pattern>,
    pub cpp_locals: Vec<Pattern>,
}
pub enum ParseError {
    Malformed(String),
    Unsupported(String),
}
impl ParseError {
    pub fn into_error(self) -> bald_error_core::Error {
        match self {
            Self::Malformed(detail) => message(ErrorKind::InvalidInput, detail),
            Self::Unsupported(detail) => message(ErrorKind::UnsupportedFeature, detail),
        }
    }
}
impl ParseError {
    /// Say which line of the script the error is on.
    #[cold]
    #[must_use]
    pub fn at_line(self, line: usize) -> Self {
        match self {
            Self::Malformed(detail) => Self::Malformed(format!("{detail} at line {line}")),
            Self::Unsupported(detail) => Self::Unsupported(format!("{detail} at line {line}")),
        }
    }
}
impl From<String> for ParseError {
    fn from(message: String) -> Self {
        Self::Malformed(message)
    }
}
impl From<&str> for ParseError {
    fn from(message: &str) -> Self {
        Self::Malformed(message.to_owned())
    }
}
pub struct Parser<'a> {
    /// Owned by the parse: a word's bytes move into its pattern.
    toks: bald_version_script_exact::ExactWords<'a>,
    pos: usize,
    dynamic_list: bool,
    lld: bool,
}
impl<'a> Parser<'a> {
    /// Parse `toks` from the start; a dynamic list has bare `{ ... };` blocks.
    pub fn new(toks: bald_version_script_exact::ExactWords<'a>, dynamic_list: bool, lld: bool) -> Self {
        Parser { toks, pos: 0, dynamic_list, lld }
    }
    #[inline]
    pub fn peek(&self) -> Option<&Tok> {
        self.toks.get(self.pos)
    }
    /// The token the parse reached: after an error, the offending one.
    pub fn position(&self) -> usize {
        self.pos
    }
    fn eat(&mut self, token: &Tok) -> bool {
        let found = self.peek() == Some(token);
        self.pos += usize::from(found);
        found
    }
    fn semicolon(&mut self) -> Result<(), ParseError> {
        if self.eat(&Tok::Semi) { Ok(()) } else { Err("expected ';' in version script".into()) }
    }
    /// A long run of exact `name;` pairs at `pos`, taken at once.
    fn exact_run(&mut self) -> Option<Vec<Pattern>> {
        let (run, len) = self.toks.take_run(self.pos)?;
        self.pos += len;
        Some(run)
    }
    /// The pattern of the word at `pos`, taking the word's bytes for it.
    fn take_word_pattern(&mut self) -> Result<Pattern, ParseError> {
        use bald_version_script_exact::Word;
        let word = match self.toks.take_word(self.pos) {
            Some(Word::Exact(name)) => return Ok(Pattern::Exact(name)),
            Some(Word::Other(word)) => word,
            None => return Err("expected a version-script pattern".into()),
        };
        let text = match String::from_utf8(word.into_vec()) {
            Ok(text) => text,
            Err(error) => return self.word_pattern(error.as_bytes()),
        };
        if self.lld { Pattern::parse_lld_owned(text).map_err(Into::into) } else { Ok(Pattern::parse_owned(text)) }
    }
    #[inline]
    fn word_pattern(&self, word: &[u8]) -> Result<Pattern, ParseError> {
        Pattern::parse_bytes(word, self.lld).map_err(Into::into)
    }
    fn push_pattern(node: &mut ParsedNode, global: bool, cpp: bool, pattern: Pattern) {
        match (global, cpp) {
            (true, false) => node.globals.push(pattern),
            (false, false) => node.locals.push(pattern),
            (true, true) => node.cpp_globals.push(pattern),
            (false, true) => node.cpp_locals.push(pattern),
        }
    }
    fn extern_block(&mut self, node: &mut ParsedNode, current_global: bool) -> Result<(), ParseError> {
        self.pos += 1;
        let lld = self.lld;
        let cpp = match self.peek() {
            Some(Tok::Literal(language)) if language == "C++" || !lld && language.eq_ignore_ascii_case(b"C++") => true,
            Some(Tok::Literal(language)) if language == "C" || !lld && language.eq_ignore_ascii_case(b"C") => false,
            Some(Tok::Literal(language)) => {
                return Err(ParseError::Unsupported(format!("unsupported extern language {language:?}")));
            }
            _ => return Err("expected quoted language after extern".into()),
        };
        self.pos += 1;
        if !self.eat(&Tok::LBrace) {
            return Err("expected '{' after extern language".into());
        }
        let start = self.pos;
        loop {
            let pattern = match self.peek() {
                Some(Tok::RBrace) => {
                    if self.pos == start && !self.lld {
                        return Err("empty extern version-script block".into());
                    }
                    self.pos += 1;
                    break;
                }
                Some(Tok::Word(word)) => self.word_pattern(word)?,
                Some(Tok::Literal(word)) => Pattern::exact_bytes(word),
                Some(Tok::Semi) if self.lld => Pattern::exact_bytes(b";"),
                _ => return Err("unexpected token in extern version-script block".into()),
            };
            Self::push_pattern(node, current_global, cpp, pattern);
            self.pos += 1;
            if self.peek() != Some(&Tok::RBrace) {
                self.semicolon()?;
            }
        }
        self.semicolon()?;
        Ok(())
    }
    /// Parse the next node, through its closing `;`.
    pub fn node(&mut self) -> Result<ParsedNode, ParseError> {
        let mut node = ParsedNode::default();
        if !self.dynamic_list {
            match self.peek() {
                Some(Tok::Word(w)) => {
                    node.name = Some(BString::from(w.as_slice()));
                    self.pos += 1;
                }
                Some(Tok::Literal(w)) if self.lld => {
                    node.name = Some(bald_version_script_quoted::node_name_bytes(w));
                    self.pos += 1;
                }
                _ => {}
            }
        }
        if !self.eat(&Tok::LBrace) {
            return Err("expected '{' in version script".into());
        }
        let body_start = self.pos;
        let mut scope = bald_version_script_scope::Scope::new(self.pos);
        loop {
            match self.peek() {
                Some(Tok::RBrace) => {
                    if self.dynamic_list && !self.lld && self.pos == body_start {
                        return Err("empty GNU dynamic-list block".into());
                    }
                    scope.finish(self.pos, self.lld)?;
                    self.pos += 1;
                    break;
                }
                Some(Tok::Word(w)) => {
                    if self.toks.get(self.pos + 1) == Some(&Tok::Colon) && (w == "global" || w == "local") {
                        if self.dynamic_list && (!self.lld || w == "local") {
                            return Err("syntax error in dynamic list: scope labels are not allowed".into());
                        }
                        scope.label(w == "global", self.pos, self.lld)?;
                        self.pos += 2; // word + colon
                        continue;
                    }
                    if w == "extern" && self.toks.get(self.pos + 1) != Some(&Tok::Semi) {
                        self.extern_block(&mut node, scope.global())?;
                        continue;
                    }
                    if let Some(run) = self.exact_run() {
                        let list = if scope.global() { &mut node.globals } else { &mut node.locals };
                        if list.is_empty() {
                            *list = run
                        } else {
                            list.extend(run)
                        }
                        continue;
                    }
                    let pattern = self.take_word_pattern()?;
                    Self::push_pattern(&mut node, scope.global(), false, pattern);
                    self.pos += 1;
                    self.semicolon()?;
                }
                Some(Tok::Literal(w)) => {
                    let pattern = bald_version_script_quoted::pattern_bytes(w, self.lld)?;
                    Self::push_pattern(&mut node, scope.global(), false, pattern);
                    self.pos += 1;
                    self.semicolon()?;
                }
                _ => return Err("unexpected token in version node body".into()),
            }
        }
        while !self.dynamic_list {
            match self.peek() {
                Some(Tok::Word(w)) => node.parents.push(BString::from(w.as_slice())),
                Some(Tok::Literal(w)) if self.lld => node.parents.push(bald_version_script_quoted::node_name_bytes(w)),
                _ => break,
            }
            self.pos += 1;
            if self.lld {
                break;
            }
        }
        self.semicolon()?;
        Ok(node)
    }
}

#[test]
fn borrowed_and_owned_patterns_preserve_native_bytes() {
    for lld in [false, true] {
        for bytes in [b"name".as_slice(), "café".as_bytes(), b"\xff", b"prefix\xff"] {
            let mut tokens = [Tok::Word(bytes.into())];
            let words = bald_version_script_exact::ExactWords::new(&mut tokens, lld);
            let mut parser = Parser::new(words, false, lld);
            for pattern in [parser.word_pattern(bytes), parser.take_word_pattern()] {
                let Ok(pattern) = pattern else { panic!("literal pattern was rejected") };
                assert!(pattern.matches(bytes));
                assert!(!pattern.matches(b"other"));
            }
        }
    }
}
