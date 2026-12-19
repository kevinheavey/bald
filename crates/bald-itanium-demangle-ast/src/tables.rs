//! Builtin types, operators and standard substitutions. Their names are
//! packed at compile time into one ASCII pool, with each record holding
//! integer spans into it, so the tables need no load-time relocations (a
//! table of `&str` would need one per name in a PIE).

use crate::LiteralStyle;

/// A name's `(start, len)` in `TABLE_NAMES`.
pub(crate) type NameSpan = (u16, u16);

/// Each builtin type's printed name and literal policy, by builtin index.
const BUILTINS: &[(&str, LiteralStyle)] = &[
    ("signed char", LiteralStyle::Default),
    ("bool", LiteralStyle::Bool),
    ("char", LiteralStyle::Default),
    ("double", LiteralStyle::Float),
    ("long double", LiteralStyle::Float),
    ("float", LiteralStyle::Float),
    ("__float128", LiteralStyle::Float),
    ("unsigned char", LiteralStyle::Default),
    ("int", LiteralStyle::Int),
    ("unsigned int", LiteralStyle::Unsigned),
    ("", LiteralStyle::Default),
    ("long", LiteralStyle::Long),
    ("unsigned long", LiteralStyle::UnsignedLong),
    ("__int128", LiteralStyle::Default),
    ("unsigned __int128", LiteralStyle::Default),
    ("", LiteralStyle::Default),
    ("", LiteralStyle::Default),
    ("", LiteralStyle::Default),
    ("short", LiteralStyle::Default),
    ("unsigned short", LiteralStyle::Default),
    ("", LiteralStyle::Default),
    ("void", LiteralStyle::Void),
    ("wchar_t", LiteralStyle::Default),
    ("long long", LiteralStyle::LongLong),
    ("unsigned long long", LiteralStyle::UnsignedLongLong),
    ("...", LiteralStyle::Default),
    ("decimal32", LiteralStyle::Default),
    ("decimal64", LiteralStyle::Default),
    ("decimal128", LiteralStyle::Default),
    ("half", LiteralStyle::Float),
    ("char8_t", LiteralStyle::Default),
    ("char16_t", LiteralStyle::Default),
    ("char32_t", LiteralStyle::Default),
    ("decltype(nullptr)", LiteralStyle::Default),
    ("_Float", LiteralStyle::Float),
    ("std::bfloat16_t", LiteralStyle::Float),
];

/// Each operator's two-byte ABI code, printed name and operand count,
/// sorted by code.
const OPERATORS: &[(&str, &str, u8)] = &[
    ("aN", "&=", 2),
    ("aS", "=", 2),
    ("aa", "&&", 2),
    ("ad", "&", 1),
    ("an", "&", 2),
    ("at", "alignof ", 1),
    ("aw", "co_await ", 1),
    ("az", "alignof ", 1),
    ("cc", "const_cast", 2),
    ("cl", "()", 2),
    ("cm", ",", 2),
    ("co", "~", 1),
    ("dV", "/=", 2),
    ("dX", "[...]=", 3),
    ("da", "delete[] ", 1),
    ("dc", "dynamic_cast", 2),
    ("de", "*", 1),
    ("di", "=", 2),
    ("dl", "delete ", 1),
    ("ds", ".*", 2),
    ("dt", ".", 2),
    ("dv", "/", 2),
    ("dx", "]=", 2),
    ("eO", "^=", 2),
    ("eo", "^", 2),
    ("eq", "==", 2),
    ("fL", "...", 3),
    ("fR", "...", 3),
    ("fl", "...", 2),
    ("fr", "...", 2),
    ("ge", ">=", 2),
    ("gs", "::", 1),
    ("gt", ">", 2),
    ("ix", "[]", 2),
    ("lS", "<<=", 2),
    ("le", "<=", 2),
    ("li", "operator\"\" ", 1),
    ("ls", "<<", 2),
    ("lt", "<", 2),
    ("mI", "-=", 2),
    ("mL", "*=", 2),
    ("mi", "-", 2),
    ("ml", "*", 2),
    ("mm", "--", 1),
    ("na", "new[]", 3),
    ("ne", "!=", 2),
    ("ng", "-", 1),
    ("nt", "!", 1),
    ("nw", "new", 3),
    ("nx", "noexcept", 1),
    ("oR", "|=", 2),
    ("oo", "||", 2),
    ("or", "|", 2),
    ("pL", "+=", 2),
    ("pl", "+", 2),
    ("pm", "->*", 2),
    ("pp", "++", 1),
    ("ps", "+", 1),
    ("pt", "->", 2),
    ("qu", "?", 3),
    ("rM", "%=", 2),
    ("rS", ">>=", 2),
    ("rc", "reinterpret_cast", 2),
    ("rm", "%", 2),
    ("rs", ">>", 2),
    ("sP", "sizeof...", 1),
    ("sZ", "sizeof...", 1),
    ("sc", "static_cast", 2),
    ("ss", "<=>", 2),
    ("st", "sizeof ", 1),
    ("sz", "sizeof ", 1),
    ("te", "typeid", 1),
    ("ti", "typeid", 1),
    ("tr", "throw", 0),
    ("tw", "throw ", 1),
];

/// Each standard abbreviation's code and its plain, constructor/destructor
/// and final-name spellings.
const SUBSTITUTIONS: &[(u8, &str, &str, &str)] = &[
    (b't', "std", "std", ""),
    (b'a', "std::allocator", "std::allocator", "allocator"),
    (b'b', "std::basic_string", "std::basic_string", "basic_string"),
    (b's', "std::string", "std::basic_string<char, std::char_traits<char>, std::allocator<char> >", "basic_string"),
    (b'i', "std::istream", "std::basic_istream<char, std::char_traits<char> >", "basic_istream"),
    (b'o', "std::ostream", "std::basic_ostream<char, std::char_traits<char> >", "basic_ostream"),
    (b'd', "std::iostream", "std::basic_iostream<char, std::char_traits<char> >", "basic_iostream"),
];

/// An upper bound on the pool: every name, without sharing.
const CAPACITY: usize = {
    let mut len = 0;
    let mut i = 0;
    while i < BUILTINS.len() {
        len += BUILTINS[i].0.len();
        i += 1;
    }
    i = 0;
    while i < OPERATORS.len() {
        len += OPERATORS[i].0.len() + OPERATORS[i].1.len();
        i += 1;
    }
    i = 0;
    while i < SUBSTITUTIONS.len() {
        len += SUBSTITUTIONS[i].1.len() + SUBSTITUTIONS[i].2.len() + SUBSTITUTIONS[i].3.len();
        i += 1;
    }
    len
};

/// The names interned so far: each distinct name is stored once.
struct Pool {
    text: [u8; CAPACITY],
    len: usize,
    spans: [NameSpan; CAPACITY],
    count: usize,
}

impl Pool {
    const fn intern(&mut self, name: &str) -> NameSpan {
        let name = name.as_bytes();
        assert!(name.is_ascii(), "ABI spelling must be ASCII");
        let mut i = 0;
        while i < self.count {
            let (start, len) = self.spans[i];
            if len as usize == name.len() && self.holds(start as usize, name) {
                return self.spans[i];
            }
            i += 1;
        }
        assert!(self.len + name.len() <= u16::MAX as usize, "name pool exceeds u16");
        let span = (self.len as u16, name.len() as u16);
        let mut j = 0;
        while j < name.len() {
            self.text[self.len + j] = name[j];
            j += 1;
        }
        self.len += name.len();
        self.spans[self.count] = span;
        self.count += 1;
        span
    }

    const fn holds(&self, start: usize, name: &[u8]) -> bool {
        let mut j = 0;
        while j < name.len() {
            if self.text[start + j] != name[j] {
                return false;
            }
            j += 1;
        }
        true
    }
}

type Records = (
    Pool,
    [(u16, u16, LiteralStyle); BUILTINS.len()],
    [(u16, NameSpan, NameSpan, u8); OPERATORS.len()],
    [(u8, NameSpan, NameSpan, NameSpan); SUBSTITUTIONS.len()],
);

const RECORDS: Records = {
    let mut pool = Pool { text: [0; CAPACITY], len: 0, spans: [(0, 0); CAPACITY], count: 0 };
    let mut builtins = [(0, 0, LiteralStyle::Default); BUILTINS.len()];
    let mut i = 0;
    while i < BUILTINS.len() {
        let (start, len) = pool.intern(BUILTINS[i].0);
        builtins[i] = (start, len, BUILTINS[i].1);
        i += 1;
    }
    let mut operators = [(0, (0, 0), (0, 0), 0); OPERATORS.len()];
    i = 0;
    while i < OPERATORS.len() {
        let (code, name, arity) = OPERATORS[i];
        let [high, low] = *code.as_bytes() else {
            panic!("operator ABI codes have two bytes");
        };
        let code_value = u16::from_be_bytes([high, low]);
        assert!(i == 0 || operators[i - 1].0 < code_value, "operator ABI codes must be sorted and unique");
        assert!(arity <= 3);
        let code_span = pool.intern(code);
        operators[i] = (code_value, code_span, pool.intern(name), arity);
        i += 1;
    }
    let mut substitutions = [(0, (0, 0), (0, 0), (0, 0)); SUBSTITUTIONS.len()];
    i = 0;
    while i < SUBSTITUTIONS.len() {
        let (code, plain, full, last) = SUBSTITUTIONS[i];
        let plain = pool.intern(plain);
        let full = pool.intern(full);
        substitutions[i] = (code, plain, full, pool.intern(last));
        i += 1;
    }
    (pool, builtins, operators, substitutions)
};

const NAMES: [u8; RECORDS.0.len] = {
    let mut names = [0; RECORDS.0.len];
    let mut i = 0;
    while i < names.len() {
        names[i] = RECORDS.0.text[i];
        i += 1;
    }
    names
};

/// Every distinct name, back to back.
pub(crate) const TABLE_NAMES: &str = match core::str::from_utf8(&NAMES) {
    Ok(names) => names,
    Err(_) => panic!("table names are ASCII"),
};
// Each output is a const of its own: a reference into `RECORDS` would put
// the whole tuple, pool and all, in the binary once per reference.
const BUILTIN_ARRAY: [(u16, u16, LiteralStyle); BUILTINS.len()] = RECORDS.1;
const OPERATOR_ARRAY: [(u16, NameSpan, NameSpan, u8); OPERATORS.len()] = RECORDS.2;
const SUBSTITUTION_ARRAY: [(u8, NameSpan, NameSpan, NameSpan); SUBSTITUTIONS.len()] = RECORDS.3;

pub(crate) const BUILTIN_RECORDS: &[(u16, u16, LiteralStyle)] = &BUILTIN_ARRAY;
pub(crate) const OPERATOR_RECORDS: &[(u16, NameSpan, NameSpan, u8)] = &OPERATOR_ARRAY;
pub(crate) const SUBSTITUTION_RECORDS: &[(u8, NameSpan, NameSpan, NameSpan)] = &SUBSTITUTION_ARRAY;
