//! Microsoft operator codes and their names, packed at compile time into one
//! string and a table of integer spans so the lookup needs no load-time
//! relocations (a table of `&str` would need one per name in a PIE).

/// Each operator code and the name it demangles to.
const OPERATORS: &[(&str, &str)] = &[
    ("0", "{ctor}"),
    ("1", "{dtor}"),
    ("2", "operator new"),
    ("3", "operator delete"),
    ("4", "operator="),
    ("5", "operator>>"),
    ("6", "operator<<"),
    ("7", "operator!"),
    ("8", "operator=="),
    ("9", "operator!="),
    ("A", "operator[]"),
    ("B", "{conversion}"),
    ("C", "operator->"),
    ("D", "operator*"),
    ("E", "operator++"),
    ("F", "operator--"),
    ("G", "operator-"),
    ("H", "operator+"),
    ("I", "operator&"),
    ("J", "operator->*"),
    ("K", "operator/"),
    ("L", "operator%"),
    ("M", "operator<"),
    ("N", "operator<="),
    ("O", "operator>"),
    ("P", "operator>="),
    ("Q", "operator,"),
    ("R", "operator()"),
    ("S", "operator~"),
    ("T", "operator^"),
    ("U", "operator|"),
    ("V", "operator&&"),
    ("W", "operator||"),
    ("X", "operator*="),
    ("Y", "operator+="),
    ("Z", "operator-="),
    ("_0", "operator/="),
    ("_1", "operator%="),
    ("_2", "operator>>="),
    ("_3", "operator<<="),
    ("_4", "operator&="),
    ("_5", "operator|="),
    ("_6", "operator^="),
    ("_7", "`vftable'"),
    ("_8", "`vbtable'"),
    ("_9", "`vcall'"),
    ("_A", "`typeof'"),
    ("_B", "`local static guard'"),
    ("_D", "`vbase dtor'"),
    ("_E", "`vector deleting dtor'"),
    ("_F", "`default ctor closure'"),
    ("_G", "`scalar deleting dtor'"),
    ("_H", "`vector ctor iterator'"),
    ("_I", "`vector dtor iterator'"),
    ("_J", "`vector vbase ctor iterator'"),
    ("_K", "`virtual displacement map'"),
    ("_L", "`eh vector ctor iterator'"),
    ("_M", "`eh vector dtor iterator'"),
    ("_N", "`eh vector vbase ctor iterator'"),
    ("_O", "`copy ctor closure'"),
    ("_S", "`local vftable'"),
    ("_T", "`local vftable ctor closure'"),
    ("_U", "operator new[]"),
    ("_V", "operator delete[]"),
    ("_X", "`placement delete closure'"),
    ("_Y", "`placement delete[] closure'"),
    ("__A", "`managed vector ctor iterator'"),
    ("__B", "`managed vector dtor iterator'"),
    ("__C", "`EH vector copy ctor iterator'"),
    ("__D", "`EH vector vbase copy ctor iterator'"),
    ("__G", "`vector copy ctor iterator'"),
    ("__H", "`vector vbase copy constructor iterator'"),
    ("__I", "`managed vector vbase copy constructor iterator'"),
    ("__J", "`local static thread guard'"),
    ("__L", "operator co_await"),
    ("__M", "operator<=>"),
];

/// Codes are one of 36 digits or capitals, after zero, one or two underscores.
const SLOTS: usize = 3 * 36;

/// The table slot of an operator code, or `None` if it isn't one.
pub(crate) const fn slot(code: &[u8]) -> Option<usize> {
    let (base, byte) = match code {
        [byte] => (0, *byte),
        [b'_', byte] => (36, *byte),
        [b'_', b'_', byte] => (72, *byte),
        _ => return None,
    };
    match byte {
        b'0'..=b'9' => Some(base + (byte - b'0') as usize),
        b'A'..=b'Z' => Some(base + (byte - b'A' + 10) as usize),
        _ => None,
    }
}

const NAMES_LEN: usize = {
    let mut len = 0;
    let mut i = 0;
    while i < OPERATORS.len() {
        len += OPERATORS[i].1.len();
        i += 1;
    }
    len
};

const PACKED: ([u8; NAMES_LEN], [(u16, u16); SLOTS]) = {
    let mut text = [0u8; NAMES_LEN];
    let mut spans = [(0u16, 0u16); SLOTS];
    let mut at = 0;
    let mut i = 0;
    while i < OPERATORS.len() {
        let (code, name) = OPERATORS[i];
        let Some(slot) = slot(code.as_bytes()) else {
            panic!("invalid operator ABI code");
        };
        assert!(spans[slot].1 == 0, "duplicate operator ABI code");
        let name = name.as_bytes();
        assert!(!name.is_empty() && name.is_ascii());
        let mut j = 0;
        while j < name.len() {
            text[at + j] = name[j];
            j += 1;
        }
        spans[slot] = (at as u16, name.len() as u16);
        at += name.len();
        i += 1;
    }
    (text, spans)
};

// Each output is a const of its own: a reference into `PACKED` would put
// the whole tuple in the binary, once per reference.
const NAMES: [u8; NAMES_LEN] = PACKED.0;
const SPANS: [(u16, u16); SLOTS] = PACKED.1;

/// Every operator name, back to back.
pub(crate) const OPERATOR_NAMES: &str = match core::str::from_utf8(&NAMES) {
    Ok(names) => names,
    Err(_) => panic!("operator names are ASCII"),
};

/// For each slot, the `(start, len)` of its name in `OPERATOR_NAMES`; a zero
/// length marks a slot with no operator.
pub(crate) const OPERATOR_SPANS: &[(u16, u16); SLOTS] = &SPANS;
