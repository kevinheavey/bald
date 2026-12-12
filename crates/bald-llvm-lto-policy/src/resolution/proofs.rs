// The policy only reads symbol names and flags. Compare the complete
// names (one byte or an 18-byte discarded name or near miss), including
// the production prefix, without unrolling memcmp through both rows.
struct Name<'a>(&'a [u8]);
fn same(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    if a.len() == 1 {
        return a[0] == b[0];
    }
    assert!(a.len() == 17 || a.len() == 18);
    let head = |s: &[u8]| u128::from_le_bytes(s[..16].try_into().unwrap());
    head(a) == head(b) && a[16] == b[16] && a.get(17) == b.get(17)
}
impl Name<'_> {
    fn as_ref(&self) -> &[u8] {
        self.0
    }
    fn starts_with(&self, prefix: &[u8]) -> bool {
        self.0.get(..prefix.len()).is_some_and(|start| same(start, prefix))
    }
}
struct Symbol<'a> {
    name: Name<'a>,
    flags: u32,
}
pub(super) struct File<'a> {
    symbols: Pair<Symbol<'a>>,
}

// The inner collection is always two items. Dispatch the actual policy
// closure at both ordinals, stopping before the second if the first fails.
struct Pair<T>([T; 2]);
struct Mapped<'a, T, F>(&'a [T; 2], F);
impl<T> Pair<T> {
    fn len(&self) -> usize {
        self.0.len()
    }
    fn iter(&self) -> &Self {
        self
    }
    fn enumerate(&self) -> &Self {
        self
    }
    fn map<'a, U, F: FnMut((usize, &'a T)) -> Result<U>>(&'a self, f: F) -> Mapped<'a, T, F> {
        Mapped(&self.0, f)
    }
}
impl<'a, T, F> Mapped<'a, T, F> {
    fn collect<U>(mut self) -> Result<Vec<U>>
    where
        F: FnMut((usize, &'a T)) -> Result<U>,
    {
        let left = (self.1)((0, &self.0[0]))?;
        let right = (self.1)((1, &self.0[1]))?;
        Ok(Vec { count: 2, items: [Some(left), Some(right)] })
    }
}

// Drop diagnostic payload construction, retaining all rejecting conditions.
type Result<T> = std::result::Result<T, ()>;
macro_rules! ensure {
    ($ok:expr, $($message:tt)*) => {
        if !$ok {
            return Err(());
        }
    };
}
macro_rules! diagnostic {
    ($($message:tt)*) => {
        ()
    };
}
mod anyhow {
    pub(super) use diagnostic as anyhow;
}

// Model only the decoded symbol-name dictionary by exact byte comparisons
// on two distinct keys. See native_policy.rs for the real BTreeMap path.
struct Names<'a> {
    first: (&'a [u8], u8),
    second: Option<(&'a [u8], u8)>,
}
impl Names<'_> {
    fn get(&self, name: &[u8]) -> Option<&u8> {
        if same(self.first.0, name) {
            return Some(&self.first.1);
        }
        let (key, value) = self.second.as_ref()?;
        same(key, name).then_some(value)
    }
}
enum Symbols<'a> {
    Named(Names<'a>),
    Ordered(&'a [u8]),
}
pub(super) struct DecodedModule<'a> {
    symbols: Symbols<'a>,
}

// Record exactly what each production iterator emits. No row or result
// can have more than two elements in this fixture. Checked array slots
// avoid modeling allocation and destruction of nested result vectors.
pub(super) struct Vec<T> {
    count: usize,
    items: [Option<T>; 2],
}
impl<T> Vec<T> {
    fn len(&self) -> usize {
        self.count
    }
}
impl<T> FromIterator<T> for Vec<T> {
    fn from_iter<I: IntoIterator<Item = T>>(input: I) -> Self {
        let mut out = Self { count: 0, items: [None, None] };
        for item in input {
            out.items[out.count] = Some(item);
            out.count += 1;
        }
        out
    }
}
impl<T> std::ops::Index<usize> for Vec<T> {
    type Output = T;
    fn index(&self, i: usize) -> &Self::Output {
        self.items[i].as_ref().unwrap()
    }
}

include!("../ordered.rs");

fn symbol(name: &'static [u8], flags: u32) -> Symbol<'static> {
    Symbol { name: Name(name), flags }
}

// The same two names have independent resolutions in each module. Each
// module independently chooses its symbol order and resolution encoding.
#[kani::proof]
#[kani::unwind(3)]
fn named_and_ordered_bits_match_each_module() {
    let bits: [[u8; 2]; 2] = kani::any();
    let flags: [[u32; 2]; 2] = kani::any();
    let reversed: [bool; 2] = kani::any();
    let names = [b"a".as_slice(), b"b".as_slice()];
    let order = |f: usize, i: usize| i ^ usize::from(reversed[f]);
    let files = [0usize, 1].map(|f| {
        let entry = |i: usize| symbol(names[order(f, i)], flags[f][i]);
        File { symbols: Pair([entry(0), entry(1)]) }
    });
    // Give each ordered slice its own backing object. Kani may treat
    // subslices of a nested array as sharing the first row's origin.
    let positional = |f: usize| [bits[f][order(f, 0)], bits[f][order(f, 1)]];
    let first = positional(0);
    let second = positional(1);
    let named: [bool; 2] = kani::any();
    let modules = [(0, &first), (1, &second)].map(|(f, row)| {
        let symbols = if named[f] {
            Symbols::Named(Names { first: (names[0], bits[f][0]), second: Some((names[1], bits[f][1])) })
        } else {
            Symbols::Ordered(row)
        };
        DecodedModule { symbols }
    });
    let Ok(rows) = ordered(&modules, &files) else { panic!("valid mappings rejected") };
    assert!(rows.len() == 2);
    for f in 0..2 {
        assert!(rows[f].len() == 2);
        for i in 0..2 {
            let raw = bits[f][order(f, i)];
            let expected = if flags[f][i] % 2 == 1 { (raw / 2) * 2 } else { raw };
            assert!(rows[f][i] == expected);
        }
    }
    kani::cover!(
        named[0] && !named[1] && reversed[0] != reversed[1] && bits[0][0] != bits[1][0],
        "opposite orders and different modules"
    );
    kani::cover!(
        !named[0] && named[1] && flags[1][1] == 1 && second[1] == 255 && rows[1][1] == 254,
        "clear prevailing bit only"
    );
    kani::cover!(named[0] && named[1] && reversed[1], "both named");
    kani::cover!(!named[0] && !named[1] && reversed[0], "both ordered");
}

#[kani::proof]
#[kani::unwind(3)]
fn ordered_rows_require_the_exact_module_and_symbol_counts() {
    let file = || File { symbols: Pair([symbol(b"a", 0), symbol(b"b", 0)]) };
    let files = [file(), file()];
    let count = usize::from(kani::any::<u8>() & 3);
    let n = usize::from(kani::any::<u8>() & 3);
    let modules = [
        DecodedModule { symbols: Symbols::Ordered(&[4, 5]) },
        DecodedModule { symbols: Symbols::Ordered(&[1, 3, 4][..count]) },
        DecodedModule { symbols: Symbols::Ordered(&[6, 7]) },
    ];
    let result = ordered(&modules[..n], &files);
    assert!(result.is_ok() == (n == 2 && count == 2));
    if let Ok(rows) = result {
        assert!(rows[0][0] == 4 && rows[0][1] == 5 && rows[1][0] == 1 && rows[1][1] == 3);
    }
    kani::cover!(n == 2 && count == 2, "both rows supplied");
    kani::cover!(n == 2 && count == 1, "short ordered resolution");
    kani::cover!(n == 2 && count == 3, "extra ordered resolution");
    kani::cover!(n == 1 && count == 2, "missing module");
    kani::cover!(n == 3 && count == 2, "extra module");
}

// Only an absent discarded name receives the default. A name that
// differs at the very last byte of the prefix must still be looked up.
#[kani::proof]
#[kani::unwind(3)]
fn named_gaps_require_the_complete_discarded_prefix() {
    let discarded = kani::any::<bool>();
    let name = if discarded {
        b"__bald_discarded_x".as_slice()
    } else if kani::any() {
        b"__bald_discardedXx".as_slice()
    } else {
        b"x".as_slice()
    };
    let files = [
        File { symbols: Pair([symbol(b"a", 0), symbol(b"b", 0)]) },
        File { symbols: Pair([symbol(b"a", 0), symbol(name, 0)]) },
    ];
    let supplied = kani::any::<bool>();
    let map = Names { first: (b"a", 1), second: supplied.then_some((name, 3)) };
    let modules =
        [DecodedModule { symbols: Symbols::Ordered(&[4, 5]) }, DecodedModule { symbols: Symbols::Named(map) }];
    let result = ordered(&modules, &files);
    assert!(result.is_ok() == (supplied || discarded));
    if let Ok(rows) = result {
        assert!(rows[0][0] == 4 && rows[0][1] == 5 && rows[1][0] == 1);
        assert!(rows[1][1] == if supplied { 3 } else { 0 });
    }
    kani::cover!(discarded && !supplied, "discarded entry omitted");
    kani::cover!(discarded && supplied, "supplied discarded mapping wins");
    kani::cover!(!discarded && !supplied && name.len() == 18, "near miss still requires mapping");
    kani::cover!(!supplied && name.len() == 1, "required mapping omitted");
}
