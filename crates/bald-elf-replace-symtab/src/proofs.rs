use bald_elf_replace_elf::Symbol as ElfSymbol;
type String = ();
#[derive(Clone, Copy, PartialEq)]
struct Symbol {
    name: u8,
}
use bald_elf_types::STB_WEAK;

// Indexed Rayon collect/zip preserve order. Shrink only the share width.
struct Par;
impl Par {
    fn chunks<'a, T>(&self, symbols: &'a [T], _: usize) -> std::slice::Chunks<'a, T> {
        symbols.chunks(2)
    }
    fn into_iter<T>(&self, items: Vec<T>) -> impl Iterator<Item = T> {
        items.into_iter()
    }
}

// Keep the three temporary share lists inline. Publication below still
// allocates, splits and exposes the production vector's actual spare storage.
enum Vec<T> {
    Empty,
    One([T; 1]),
    Two([T; 2]),
    Three([T; 3]),
}
impl<T> Vec<T> {
    fn with_capacity(cap: usize) -> Self {
        assert!(cap == 3);
        Self::Empty
    }
    fn push(&mut self, item: T) {
        *self = match std::mem::replace(self, Self::Empty) {
            Self::Empty => Self::One([item]),
            Self::One([a]) => Self::Two([a, item]),
            Self::Two([a, b]) => Self::Three([a, b, item]),
            Self::Three(_) => panic!("fourth row"),
        };
    }
    fn len(&self) -> usize {
        self[..].len()
    }
    fn into_iter(self) -> std::array::IntoIter<T, 3> {
        // Only the lists of shares and destination regions are moved.
        let Self::Three(rows) = self else { panic!("expected three shares") };
        rows.into_iter()
    }
}
impl<T> std::ops::Deref for Vec<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        match self {
            Self::Empty => &[],
            Self::One(a) => a,
            Self::Two(a) => a,
            Self::Three(a) => a,
        }
    }
}
impl<'a, T> IntoIterator for &'a Vec<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}
impl<T> FromIterator<T> for Vec<T> {
    fn from_iter<I: IntoIterator<Item = T>>(items: I) -> Self {
        let mut rows = Self::with_capacity(3);
        for item in items {
            rows.push(item);
        }
        rows
    }
}

#[kani::proof]
#[kani::unwind(4)]
fn retained_shares_follow_the_winning_owner() {
    struct Object {
        symbols: [(); 2],
    }
    let objects = [(Object { symbols: [(); 2] }, ())];
    let par = Par;
    // Two definitions of "x" compete across the outer shares. The other
    // four rows may be dropped independently by the replacement policy.
    let later: bool = kani::any();
    let [a, b, c, d] = [kani::any(), kani::any(), kani::any(), kani::any()];
    let symbol = |name| Symbol { name };
    let symbols = [symbol(1), symbol(2), symbol(3), symbol(4), symbol(5), symbol(6)];
    let keep = |symbol: &Symbol, global: bool| -> Result<Option<Symbol>, String> {
        assert!(global);
        let retain = match symbol.name {
            2 | 5 => super::definition::locate(
                ElfSymbol { info: STB_WEAK << 4, shndx: 1, ..ElfSymbol::default() },
                &[None, Some(0)],
                &[false, true],
                || b"x",
                |_| ((symbol.name == 5) == later).then_some(0),
            )
            .unwrap()
            .is_some(),
            1 => a,
            3 => b,
            4 => c,
            6 => d,
            _ => unreachable!(),
        };
        Ok(retain.then_some(*symbol))
    };
    let kept = include!("retained.rs");
    let output = kept(&symbols, true).unwrap();
    let mut next = 0;
    let retained = [a, !later, b, c, later, d];
    for share in 0..3 {
        for row in 0..2 {
            let i = share * 2 + row;
            if retained[i] {
                assert!(output[next] == symbols[i]);
                next += 1;
            }
        }
    }
    assert!(output.len() == next);
    assert!(output.capacity() >= next + 2);
    kani::cover!(later && !a && !b && !c && !d);
    kani::cover!(!later && a && !b && !c && d);
}
