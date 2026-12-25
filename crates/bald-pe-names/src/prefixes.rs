/// Searches before the names are worth sorting.
const UNSORTED: u32 = 8;

/// Different names start with the prefix.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Several;

/// Some of a list's names, to find the first in the list that starts with a
/// prefix. `name` is each name by its position in the list.
pub struct Prefixes {
    positions: Vec<u32>,
    searches: u32,
}

impl Prefixes {
    pub fn new(positions: impl Iterator<Item = usize>) -> Self {
        let positions = positions.map(|at| u32::try_from(at).expect("fewer than 2^32 names")).collect();
        Self { positions, searches: 0 }
    }

    pub fn first<'a>(&mut self, prefix: &[u8], name: impl Fn(usize) -> &'a [u8]) -> Option<usize> {
        self.matching(prefix, name, |matches, _| matches.min())
    }

    /// The symbol that link.exe exports as `symbol` (on i386 the C symbol,
    /// `_x`) beside those that LLD finds: one that is `x` without a first `?`
    /// or `@` and from its next `@` on, such as the vectorcall `x@@8`, the
    /// method `?x@C@@QEAAXXZ`, or `__@@_PchSym_...` of a precompiled header,
    /// which CMake exports as `__`. C++ names come last. None if several fit.
    pub fn undecorated<'a>(
        &mut self,
        symbol: &[u8],
        i386: bool,
        name: impl Fn(usize) -> &'a [u8] + Copy,
    ) -> Option<usize> {
        let symbol = if i386 { symbol.strip_prefix(b"_")? } else { symbol };
        let mut only = |head: &[u8]| self.only(&[head, symbol, b"@"].concat(), name);
        match (only(b"").ok()?, only(b"@").ok()?) {
            (None, None) => only(b"?").ok()?,
            (one, None) | (None, one) => one,
            _ => None,
        }
    }

    /// The first position of the only name that starts with `prefix`, or
    /// whether several different ones do.
    fn only<'a>(&mut self, prefix: &[u8], name: impl Fn(usize) -> &'a [u8]) -> Result<Option<usize>, Several> {
        self.matching(prefix, name, |matches, name| {
            matches.map(Ok).reduce(|a, b| {
                let (a, b) = (a?, b?);
                if name(a) == name(b) { Ok(a.min(b)) } else { Err(Several) }
            })
        })
        .transpose()
    }

    /// `choose` from the positions of the names that start with `prefix`.
    fn matching<'a, T>(
        &mut self,
        prefix: &[u8],
        name: impl Fn(usize) -> &'a [u8],
        choose: impl FnOnce(&mut dyn Iterator<Item = usize>, &dyn Fn(usize) -> &'a [u8]) -> T,
    ) -> T {
        let at_name = &name;
        let name = |at: u32| at_name(at as usize);
        self.searches = self.searches.saturating_add(1);
        if self.searches <= UNSORTED {
            let matches = self.positions.iter().copied().filter(|&at| name(at).starts_with(prefix));
            return choose(&mut matches.map(|at| at as usize), at_name);
        }
        if self.searches == UNSORTED + 1 {
            self.positions.sort_unstable_by(|&a, &b| name(a).cmp(name(b)).then(a.cmp(&b)));
            self.positions.dedup_by(|later, first| name(*later) == name(*first));
        }
        let start = self.positions.partition_point(|&at| name(at) < prefix);
        let matches = self.positions[start..].iter().copied().take_while(|&at| name(at).starts_with(prefix));
        choose(&mut matches.map(|at| at as usize), at_name)
    }
}

#[cfg(test)]
mod tests {
    use super::{Prefixes, Several};

    #[test]
    fn the_first_name_of_a_prefix_is_the_same_sorted_or_not() {
        let names: Vec<Vec<u8>> = (0..600u32)
            .map(|i| {
                let mut state = i.wrapping_mul(0x9e37_79b9) ^ 0x5bd1;
                (0..state % 5)
                    .map(|_| {
                        state = state.wrapping_mul(0x41c6_4e6d).wrapping_add(0x3039);
                        [b'@', b'_', b'a', 0xff][(state >> 16) as usize % 4]
                    })
                    .collect()
            })
            .collect();
        let listed = |at: usize| at % 7 != 3;
        let mut prefixes = Prefixes::new((0..names.len()).rev().filter(|&at| listed(at)));
        for _ in 0..2 {
            for prefix in &names {
                let first = (0..names.len()).find(|&at| listed(at) && names[at].starts_with(prefix));
                assert_eq!(prefixes.first(prefix, |at| &names[at]), first, "{prefix:?}");
                let mut others = (0..names.len()).filter(|&at| listed(at) && names[at].starts_with(prefix));
                let only = if others.all(|at| names[at] == names[first.unwrap()]) { Ok(first) } else { Err(Several) };
                assert_eq!(prefixes.only(prefix, |at| &names[at]), only, "{prefix:?}");
            }
        }
        assert_eq!(prefixes.first(b"b", |at| &names[at]), None);
        assert_eq!(Prefixes::new(0..0).first(b"", |_| b""), None);
    }

    /// What link.exe 14.44 does: `scripts/vcpkg-corpus/probes/spellings.py`.
    #[test]
    fn undecorated_names_are_link_exes() {
        let find = |symbol: &str, i386, names: &[&str]| {
            Prefixes::new(0..names.len()).undecorated(symbol.as_bytes(), i386, |at| names[at].as_bytes())
        };
        for name in ["n@@8", "n@@_Pch@x", "n@@", "n@8", "n@", "@n@8", "?n@@3HA", "?n@@Q", "?n@s@@YAXXZ", "?n@"] {
            assert_eq!(find("n", false, &["m@8", name, name]), Some(1), "{name}");
            assert_eq!(find("_n", true, &["m@8", name]), Some(1), "{name}");
        }
        for name in ["_n@8", "_n", "n$x", "nn@8", "??n@@YAXXZ", "?n"] {
            assert_eq!(find("n", false, &[name]), None, "{name}");
        }
        assert_eq!(find("n", false, &["?n@@YAXXZ", "n@@8"]), Some(1));
        for pair in [["n@@8", "n@@16"], ["n@@8", "@n@8"], ["n@@8", "n@8"], ["?n@s@@YAXXZ", "?n@t@@YAXXZ"]] {
            assert_eq!(find("n", false, &pair), None, "{pair:?}");
        }
    }

    #[test]
    fn many_prefixes_of_many_names() {
        let names: Vec<Vec<u8>> = (0..200_000).map(|i| format!("_f{i}@8").into_bytes()).collect();
        let mut prefixes = Prefixes::new(0..names.len());
        for (at, name) in names.iter().enumerate() {
            assert_eq!(prefixes.first(&name[..name.len() - 1], |at| &names[at]), Some(at));
        }
    }
}
