use bald_par::Once;
use rustc_hash::FxHashMap;
use std::hash::Hash;

/// What following `step` from `name` ends at: its error, or `cyclic` if that
/// repeats a name. `ends` keeps the ends of the names passed.
pub fn end<K: Copy + Eq + Hash, E: Copy>(
    ends: &mut FxHashMap<K, E>,
    mut name: K,
    cyclic: E,
    step: impl Fn(K) -> Result<K, E>,
) -> E {
    let mut path = Vec::new();
    let end = loop {
        if let Some(&end) = ends.get(&name) {
            break end;
        }
        // Until the end is known: meeting `name` again is a cycle.
        ends.insert(name, cyclic);
        path.push(name);
        match step(name) {
            Ok(next) => name = next,
            Err(end) => break end,
        }
    };
    ends.extend(path.into_iter().map(|name| (name, end)));
    end
}

/// Longer chains of aliases are followed once and remembered.
const SHORT: usize = 16;

/// The ends of long chains of aliases, once one is followed.
pub struct Ends<E>(Once<FxHashMap<Box<[u8]>, E>>);

impl<E> Default for Ends<E> {
    fn default() -> Self {
        Self(Once::new())
    }
}

impl<E: Copy + Sync> Ends<E> {
    /// [`end`] for a fixed `step`, whose cycles all pass through `aliases`.
    pub fn follow<'n, I: Iterator<Item = &'n [u8]>>(
        &self,
        mut name: &'n [u8],
        cyclic: E,
        step: impl Fn(&'n [u8]) -> Result<&'n [u8], E> + Sync,
        aliases: impl FnOnce() -> I + Send,
    ) -> E {
        for _ in 0..SHORT {
            match step(name) {
                Ok(next) => name = next,
                Err(end) => return end,
            }
        }
        let ends = self.0.get_or_init(|| {
            let mut ends = FxHashMap::default();
            for alias in aliases() {
                end(&mut ends, alias, cyclic, &step);
            }
            let mut owned = FxHashMap::default();
            for (name, end) in ends {
                owned.insert(name.into(), end);
            }
            owned
        });
        loop {
            if let Some(&end) = ends.get(name) {
                return end;
            }
            match step(name) {
                Ok(next) => name = next,
                Err(end) => return end,
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Ends, end};
    use rustc_hash::FxHashMap;

    #[test]
    fn remembered_ends_are_those_of_a_plain_walk() {
        let mut state = 1u32;
        for size in 1..60usize {
            let next: Vec<usize> = (0..size)
                .map(|at| {
                    state = state.wrapping_mul(0x41c6_4e6d).wrapping_add(0x3039);
                    // Mostly long chains; `size` and up are ends.
                    if state >> 29 == 0 { (state >> 16) as usize % (size + 3) } else { at + 1 }
                })
                .collect();
            let step = |at: usize| next.get(at).copied().ok_or(Some(at));
            let plain = |mut at: usize| {
                for _ in 0..=size {
                    match step(at) {
                        Ok(next) => at = next,
                        Err(end) => return end,
                    }
                }
                None
            };
            let mut ends = FxHashMap::default();
            let names: Vec<Vec<u8>> = (0..size + 3).map(|at| at.to_string().into_bytes()).collect();
            let followed = Ends::default();
            let parse = |name: &[u8]| std::str::from_utf8(name).unwrap().parse::<usize>().unwrap();
            let step_name = |name| step(parse(name)).map(|at| names[at].as_slice());
            for at in (0..size + 3).rev() {
                assert_eq!(end(&mut ends, at, None, step), plain(at));
                let aliases = || names[..size].iter().map(Vec::as_slice);
                assert_eq!(followed.follow(&names[at], None, step_name, aliases), plain(at));
            }
        }
    }
}
