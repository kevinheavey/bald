//! Which files share a TOC, from where their entries are in the output.

/// Bytes 16-bit offsets from r2 cover, less what aligning the start of a TOC
/// down to 256 bytes can lose.
const REACH: u64 = 0x1_0000 - 248;

/// One file whose code reaches its TOC entries with 16-bit offsets.
pub struct User {
    pub file: usize,
    /// The span of its own TOC sections in the output section, if any.
    pub span: Option<(u64, u64)>,
    /// The GOT slots its small accesses use: indices into the GOT's entries,
    /// sorted, without repeats.
    pub slots: Vec<u32>,
}

/// A TOC after the first.
#[derive(Debug, PartialEq, Eq)]
pub struct Run {
    /// Where the first file's TOC sections start; the end of the section
    /// when no file of this TOC has any.
    pub start: Option<u64>,
    pub slots: Vec<u32>,
}

/// Give each of `users` a TOC, in the order of their TOC sections. The first
/// TOC takes those `fits_first` accepts, until one does not fit; the others
/// begin with copies of the slots they need. `size` is a slot's.
pub fn split(
    users: &mut [User],
    fits_first: impl Fn(&User) -> bool,
    size: impl Fn(u32) -> u64,
) -> (Vec<usize>, Vec<Run>) {
    // A file with GOT slots alone goes by its place on the command line.
    users.sort_by_key(|user| user.file);
    let mut before = 0;
    let mut keyed: Vec<_> = users
        .iter()
        .enumerate()
        .map(|(index, user)| {
            before = user.span.map_or(before, |(start, _)| start);
            (before, user.span.is_none(), index)
        })
        .collect();
    keyed.sort_unstable();
    let mut toc = vec![0; users.len()];
    let mut runs: Vec<Run> = Vec::new();
    // Bytes of the current TOC's slots, and the end of its files' sections.
    let (mut bytes, mut end) = (0, 0);
    for (_, _, index) in keyed {
        let user = &users[index];
        // Later files without sections of their own can still use the first.
        if (runs.is_empty() || user.span.is_none()) && fits_first(user) {
            continue;
        }
        if let Some(run) = runs.last_mut() {
            let new: Vec<u32> =
                user.slots.iter().copied().filter(|slot| run.slots.binary_search(slot).is_err()).collect();
            let grown = bytes + new.iter().map(|&slot| size(slot)).sum::<u64>();
            let start = run.start.or(user.span.map(|span| span.0));
            let last = user.span.map_or(end, |span| span.1.max(end));
            // Sixteen bytes for the alignment of what follows the slots.
            if grown + 16 + last.saturating_sub(start.unwrap_or(last)) <= REACH {
                run.slots.extend(new);
                run.slots.sort_unstable();
                run.start = start;
                (bytes, end) = (grown, last);
                toc[index] = runs.len();
                continue;
            }
        }
        bytes = user.slots.iter().map(|&slot| size(slot)).sum();
        end = user.span.map_or(0, |span| span.1);
        runs.push(Run { start: user.span.map(|span| span.0), slots: user.slots.clone() });
        toc[index] = runs.len();
    }
    (toc, runs)
}

#[cfg(test)]
mod tests {
    use super::{Run, User, split};

    fn user(file: usize, span: Option<(u64, u64)>, slots: &[u32]) -> User {
        User { file, span, slots: slots.to_vec() }
    }

    #[test]
    fn a_full_toc_starts_the_next_at_the_file_that_does_not_fit() {
        let mut users: Vec<_> =
            (0..5).map(|i| user(i, Some((i as u64 * 0x6000, (i as u64 + 1) * 0x6000)), &[])).collect();
        let first = |user: &User| user.span.unwrap().1 <= 0xff00;
        let (tocs, runs) = split(&mut users, first, |_| 8);
        assert_eq!(tocs, [0, 0, 1, 1, 2]);
        assert_eq!(runs.iter().map(|run| run.start).collect::<Vec<_>>(), [Some(0xc000), Some(0x1_8000)]);
    }

    #[test]
    fn later_tocs_hold_each_slot_they_use_once() {
        let mut users = vec![
            user(0, Some((0, 0x8000)), &[0]),
            user(1, Some((0x8000, 0x1_0000)), &[0, 2]),
            user(2, Some((0x1_0000, 0x1_4000)), &[2, 3]),
            user(3, None, &[3, 9000]),
        ];
        let (tocs, runs) = split(&mut users, |user| user.file == 0, |_| 16);
        assert_eq!(tocs, [0, 1, 1, 1]);
        assert_eq!(runs, [Run { start: Some(0x8000), slots: vec![0, 2, 3, 9000] }]);
    }

    #[test]
    fn files_without_sections_make_a_toc_at_the_end() {
        let slots: Vec<u32> = (0..8000).collect();
        let more: Vec<u32> = (8000..16000).collect();
        let mut users = vec![user(0, None, &slots), user(1, None, &more), user(2, None, &slots[..10])];
        let first = |user: &User| user.slots.last().is_none_or(|&slot| slot < 8100);
        let (tocs, runs) = split(&mut users, first, |_| 8);
        assert_eq!(tocs, [0, 1, 0]);
        assert_eq!(runs, [Run { start: None, slots: more }]);
    }
}
