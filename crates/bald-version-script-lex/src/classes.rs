//! Bracket expressions in the words of GNU version scripts.
use bald_symbol_class::{ClassMember, class_member, collating_symbol};

/// The steps that failed scans of one script took, a bit for each byte. What
/// follows a step depends only on where it starts, so a scan that comes to one
/// of them fails too, and a script full of unclosed brackets is read once.
#[derive(Default)]
pub(crate) struct Classes {
    failed: Vec<u64>,
    /// Where the last byte that no expression may hold is, once looked for.
    last_refused: Option<Option<usize>>,
}

impl Classes {
    /// The length of the bracket expression at `start`, as `character_class_len`
    /// has it, if it holds only ASCII bytes and its colons come in pairs.
    pub(crate) fn len(&mut self, b: &[u8], start: usize) -> Option<usize> {
        let first = start + 1 + usize::from(matches!(b.get(start + 1), Some(b'!' | b'^')));
        let mut at = first;
        // `character_class_len` tests for a NUL byte: only one in the set
        // makes an empty class name valid.
        let mut nul = false;
        loop {
            let &byte = b.get(at)?;
            if at != first {
                if byte == b']' {
                    return Some(at + 1 - start);
                }
                if !nul && !self.step(b, at) {
                    return None;
                }
            }
            let step = at;
            if b[at..].starts_with(b"[::]") {
                if !nul {
                    // An unknown class name takes the rest of the script.
                    let last = *self.last_refused.get_or_insert_with(|| (0..b.len()).rev().find(|&at| refused(b, at)));
                    return last.is_none_or(|last| last < at).then(|| b.len() - start);
                }
                at += 4;
                continue;
            }
            at += match class_member(&b[at..]) {
                ClassMember::Range(first, _, width) => {
                    nul |= first == 0;
                    width
                }
                ClassMember::Broken(from) if nul => from + collating_symbol(&b[at + from..])?,
                ClassMember::Open(_) | ClassMember::Broken(_) => return None,
            };
            if (step..at).any(|at| refused(b, at)) {
                return None;
            }
        }
    }

    /// Note a step at `at`, unless a scan before took it.
    fn step(&mut self, b: &[u8], at: usize) -> bool {
        if self.failed.is_empty() {
            self.failed = vec![0; b.len() / 64 + 1];
        }
        let bit = 1 << (at % 64);
        let new = self.failed[at / 64] & bit == 0;
        self.failed[at / 64] |= bit;
        new
    }
}

/// Whether the byte at `at` is not ASCII or a colon left without a partner.
fn refused(b: &[u8], at: usize) -> bool {
    match b[at] {
        b':' if b.get(at + 1) != Some(&b':') => {
            b[..=at].iter().rev().take_while(|&&byte| byte == b':').count() % 2 == 1
        }
        byte => !byte.is_ascii(),
    }
}

#[cfg(test)]
mod tests {
    use super::Classes;

    fn simple(b: &[u8], start: usize) -> Option<usize> {
        let len = bald_symbol_class::character_class_len(&b[start..])?;
        let class = &b[start..start + len];
        let paired = class.split(|&byte| byte != b':').all(|colons| colons.len() % 2 == 0);
        (class.is_ascii() && paired).then_some(len)
    }

    /// As the tokenizer asks: in order, and not within an expression found.
    fn check(b: &[u8]) -> usize {
        let (mut classes, mut at, mut found) = (Classes::default(), 0, 0);
        while at < b.len() {
            let len = (b[at] == b'[').then(|| classes.len(b, at)).flatten();
            if b[at] == b'[' {
                assert_eq!(len, simple(b, at), "{at} of {:?}", bstr::BStr::new(b));
            }
            found += usize::from(len.is_some());
            at += len.unwrap_or(1);
        }
        found
    }

    #[test]
    fn failed_scans_change_no_later_expression() {
        let bytes = b"[[[[]]]!^::::..==--\\\\ab;\0\xff";
        let mut state = 1u64;
        let mut found = 0;
        for _ in 0..300_000 {
            let mut pick = |limit: usize| {
                state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                (state >> 33) as usize % limit
            };
            let (len, kinds) = (pick(24), bytes.len() - pick(3));
            let text: Vec<u8> = (0..len).map(|_| bytes[pick(kinds)]).collect();
            found += check(&text);
        }
        assert!(found > 50_000, "{found}");
    }

    #[test]
    fn many_refused_brackets_are_read_once() {
        for (piece, end) in
            [("[a b;", "a:b]"), ("[[.a", "]"), ("[\\", "\\]"), ("[a", ""), ("[[::]", ":]"), ("[^-", "\u{e9}]")]
        {
            let text = piece.repeat(400_000) + end;
            let (b, mut classes) = (text.as_bytes(), Classes::default());
            let found = (0..b.len()).filter(|&at| b[at] == b'[').filter_map(|at| classes.len(b, at));
            assert!(found.sum::<usize>() < 2 * b.len(), "{piece}");
        }
    }
}
