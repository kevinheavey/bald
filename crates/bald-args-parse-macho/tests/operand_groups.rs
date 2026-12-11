#![cfg(kani)]

use bald_driver_options::macho_arity as arity;

#[allow(dead_code, reason = "only the group reader is under proof")]
mod operands {
    include!("../src/operands.rs");
}

const WORDS: [&str; 9] = ["--", "-help", "", "-fatal_warnings", "file.o", "-alias", "--", "-v", "tail"];

struct Cursor {
    at: u8,
    end: u8,
}

impl Iterator for Cursor {
    type Item = &'static str;

    fn next(&mut self) -> Option<Self::Item> {
        if self.at == self.end {
            return None;
        }
        let word = WORDS[usize::from(self.at)];
        self.at += 1;
        Some(word)
    }
}

fn check<const N: usize>(cursor: &mut Cursor, grammar_width: u8) {
    let start = cursor.at;
    let remaining = cursor.end - start;
    let group = operands::take_group::<N>(cursor);
    assert_eq!(group.is_some(), remaining >= grammar_width);
    assert_eq!(cursor.at, start + remaining.min(grammar_width));
    if let Some(words) = group {
        for (i, word) in words.into_iter().enumerate() {
            assert!(std::ptr::eq(word, WORDS[usize::from(start) + i]));
        }
    }
}

#[kani::proof]
#[kani::unwind(10)]
fn compound_options_claim_exactly_their_operands_across_adjacent_groups() {
    let end: u8 = kani::any();
    kani::assume(usize::from(end) <= WORDS.len());
    let mut cursor = Cursor { at: 0, end };
    let width: u8 = kani::any();
    match width {
        2 => check::<{ arity::ALIAS }>(&mut cursor, 2),
        3 => check::<{ arity::SECTALIGN }>(&mut cursor, 3),
        _ => check::<{ arity::RENAME_SECTION }>(&mut cursor, 4),
    }
    check::<{ arity::RENAME_SECTION }>(&mut cursor, 4);
    kani::cover!(width == 4 && end == 9 && cursor.at == 8);
    kani::cover!(width == 3 && end == 6 && cursor.at == 6);
    kani::cover!(width == 2 && end == 1 && cursor.at == 1);
}
