//! Borrow the argument groups consumed by the selected parser. A replay can
//! rewrite a whole group or one of its values without redispatching a value.
use super::ResponseSyntax;
use bald_driver_options::{Driver, scan};

pub(super) enum Group<'a, 'arg> {
    Words { head: &'arg str, values: &'a [&'arg str] },
    LiteralTail(&'a [&'arg str]),
}

impl ResponseSyntax {
    pub(super) fn groups<'a, 'arg>(self, mut words: &'a [&'arg str]) -> impl Iterator<Item = Group<'a, 'arg>> + Clone {
        std::iter::from_fn(move || {
            let (&head, rest) = words.split_first()?;
            if head == "--" && matches!(self, Self::Wasm | Self::Linker { driver: Driver::Native, .. }) {
                words = &[];
                return Some(Group::LiteralTail(rest));
            }
            let count = match self {
                Self::Linker { driver, .. } => scan::operand_count(driver, head, rest.first().copied()),
                Self::Wasm => usize::from(bald_args_spelling::wasm::separate_value(head)),
            };
            let (values, remaining) = rest.split_at(count.min(rest.len()));
            words = remaining;
            Some(Group::Words { head, values })
        })
    }
}

#[cfg(kani)]
mod proofs;
