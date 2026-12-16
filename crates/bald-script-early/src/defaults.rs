//! Compact query plan for the eight GNU default-bound names.
use crate::{FactKind, SortedFacts, default_provided};
use bald_script_expr::{AssignId, Expr};
use bald_script_sections::Sections;
pub const NAMES: [&[u8]; 8] = [b"_end", b"_edata", b"__bss_start", b"end", b"edata", b"_etext", b"etext", b"__etext"];
fn bit(name: &[u8]) -> u8 {
    match name {
        b"_end" => 1,
        b"_edata" => 2,
        b"__bss_start" => 4,
        b"end" => 8,
        b"edata" => 16,
        b"_etext" => 32,
        b"etext" => 64,
        b"__etext" => 128,
        _ => 0,
    }
}
#[expect(clippy::wildcard_enum_match_arm)]
fn references<const VALUES: bool>(script: &Sections) -> u8 {
    script
        .refs(|expression, names| match expression {
            Expr::Num(_) | Expr::Dot => (),
            _ if VALUES => expression.value_refs(names),
            _ => expression.symbol_refs(names),
        })
        .into_iter()
        .fold(0, |mask, name| mask | bit(name))
}
#[derive(Clone, Copy, Default)]
pub struct Queries {
    explicit: u8,
    user: u8,
    input: u8,
    demanded: u8,
}
impl Queries {
    pub fn new(script: &Sections, facts: Option<&SortedFacts>, used: impl Fn(AssignId) -> bool) -> Self {
        let mut queries = Self::default();
        let mut providers = 0;
        for assignment in script.symbol_assignments() {
            let bit = bit(&assignment.name);
            if bit == 0 {
                continue;
            }
            if assignment.provide {
                providers |= bit;
            } else {
                queries.explicit |= bit;
            }
            if used(assignment.id) {
                queries.demanded |= bit;
            }
        }
        let references = references::<false>(script);
        if references | providers | queries.explicit == 0 {
            return queries;
        }
        if references != 0 {
            queries.demanded |= self::references::<true>(script);
        }
        if let Some(facts) = facts {
            for fact in facts.iter().filter(|fact| fact.kind == FactKind::Provide && fact.value) {
                queries.input |= bit(&fact.name);
            }
        }
        if providers != 0 {
            let (mut referenced, mut seen) = (0, 0);
            for assignment in script.symbol_assignments() {
                let bit = bit(&assignment.name);
                if assignment.provide
                    && bit & !seen != 0
                    && referenced & bit != 0
                    && !default_provided(facts, assignment.id)
                {
                    queries.user |= bit;
                }
                seen |= bit;
                if !assignment.provide && providers & !seen != 0 {
                    let mut names = Vec::new();
                    assignment.expr.value_refs(&mut names);
                    referenced |= names.into_iter().fold(0, |mask, name| mask | self::bit(name));
                }
            }
        }
        queries
    }
    pub fn explicit(self, name: &[u8]) -> bool {
        self.explicit & bit(name) != 0
    }
    pub fn user(self, name: &[u8]) -> bool {
        self.user & bit(name) != 0
    }
    pub fn input(self, name: &[u8]) -> bool {
        self.input & bit(name) != 0
    }
    pub fn demanded(self, name: &[u8]) -> bool {
        self.demanded & bit(name) != 0
    }
}
