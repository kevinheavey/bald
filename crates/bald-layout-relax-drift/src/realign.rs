//! Where a script's own alignments let an output section's contents drift.
//!
//! Addresses in a section keep their distance as long as its padding does. A
//! script can align the location counter inside a section to more than the
//! section itself is (`. = ALIGN(16);` in one aligned to 4): that padding
//! depends on where the section starts, which moves as code shrinks.
use bald_layout_merge_types::OutputSection;
use bald_script_expr::Expr;
use bald_script_operators::BinOp;
use bald_script_sections::{Command, SecCommand, Sections};

/// The alignments a script asks for between contents of one section, beyond
/// the section's own.
#[derive(Default)]
pub struct Realigned {
    alignments: Vec<u64>,
    /// How far past the location counter `__global_pointer$` is set here.
    gp_bias: Option<u64>,
}

impl Realigned {
    pub fn of(script: Option<&Sections>, section: &OutputSection) -> Self {
        let mut found = Self::default();
        let (Some(script), Some(command)) = (script, section.script_id()) else { return found };
        let Command::Output(output) = command.lookup(script.commands()) else { return found };
        let (mut pending, mut started) = (Vec::new(), false);
        for command in &output.body {
            match command {
                SecCommand::Assign(assign) if assign.name == "__global_pointer$" => {
                    alignments(&assign.expr, &mut pending);
                    found.gp_bias = if let Expr::Dot = &assign.expr {
                        Some(0)
                    } else if let Expr::Bin(BinOp::Add, dot, bias) = &assign.expr
                        && let (Expr::Dot, Expr::Num(bias)) = (&**dot, &**bias)
                    {
                        Some(*bias)
                    } else {
                        None
                    };
                }
                SecCommand::Assign(assign) => {
                    // What comes before any contents moves them all alike.
                    if started && assign.is_dot() {
                        alignments(&assign.expr, &mut pending);
                    }
                    continue;
                }
                SecCommand::Input(_) | SecCommand::Data(_) => {}
                SecCommand::Fill(_) => continue,
            }
            started = true;
            found.alignments.extend(pending.drain(..).filter(|&align| align > section.align));
        }
        found
    }

    /// By how much the distance between `gp` and `addr` can change: by less
    /// than the largest alignment with a boundary between `addr` and the
    /// place `gp` was set at.
    #[inline]
    pub fn margin(&self, gp: u64, addr: u64) -> u64 {
        if self.alignments.is_empty() { 0 } else { self.crossed(gp, addr) }
    }

    #[cold]
    fn crossed(&self, gp: u64, addr: u64) -> u64 {
        let crosses = |align: u64| {
            self.gp_bias.is_none_or(|bias| {
                let place = gp.wrapping_sub(bias);
                place.min(addr) / align != place.max(addr) / align
            })
        };
        self.alignments.iter().copied().filter(|&align| crosses(align)).max().unwrap_or(0)
    }

    pub fn largest(&self) -> u64 {
        self.alignments.iter().copied().max().unwrap_or(0)
    }
}

/// The alignments `expr` rounds to: `ALIGN(n)`, `& ~(n - 1)` and `% n`.
fn alignments(expr: &Expr, out: &mut Vec<u64>) {
    let number = |expr: &Expr| if let Expr::Num(n) = expr { Some(*n) } else { None };
    #[expect(clippy::wildcard_enum_match_arm)]
    let align = match expr {
        Expr::Align(_, align) => Some(number(align).unwrap_or(super::PINNED_SLACK)),
        Expr::Bin(BinOp::And, a, b) => number(b).or_else(|| number(a)).map(u64::wrapping_neg),
        Expr::Bin(BinOp::Mod, _, n) => number(n),
        _ => None,
    };
    out.extend(align.filter(|&align| align > 1));
    expr.children().for_each(|child| alignments(child, out));
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_boundaries_between_gp_and_the_address_count() {
        let realigned = Realigned { alignments: vec![16, 4096], gp_bias: Some(0x800) };
        let gp = 0x12000 + 0x800;
        assert_eq!(realigned.margin(gp, 0x1200c), 0);
        assert_eq!(realigned.margin(gp, 0x12010), 16);
        assert_eq!(realigned.margin(gp, 0x12fff), 16);
        assert_eq!(realigned.margin(gp, 0x13000), 4096);
        // Not told where gp was set: any boundary may be between.
        let realigned = Realigned { gp_bias: None, ..realigned };
        assert_eq!(realigned.margin(gp, 0x1200c), 4096);
        assert_eq!(Realigned::default().margin(gp, 0x13000), 0);
    }

    #[test]
    fn alignments_are_found_in_each_spelling() {
        let found = |expr: &Expr| {
            let mut out = Vec::new();
            alignments(expr, &mut out);
            out
        };
        let dot = || Box::new(Expr::Dot);
        let bin = |op, a, b| Expr::Bin(op, a, Box::new(b));
        assert_eq!(found(&Expr::Align(None, Box::new(Expr::Num(64)))), [64]);
        assert_eq!(found(&Expr::Align(Some(dot()), dot())), [super::super::PINNED_SLACK]);
        let up = bin(BinOp::Add, dot(), Expr::Num(15));
        assert_eq!(found(&bin(BinOp::And, Box::new(up), Expr::Num(!15))), [16]);
        assert_eq!(found(&bin(BinOp::Mod, dot(), Expr::Num(8))), [8]);
        assert_eq!(found(&bin(BinOp::Add, dot(), Expr::Num(8))), []);
    }
}
