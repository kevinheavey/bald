//! How long the layout of a script may take to settle.
use bald_layout_script_types::{ScriptItem, ScriptSecPlan};
use bald_script_expr::Expr;
use bald_script_operators::BinOp;
use bald_script_sections::Sections;

/// The rounds that a script gets before it is refused.
///
/// A round gives one more value to the assignment or address that reads it, so a chain in which each
/// reads the one before needs a round for each. A script rarely needs more than a few, and one whose values
/// change for ever gets no layout.
#[cold]
pub fn most(script: &Sections, plans: &[ScriptSecPlan]) -> usize {
    let items = plans.iter().flat_map(|plan| &plan.items);
    let read = items.filter(|item| !matches!(item, ScriptItem::Input { .. })).count() + script.commands().len();
    // Both the address and the size of a section can wait for a round.
    let most = 32 + 2 * read;
    let count = |of: fn(&Expr) -> bool| {
        script.refs(|expr, found| found.extend(expr.any(&|part| of(part)).then_some(b"".as_slice()))).len()
    };
    if most <= 256 || count(stops) != 0 {
        return most;
    }
    // Each output in a region follows from whether that output was allocated a round ago.
    let regional = if script.regions().is_empty() { 0 } else { script.names().count() };
    most.min(256 + 2 * (count(waits) + regional))
}

/// Whether the value may come from the round before. `.` never does.
#[expect(clippy::wildcard_enum_match_arm)]
fn waits(expr: &Expr) -> bool {
    match expr {
        Expr::Num(_) | Expr::Dot | Expr::Constant(_) => false,
        Expr::DataSegmentRelroEnd(..) => true,
        _ => expr.children().next().is_none(),
    }
}

/// Whether the operation can end the growth of its operands, after any number of rounds.
fn stops(expr: &Expr) -> bool {
    let grows = |op: &BinOp| matches!(op, BinOp::Add | BinOp::Sub);
    match expr {
        Expr::Bin(op, ..) => !grows(op),
        Expr::Chain(_, rest) => !rest.iter().all(|(op, _)| grows(op)),
        Expr::Not(_) | Expr::LogicalNot(_) | Expr::Cond(..) | Expr::Max(..) | Expr::Min(..) | Expr::Log2Ceil(_) => true,
        Expr::Num(_)
        | Expr::Dot
        | Expr::CommandLine(_)
        | Expr::Sym(_)
        | Expr::Neg(_)
        | Expr::Align(..)
        | Expr::Addr(_)
        | Expr::LoadAddr(_)
        | Expr::Origin(_)
        | Expr::Length(_)
        | Expr::SizeOf(_)
        | Expr::AlignOf(_)
        | Expr::SizeOfHeaders
        | Expr::Defined(_)
        | Expr::Constant(_)
        | Expr::Absolute(_)
        | Expr::SegmentStart(..)
        | Expr::Assert(..)
        | Expr::DataSegmentAlign(..)
        | Expr::DataSegmentRelroEnd(..)
        | Expr::DataSegmentEnd(_) => false,
    }
}
