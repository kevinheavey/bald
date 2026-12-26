//! How long the layout of a script may take to settle.
use bald_layout_script_types::{ScriptItem, ScriptSecPlan};
use bald_script_expr::Expr;
use bald_script_operators::BinOp;
use bald_script_sections::{Command, Sections};
use rustc_hash::FxHashMap;

/// The rounds that a script gets before it is refused.
///
/// A round gives one more value to the assignment or address that reads it, so a chain in which each
/// reads the one before needs a round for each. A script rarely needs more than a few, and one whose values
/// change for ever gets no layout. The rounds of one that is sure to change for ever end here.
#[cold]
pub fn most(script: &Sections, plans: &[ScriptSecPlan]) -> usize {
    let items = plans.iter().flat_map(|plan| &plan.items);
    let read = items.filter(|item| !matches!(item, ScriptItem::Input { .. })).count() + script.commands().len();
    // Both the address and the size of a section can wait for a round.
    let most = 32 + 2 * read;
    let count = |of: fn(&Expr) -> bool| {
        script.refs(|expr, found| found.extend(expr.any(&|part| of(part)).then_some(b"".as_slice()))).len()
    };
    if grows_for_ever(script) {
        return 0;
    }
    if most <= 256 || count(stops) != 0 {
        return most;
    }
    // Each output in a region follows from whether that output was allocated a round ago.
    let regional = if script.regions().is_empty() { 0 } else { script.names().count() };
    most.min(256 + 2 * (count(waits) + regional))
}

/// Whether assignments such as `a = b + 1; b = a + 1;` read each other in a circle, and nothing but further sums
/// of this kind reads them. No values satisfy such a circle, and nothing else in the script can fail over them.
fn grows_for_ever(script: &Sections) -> bool {
    // What each assignment reads and adds, or nothing if it is of another kind.
    let mut sums: FxHashMap<&[u8], Option<(&[u8], u64)>> = FxHashMap::default();
    for (index, command) in script.commands().iter().enumerate() {
        for assign in command.assignments() {
            let plain = matches!(command, Command::Assign(_)) && !assign.provide && !assign.is_dot();
            let name = assign.name.as_bytes();
            let sum = sum(&assign.expr)
                .filter(|&(read, _)| plain && read != name && !script.dropped(index))
                .filter(|_| !script.default_overrides(name));
            sums.entry(name).and_modify(|first| *first = None).or_insert(sum);
        }
    }
    // Whether each leads to such a circle, once that is known.
    let mut leads: FxHashMap<&[u8], Option<bool>> = FxHashMap::default();
    for &start in sums.keys() {
        let (mut path, mut at) = (Vec::new(), start);
        let circular = loop {
            match (leads.get(at), sums.get(at)) {
                (Some(&Some(known)), _) => break known,
                (Some(None), _) => {
                    let circle = path.iter().skip_while(|&&(name, _)| name != at);
                    break circle.map(|&(_, step)| step).sum::<u64>() != 0;
                }
                (None, Some(&Some((read, step)))) => {
                    leads.insert(at, None);
                    path.push((at, step));
                    at = read;
                }
                (None, _) => break false,
            }
        };
        for (name, _) in path {
            leads.insert(name, Some(circular));
        }
    }
    let growing = |name: &[u8]| leads.get(name) == Some(&Some(true));
    let count = leads.values().filter(|&&leads| leads == Some(true)).count();
    // Each of them has one read.
    count != 0 && script.refs(Expr::symbol_refs).into_iter().filter(|name| growing(name)).count() == count
}

/// The symbol that a plain sum reads, and the small number that it adds.
#[expect(clippy::wildcard_enum_match_arm)]
fn sum(expr: &Expr) -> Option<(&[u8], u64)> {
    let (name, step) = match expr {
        Expr::Sym(name) => (name, 0),
        Expr::Bin(BinOp::Add, left, right) => match (&**left, &**right) {
            (Expr::Sym(name), &Expr::Num(step)) | (&Expr::Num(step), Expr::Sym(name)) => (name, step),
            _ => return None,
        },
        _ => return None,
    };
    (step <= u64::from(u32::MAX)).then_some((name.as_bytes(), step))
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
