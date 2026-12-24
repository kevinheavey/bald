use bald_script_expr::{Assign, AssignId, Expr};
use bald_script_operators::BinOp;
use bald_script_sections::{Command, Sections};

fn check(assignments: impl Iterator<Item = (String, Expr)>, lld: bool) -> Result<(), String> {
    let commands = assignments
        .enumerate()
        .map(|(index, (name, expr))| {
            Command::Assign(Assign {
                wrapped_name: None,
                id: AssignId::from_u32(index as u32),
                name: name.into(),
                expr,
                provide: false,
                overlay_boundary: false,
                hidden: false,
            })
        })
        .collect();
    let mut sections = Sections::from_parsed(commands, vec![], vec![], vec![], vec![], vec![]);
    sections.lld = lld;
    bald_script_early::check(&sections, lld, &|_| true, None).map_err(|error| error.to_string())
}

fn symbol(index: usize) -> Expr {
    Expr::Sym(format!("s{index}").into())
}

/// `name = left op right`, where 0 to 3 are symbols and 4 and 5 the numbers 0 and 1.
type Row = (usize, usize, char, usize);

/// The value, or whether the evaluation divided by zero, reading each symbol afresh.
fn walk(rows: &[Row], lld: bool, at: usize, active: &mut Vec<usize>) -> Result<u64, bool> {
    let mut read = |operand: usize| {
        if operand >= 4 {
            return Ok(operand as u64 - 4);
        }
        let prior = rows[..at].iter().rposition(|row| row.0 == operand);
        let index = prior.or_else(|| rows.iter().position(|row| row.0 == operand)).ok_or(false)?;
        if lld && index >= at {
            return Ok(0);
        }
        if active.contains(&index) {
            return Err(false);
        }
        active.push(index);
        let value = walk(rows, lld, index, active).map_err(|_| false);
        active.pop();
        value
    };
    let (_, left, op, right) = rows[at];
    let (left, right) = (read(left)?, read(right)?);
    match op {
        '+' => Ok(left.wrapping_add(right)),
        '-' => Ok(left.wrapping_sub(right)),
        _ if right == 0 => Err(true),
        _ if lld => Ok(left / right),
        _ => Ok((left as i64).wrapping_div(right as i64) as u64),
    }
}

#[test]
fn shared_results_match_fresh_evaluations() {
    let mut seed = 1u32;
    let mut random = |limit: u32| {
        seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12_345);
        (seed >> 16) as usize % limit as usize
    };
    let mut failures = [0; 2];
    for _ in 0..20_000 {
        let rows: Vec<Row> =
            (0..2 + random(6)).map(|_| (random(4), random(6), ['+', '-', '+', '/'][random(4)], random(6))).collect();
        for lld in [false, true] {
            let operand = |index: usize| Box::new(if index < 4 { symbol(index) } else { Expr::Num(index as u64 - 4) });
            let script = rows.iter().map(|&(name, left, op, right)| {
                let op = match op {
                    '+' => BinOp::Add,
                    '-' => BinOp::Sub,
                    _ => BinOp::Div,
                };
                (format!("s{name}"), Expr::Bin(op, operand(left), operand(right)))
            });
            let expected = (0..rows.len()).any(|at| walk(&rows, lld, at, &mut Vec::new()) == Err(true));
            failures[usize::from(lld)] += u32::from(expected);
            assert_eq!(check(script, lld).is_err(), expected, "lld={lld} {rows:?}");
        }
    }
    assert!(failures.iter().all(|&count| count > 1000 && count < 19_000));
}

/// An unoptimized build needs more than a test thread's 2 MiB for the levels
/// that are read within each other.
#[test]
fn long_chains_that_read_each_symbol_twice() {
    std::thread::Builder::new().stack_size(16 << 20).spawn(check_long_chains).unwrap().join().unwrap();
}

fn check_long_chains() {
    const LAST: usize = 20_000;
    let twice = |index| Expr::Bin(BinOp::Sub, Box::new(symbol(index)), Box::new(symbol(index)));
    let last = || (String::from("q"), Expr::Bin(BinOp::Div, Box::new(Expr::Num(1)), Box::new(symbol(LAST))));
    let first = || (String::from("s0"), Expr::Num(1));
    let links = || (1..=LAST).map(|index| (format!("s{index}"), twice(index - 1)));
    for lld in [false, true] {
        let forward = std::iter::once(first()).chain(links()).chain([last()]);
        assert!(check(forward, lld).unwrap_err().contains("division by zero"));
    }
    // GNU reads later assignments.
    let backward = std::iter::once(last()).chain(links().collect::<Vec<_>>().into_iter().rev()).chain([first()]);
    assert!(check(backward, false).unwrap_err().contains("division by zero"));
}

#[test]
fn a_cycle_that_reads_each_symbol_twice_ends() {
    let links = (0..64).map(|index| {
        let read = || Box::new(symbol((index + 1) % 64));
        (format!("s{index}"), Expr::Cond(Box::new(Expr::Num(1)), read(), read()))
    });
    let divided = Expr::Bin(BinOp::Div, Box::new(Expr::Num(1)), Box::new(symbol(0)));
    assert!(check(links.chain([(String::from("q"), divided)]), false).is_ok());
}
