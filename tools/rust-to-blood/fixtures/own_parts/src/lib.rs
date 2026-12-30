//! Parts that a pattern tests and lends as `&mut` at once, and enums in lists, taken out and put back.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Op {
    And,
    Or,
    Add,
}

#[derive(PartialEq, Eq, Debug)]
pub enum Expr {
    Num(u64),
    Align(Option<Box<Expr>>, Box<Expr>),
    Bin(Op, Box<Expr>, Box<Expr>),
}

pub fn explicit(expression: &mut Expr) {
    match expression {
        Expr::Align(value @ None, alignment) => {
            *value = Some(Box::new(Expr::Num(0)));
            explicit(alignment);
        }
        Expr::Bin(op @ (Op::And | Op::Or), a, b) => {
            explicit(a);
            if matches!(op, Op::And) {
                explicit(b);
            }
            *op = Op::Add;
        }
        _ => {}
    }
}

fn num(n: u64) -> Box<Expr> {
    Box::new(Expr::Num(n))
}

#[test]
fn parts_with_a_pattern() {
    let mut a = Expr::Align(None, Box::new(Expr::Align(None, num(2))));
    explicit(&mut a);
    assert_eq!(a, Expr::Align(Some(num(0)), Box::new(Expr::Align(Some(num(0)), num(2)))));
    for (op, now) in [(Op::And, true), (Op::Or, false), (Op::Add, false)] {
        let mut b = Expr::Bin(op, num(1), Box::new(Expr::Align(None, num(3))));
        explicit(&mut b);
        let second = Box::new(Expr::Align(now.then(|| num(0)), num(3)));
        assert_eq!(b, Expr::Bin(Op::Add, num(1), second));
    }
    let mut c = Expr::Align(Some(num(5)), num(2));
    explicit(&mut c);
    assert_eq!(c, Expr::Align(Some(num(5)), num(2)));
}

pub enum Command {
    Assign(Box<Expr>, String),
    Output(Vec<u32>, bool),
}

/// None of the variants is without fields.
pub fn in_a_list(commands: &mut [Command], most: usize) -> Result<usize, String> {
    let mut sum = 0;
    for command in commands {
        match command {
            Command::Output(list, seen) => {
                list.push(9);
                if list.len() > most {
                    return Err(format!("{} items", list.len()));
                }
                *seen = true;
                sum += list.len();
            }
            Command::Assign(e, name) => {
                explicit(e);
                name.push('!');
            }
        }
    }
    Ok(sum)
}

fn shown(commands: &[Command]) -> String {
    let one = |c: &Command| match c {
        Command::Assign(e, name) => format!("{name}{}", matches!(**e, Expr::Align(Some(_), _))),
        Command::Output(list, seen) => format!("{list:?}{seen}"),
    };
    commands.iter().map(one).collect::<Vec<_>>().join(" ")
}

#[test]
fn commands_in_a_list() {
    let align = Box::new(Expr::Align(None, num(1)));
    let mut commands = vec![
        Command::Assign(align, "a".to_owned()),
        Command::Output(vec![], false),
        Command::Output(vec![1, 2], false),
    ];
    assert_eq!(in_a_list(&mut commands, 3), Ok(4));
    assert_eq!(shown(&commands), "a!true [9]true [1, 2, 9]true");
    assert_eq!(in_a_list(&mut commands, 3), Err("4 items".to_owned()));
    assert_eq!(shown(&commands), "a!!true [9, 9]true [1, 2, 9, 9]true");
}

pub fn before(e: &mut Expr, deny: bool) -> Result<(), String> {
    match e {
        Expr::Num(0) | Expr::Align(None, _) if deny => return Err("denied".to_owned()),
        Expr::Align(Some(first), second) => {
            before(first, deny)?;
            before(second, deny)?;
        }
        Expr::Num(n) => *n += 1,
        Expr::Align(None, a) => before(a, deny)?,
        Expr::Bin(..) => {}
    }
    Ok(())
}

#[test]
fn alternatives_first() {
    let mut e = Expr::Align(Some(num(1)), num(0));
    assert_eq!(before(&mut e, true), Err("denied".to_owned()));
    assert_eq!(e, Expr::Align(Some(num(2)), num(0)));
    assert_eq!(before(&mut e, false), Ok(()));
    assert_eq!(e, Expr::Align(Some(num(3)), num(1)));
}
