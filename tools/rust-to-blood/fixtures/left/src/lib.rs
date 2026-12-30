//! Values that a pattern takes apart, or leaves whole for the code that runs when it does not match.
#[derive(Clone, Debug, PartialEq)]
pub struct Out {
    name: String,
    n: u32,
}
#[derive(Clone, Debug, PartialEq)]
pub enum Command {
    Output(Out),
    Assign(String),
    Pair(String, Vec<u8>),
    Plain,
}

pub fn a_let_else(list: Vec<Command>) -> Vec<Command> {
    let mut done = Vec::new();
    for command in list {
        let Command::Output(mut output) = command else {
            done.push(command);
            continue;
        };
        output.n += 1;
        done.insert(0, Command::Output(output));
    }
    done
}
pub fn b_if_let(command: Command) -> Command {
    if let Command::Output(mut output) = command {
        output.n = 9;
        Command::Output(output)
    } else {
        command
    }
}
pub fn c_match(command: Command) -> Command {
    match command {
        Command::Output(output) => Command::Assign(output.name),
        _ => command,
    }
}
pub fn d_match_binding(command: Command) -> Command {
    match command {
        Command::Pair(a, _) => Command::Assign(a),
        other => other,
    }
}
pub fn e_chain(command: Command, on: bool) -> Command {
    if on && let Command::Output(output) = command { Command::Assign(output.name) } else { command }
}
pub fn f_chain_after(command: Command, on: bool) -> (String, usize) {
    if let Command::Assign(text) = command
        && on
    {
        (text, 1)
    } else {
        (String::new(), 0)
    }
}
pub fn g_option(text: Option<String>, n: &mut u32) -> Option<String> {
    let Some(text) = text else {
        *n += 1;
        return text;
    };
    Some(text + "!")
}
pub fn h_result(r: Result<String, Vec<u8>>) -> Result<String, Vec<u8>> {
    if let Ok(text) = r { Ok(text + "?") } else { r }
}
pub fn i_after(command: Command) -> usize {
    if let Command::Plain = command {
        return 0;
    }
    let Command::Pair(_, ref list) = command else { return usize::from(command == Command::Plain) + 1 };
    list.len()
}
pub fn j_part(command: Command) -> (Vec<u8>, bool) {
    if let Command::Pair(_, list) = command { (list, true) } else { (Vec::new(), matches!(command, Command::Plain)) }
}
pub fn k_later(command: Command) -> Command {
    let n = if let Command::Output(output) = &command { output.n } else { 3 };
    if n == 3
        && let Command::Assign(text) = command
    {
        return Command::Pair(text, vec![1]);
    }
    Command::Plain
}
pub struct Holder {
    command: Command,
    spare: u32,
}
pub fn l_field(holder: Holder) -> (Command, u32) {
    let Command::Output(output) = holder.command else { return (holder.command, holder.spare) };
    (Command::Assign(output.name), 1)
}
pub fn m_nested(pair: (Command, u32)) -> (Command, u32) {
    let (Command::Assign(text), 1) = pair else { return pair };
    (Command::Pair(text, Vec::new()), 2)
}
pub fn n_else_if(command: Command) -> Command {
    if let Command::Output(output) = command {
        Command::Assign(output.name)
    } else if let Command::Assign(text) = command {
        Command::Pair(text, vec![7])
    } else {
        command
    }
}
pub fn o_guard(command: Command) -> Command {
    match command {
        Command::Output(output) if output.n > 3 => Command::Assign(output.name),
        Command::Output(_) => command,
        Command::Assign(text) => Command::Pair(text, vec![]),
        _ => command,
    }
}
pub fn p_while(mut command: Command) -> Command {
    while let Command::Output(output) = command {
        command = if output.n > 3 {
            Command::Assign(output.name)
        } else {
            Command::Output(Out { n: output.n + 1, ..output })
        };
    }
    command
}
pub enum Boxed {
    Output(Box<Out>),
    Other,
}
impl Boxed {
    pub fn output(&self) -> Option<&Out> {
        let Self::Output(output) = self else { return None };
        Some(output)
    }
    pub fn name(&self) -> &str {
        match self {
            Self::Output(output) => &output.name,
            Self::Other => "",
        }
    }
    pub fn long(&self) -> Option<&str> {
        if let Self::Output(output) = self
            && output.n > 3
        {
            Some(&output.name)
        } else {
            None
        }
    }
}
/// One arm comes before those that take nothing.
pub fn q_between(command: Command) -> Command {
    match command {
        Command::Output(output) if output.n > 3 => Command::Assign(output.name),
        Command::Plain => Command::Pair(format!("{command:?}"), Vec::new()),
        Command::Assign(text) => Command::Pair(text, vec![4]),
        Command::Output(_) | Command::Pair(..) => command,
    }
}
pub fn t_asked(command: Command) -> Command {
    match command {
        Command::Plain => command,
        Command::Assign(ref text) if text.is_empty() => Command::Plain,
        other => other,
    }
}
/// The last arm takes everything, and would have to come before the first.
pub fn mixed(command: Command) -> Command {
    match command {
        Command::Plain => command,
        Command::Output(output) => Command::Assign(output.name),
        other => other,
    }
}
pub fn r_twice(command: Command) -> Command {
    match command {
        Command::Plain | Command::Assign(_) => {}
        Command::Output(output) => return Command::Assign(output.name),
        Command::Pair(..) => {}
    }
    command
}
pub fn s_turns(mut command: Command) -> (u32, Command) {
    let mut turns = 0;
    loop {
        turns += 1;
        if let Command::Pair(text, list) = command {
            return (turns, Command::Pair(text, list[1..].to_vec()));
        }
        if turns == 3 {
            command = Command::Pair("late".into(), vec![0, 1])
        }
    }
}
impl Command {
    pub fn output(&self) -> Option<&Out> {
        let Self::Output(output) = self else { return None };
        Some(output)
    }
    pub fn name(&self) -> &str {
        let Self::Output(output) = self else { return "" };
        &output.name
    }
    pub fn bytes(&self) -> Option<&[u8]> {
        if let Self::Pair(_, bytes) = self { Some(bytes) } else { None }
    }
    pub fn small(&self) -> Option<&u32> {
        let Self::Output(Out { n, .. }) = self else { return None };
        Some(n)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn all() -> Vec<Command> {
        let out = |n| Command::Output(Out { name: "o".into(), n });
        vec![out(1), Command::Assign("a".into()), out(5), Command::Pair("p".into(), vec![1, 2]), Command::Plain]
    }
    fn shown(f: impl Fn(Command) -> Command) -> String {
        all().into_iter().map(|c| format!("{:?};", f(c))).collect()
    }
    macro_rules! same { ($($name:ident: $($f:expr => $text:expr),+;)*) => { $(#[test] fn $name() { $(assert_eq!($f, $text);)+ })* } }
    same! {
        a: format!("{:?}", a_let_else(all())) => A;
        b: shown(b_if_let) => B;
        c: shown(c_match) => C;
        d: shown(d_match_binding) => D;
        e: shown(|c| e_chain(c, true)) => E, shown(|c| e_chain(c, false)) => E2;
        n: shown(n_else_if) => N;
        o: shown(o_guard) => O;
        p: shown(p_while) => P;
        k: shown(k_later) => K;
        q: shown(q_between) => Q;
        r: shown(r_twice) => R;
        t: shown(t_asked) => T;
    }
    const A: &str =
        r#"[Output(Out { name: "o", n: 6 }), Output(Out { name: "o", n: 2 }), Assign("a"), Pair("p", [1, 2]), Plain]"#;
    const B: &str =
        r#"Output(Out { name: "o", n: 9 });Assign("a");Output(Out { name: "o", n: 9 });Pair("p", [1, 2]);Plain;"#;
    const C: &str = r#"Assign("o");Assign("a");Assign("o");Pair("p", [1, 2]);Plain;"#;
    const D: &str = r#"Output(Out { name: "o", n: 1 });Assign("a");Output(Out { name: "o", n: 5 });Assign("p");Plain;"#;
    const E: &str = r#"Assign("o");Assign("a");Assign("o");Pair("p", [1, 2]);Plain;"#;
    const E2: &str =
        r#"Output(Out { name: "o", n: 1 });Assign("a");Output(Out { name: "o", n: 5 });Pair("p", [1, 2]);Plain;"#;
    const N: &str = r#"Assign("o");Pair("a", [7]);Assign("o");Pair("p", [1, 2]);Plain;"#;
    const O: &str = r#"Output(Out { name: "o", n: 1 });Pair("a", []);Assign("o");Pair("p", [1, 2]);Plain;"#;
    const P: &str = r#"Assign("o");Assign("a");Assign("o");Pair("p", [1, 2]);Plain;"#;
    const K: &str = r#"Plain;Pair("a", [1]);Plain;Plain;Plain;"#;
    const Q: &str =
        r#"Output(Out { name: "o", n: 1 });Pair("a", [4]);Assign("o");Pair("p", [1, 2]);Pair("Plain", []);"#;
    const R: &str = r#"Assign("o");Assign("a");Assign("o");Pair("p", [1, 2]);Plain;"#;
    const T: &str =
        r#"Output(Out { name: "o", n: 1 });Assign("a");Output(Out { name: "o", n: 5 });Pair("p", [1, 2]);Plain;"#;
    #[test]
    fn others() {
        let boxed = |n| Boxed::Output(Box::new(Out { name: "b".into(), n }));
        assert_eq!((boxed(1).output().map(|o| o.n), Boxed::Other.output()), (Some(1), None));
        assert_eq!((boxed(1).name(), Boxed::Other.name()), ("b", ""));
        assert_eq!((boxed(1).long(), boxed(4).long(), Boxed::Other.long()), (None, Some("b"), None));
        assert_eq!((s_turns(Command::Plain).0, s_turns(Command::Pair("x".into(), vec![2])).0), (4, 1));
        let pick = |i: usize| all().swap_remove(i);
        assert_eq!(f_chain_after(pick(1), true), ("a".to_string(), 1));
        assert_eq!(f_chain_after(pick(1), false), (String::new(), 0));
        let mut n = 0;
        assert_eq!((g_option(None, &mut n), g_option(Some("t".into()), &mut n)), (None, Some("t!".into())));
        assert_eq!(n, 1);
        assert_eq!((h_result(Err(vec![3])), h_result(Ok("t".into()))), (Err(vec![3]), Ok("t?".into())));
        assert_eq!((i_after(pick(4)), i_after(pick(3)), i_after(pick(1))), (0, 2, 1));
        assert_eq!(
            (j_part(pick(3)), j_part(pick(4)), j_part(pick(0))),
            ((vec![1, 2], true), (vec![], true), (vec![], false))
        );
        let held = |i| Holder { command: pick(i), spare: 8 };
        assert_eq!((l_field(held(0)), l_field(held(1))), ((Command::Assign("o".into()), 1), (pick(1), 8)));
        let pair = |i, n| m_nested((pick(i), n));
        assert_eq!((pair(1, 1), pair(1, 2)), ((Command::Pair("a".into(), vec![]), 2), (pick(1), 2)));
        assert_eq!((pick(0).output().map(|o| o.n), pick(1).output().is_none()), (Some(1), true));
        assert_eq!((pick(0).name(), pick(1).name()), ("o", ""));
        assert_eq!((pick(3).bytes(), pick(1).bytes()), (Some(&[1u8, 2][..]), None));
        assert_eq!((pick(2).small(), pick(1).small()), (Some(&5), None));
    }
}
