//! A derive's tokens carry their own edition. Rendering them in the
//! consumer's edition can change the panic machinery for a string literal.
//! Never modify the output to suppress an assertion. Both compiles must
//! evaluate it. Require the same guard, message, success path and every
//! other MIR body. Only the specific failing edge below may differ.
use super::{Edits, replace, tokens};
use anyhow::{Context, Result, ensure};
use syn::{Expr, ItemConst, Stmt, Type, spanned::Spanned, visit::Visit};

struct Constants<'a>(Vec<&'a ItemConst>);

impl<'a> Visit<'a> for Constants<'a> {
    fn visit_item_const(&mut self, item: &'a ItemConst) {
        self.0.push(item);
        syn::visit::visit_item_const(self, item);
    }
}

pub(super) fn compare_expansion(before: &str, after: &str) -> Result<Vec<String>> {
    if before == after {
        return Ok(Vec::new());
    }
    let file = syn::parse_file(before)?;
    let mut constants = Constants(Vec::new());
    constants.visit_file(&file);
    let mut edits = Edits::new();
    let mut messages = Vec::new();
    for item in constants.0 {
        if item.ident != "_" || !matches!(&*item.ty, Type::Tuple(t) if t.elems.is_empty()) {
            continue;
        }
        let Expr::Block(body) = &*item.expr else { continue };
        let [Stmt::Expr(Expr::If(check), Some(_))] = &body.block.stmts[..] else { continue };
        if check.else_branch.is_some() || !matches!(&*check.cond, Expr::Unary(e) if matches!(e.op, syn::UnOp::Not(_))) {
            continue;
        }
        let [Stmt::Expr(Expr::Block(failure), None)] = &check.then_branch.stmts[..] else { continue };
        let [Stmt::Expr(Expr::Call(call), Some(_))] = &failure.block.stmts[..] else { continue };
        let Some(Expr::Lit(expr)) = call.args.first() else { continue };
        let syn::Lit::Str(s) = &expr.lit else { continue };
        let text = s.value();
        if text.contains(['{', '}']) || !s.suffix().is_empty() {
            continue;
        }
        let range = check.then_branch.span().byte_range();
        let literal = &before[s.span().byte_range()];
        let old = "{{::std::rt::begin_panic(MSG);}}".replace("MSG", literal);
        if tokens(&before[range.clone()])? != tokens(&old)? {
            continue;
        }
        let new = "{{::core::panicking::panic_fmt(format_args!(MSG));}}".replace("MSG", literal);
        edits.push((range, new));
        messages.push(text);
    }
    ensure!(!messages.is_empty() && tokens(&replace(before, edits)?)? == after, "unmatched tokens");
    Ok(messages)
}

// This is a deliberately exact check of the pinned rustc printer. Any
// change to a local, operand, branch or constant outside this pattern
// must invalidate the evidence, including a change to another panic.
fn diagnostic(body: &str, message: &str) -> Option<String> {
    let (locals, blocks) = body.split_once("\n\n    bb0: {\n")?;
    let dest: u32 = locals.lines().last()?.strip_prefix("    let _")?.strip_suffix(": !;")?.parse().ok()?;
    let arg = dest.checked_add(1)?;
    let last: u32 = blocks.rsplit_once("\n    bb")?.1.split_once(": {\n")?.0.parse().ok()?;
    let next = last.checked_add(1)?;
    let prefix = blocks.strip_suffix(&format!(
        "        StorageLive(_{dest});\n        ConstEvalCounter;\n        _{dest} = std::rt::begin_panic::<&str>(const {message:?}) -> unwind continue;\n    }}"
    ))?;
    Some(format!(
        "{locals}
    let mut _{arg}: std::fmt::Arguments<'_>;

    bb0: {{
{prefix}        StorageLive(_{dest});
        StorageLive(_{arg});
        ConstEvalCounter;
        _{arg} = Arguments::<'_>::from_str(const {message:?}) -> [return: bb{next}, unwind continue];
    }}

    bb{next}: {{
        ConstEvalCounter;
        _{dest} = panic_fmt(move _{arg}) -> unwind continue;
    }}"
    ))
}

fn identical(expected: &str, actual: &str) -> Result<()> {
    if expected != actual {
        let n = expected.lines().zip(actual.lines()).take_while(|(a, b)| a == b).count();
        let show = |s: &str| s.lines().nth(n).unwrap_or("<end>").chars().take(120).collect::<String>();
        anyhow::bail!("MIR line {} expected {:?}, got {:?}", n + 1, show(expected), show(actual));
    }
    Ok(())
}

pub(super) fn compare_mir(before: &str, after: &str, messages: &[String]) -> Result<()> {
    if messages.is_empty() {
        return identical(before, after);
    }
    let mut expected = String::new();
    let mut rest = before;
    for message in messages {
        loop {
            let start = rest
                .match_indices("\nconst ")
                .find_map(|(pos, keyword)| {
                    let (line, _) = rest[pos + keyword.len()..].split_once('\n')?;
                    let path = line.strip_suffix("_: () = {")?;
                    if !path.is_empty() {
                        for segment in path.strip_suffix("::")?.split("::") {
                            syn::parse_str::<syn::Ident>(segment).ok()?;
                        }
                    }
                    Some(pos + keyword.len() + line.len() + 1)
                })
                .context("missing unit constant")?;
            let (head, body) = rest.split_at(start);
            let (body, tail) = body.split_once("\n}").context("unterminated unit constant")?;
            rest = tail;
            expected.push_str(head);
            if let Some(replacement) = diagnostic(body, message) {
                expected.push_str(&replacement);
                expected.push_str("\n}");
                break;
            }
            expected.push_str(body);
            expected.push_str("\n}");
        }
    }
    expected.push_str(rest);
    identical(&expected, after).context("MIR differs beyond constant failure diagnostics")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn accept_only_the_same_anonymous_const_diagnostic() -> Result<()> {
        let from = r#"const _: () = { if !GUARD {{::std::rt::begin_panic("layout");}}; };"#;
        let to = from
            .replace(r#"::std::rt::begin_panic("layout")"#, r#"::core::panicking::panic_fmt(format_args!("layout"))"#);
        assert_eq!(compare_expansion(&tokens(from)?, &tokens(&to)?)?, ["layout"]);
        for changed in [
            to.replace("GUARD", "true"),
            to.replace("layout", "other"),
            to.replace("if !", "if "),
            to.replace("format_args!", "other!"),
            format!("{to} fn injected() {{}}"),
        ] {
            assert!(compare_expansion(&tokens(from)?, &tokens(&changed)?).is_err(), "{changed}");
        }
        for (a, b) in [("const _: () =", "fn f()"), ("layout", "layout {}"), ("_: ()", "NAMED: ()")] {
            assert!(compare_expansion(&tokens(&from.replace(a, b))?, &tokens(&to.replace(a, b))?).is_err());
        }
        Ok(())
    }

    #[test]
    fn require_exact_mir_outside_the_failing_edge() -> Result<()> {
        let body = r#"    let _2: !;

    bb0: {
        switchInt(copy _1) -> [0: bb2, otherwise: bb1];
    }

    bb1: {
        return;
    }

    bb2: {
        StorageLive(_2);
        ConstEvalCounter;
        _2 = std::rt::begin_panic::<&str>(const "layout") -> unwind continue;
    }"#;
        let wrap = |s: &str| format!("// mir\nconst lib::inner::_: () = {{\n{s}\n}}\nfn f() {{}}\n");
        let from = wrap(body);
        let to = wrap(&diagnostic(body, "layout").unwrap());
        let messages = ["layout".into()];
        compare_mir(&from, &to, &messages)?;
        compare_mir(&from.repeat(2), &to.repeat(2), &["layout".into(), "layout".into()])?;
        assert!(compare_mir(&from, &to, &[]).is_err());
        for changed in [
            to.replace("bb2, otherwise: bb1", "bb1, otherwise: bb2"),
            to.replace("layout", "other"),
            to.replace("return;", "unreachable;"),
            to.replace("fn f()", "fn g()"),
            to.replace("from_str", "new"),
            to.replace("unwind continue", "unwind terminate(abi)"),
        ] {
            assert!(compare_mir(&from, &changed, &messages).is_err());
        }
        let rename = |s: &str| s.replace("lib::inner::_:", "lib::inner::CHECK:");
        assert!(compare_mir(&rename(&from), &rename(&to), &messages).is_err());
        Ok(())
    }
}
