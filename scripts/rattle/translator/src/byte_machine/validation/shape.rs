//! Infer names from the loops and the struct fields. Keep both the
//! original ASCII skip (including its lookahead) and the slow recovery
//! path. The templates below are tests on tokens, never Rust output.
use super::{
    super::syntax::{init, name, parameter, same},
    Names,
};
use anyhow::Result;
use syn::{Expr, Item, ItemFn, Stmt, spanned::Spanned};

fn local(s: &Stmt) -> Option<String> {
    let Stmt::Local(l) = s else { return None };
    name(&l.pat)
}

fn invoke(e: &Expr) -> Option<&syn::Path> {
    let Expr::Call(c) = e else { return None };
    let Expr::Path(p) = &*c.func else { return None };
    Some(&p.path)
}

fn constrain(outer: &ItemFn, n: &Names) -> Option<Names> {
    let [
        Stmt::Item(Item::Fn(fast)),
        Stmt::Item(Item::Fn(recover)),
        Stmt::Item(Item::Fn(slow)),
        Stmt::Item(Item::Fn(step)),
        Stmt::Expr(_, None),
    ] = outer.block.stmts.as_slice()
    else {
        return None;
    };
    if fast.sig.ident != n["fast"] || slow.sig.ident != n["slow"] {
        return None;
    }
    let [_, _, Stmt::Expr(Expr::While(w), _), _] = fast.block.stmts.as_slice() else { return None };
    let [_, Stmt::Expr(Expr::If(branch), _), ..] = w.body.stmts.as_slice() else { return None };
    let Stmt::Expr(Expr::Binary(jump), _) = branch.then_branch.stmts.first()? else { return None };
    let scan = invoke(&jump.right)?;
    let [start, Stmt::Expr(Expr::While(w), _), Stmt::Local(limit), err, _, _] = recover.block.stmts.as_slice() else {
        return None;
    };
    let Expr::Binary(test) = &*w.cond else { return None };
    let Expr::Unary(leader) = &*test.right else { return None };
    let classifier = invoke(&leader.expr)?.get_ident()?;
    let minimum = invoke(init(limit)?)?;
    let [_, saved, Stmt::Expr(Expr::ForLoop(w), _), _] = slow.block.stmts.as_slice() else { return None };
    let [_, Stmt::Expr(Expr::If(test), _)] = w.body.stmts.as_slice() else { return None };
    let Expr::If(failed) = &*test.else_branch.as_ref()?.1 else { return None };
    let [length, _] = failed.then_branch.stmts.as_slice() else { return None };
    let syn::ReturnType::Type(_, ty) = &recover.sig.output else { return None };
    let syn::Type::Path(p) = &**ty else { return None };
    Some(Names::from([
        ("comparison", minimum.segments.first()?.ident.to_string()),
        ("scanner", scan.segments.first()?.ident.to_string()),
        ("skip", scan.segments.last()?.ident.to_string()),
        ("recover", recover.sig.ident.to_string()),
        ("boundary", classifier.to_string()),
        ("rejected", parameter(recover.sig.inputs.last()?)?),
        ("backup", local(start)?),
        ("upto", name(&limit.pat)?),
        ("err", local(err)?),
        ("error", p.path.get_ident()?.to_string()),
        ("valid", local(saved)?),
        ("invalid", local(length)?),
        ("lookup", step.sig.ident.to_string()),
    ]))
}

pub(super) fn recognize(text: &str, outer: &ItemFn, n: &Names) -> Result<Option<Names>> {
    let Some(m) = constrain(outer, n) else { return Ok(None) };
    let [Stmt::Item(Item::Fn(fast)), Stmt::Item(Item::Fn(recover)), Stmt::Item(Item::Fn(slow)), _, call] =
        outer.block.stmts.as_slice()
    else {
        return Ok(None);
    };
    let (view, state, byte, start, fail, i, j) =
        (&n["bytes"], &n["row"], &n["arg"], &n["lead"], &n["fail"], &n["fast_i"], &n["slow_i"]);
    let (validator, quick, careful) = (&n["validator"], &n["fast"], &n["slow"]);
    let (position, back, err, upto) = (&m["rejected"], &m["backup"], &m["err"], &m["upto"]);
    let (error, valid, invalid, step) = (&m["error"], &m["valid"], &m["invalid"], &m["lookup"]);
    let (ascii, skip, cmp, fix, boundary) =
        (&m["scanner"], &m["skip"], &m["comparison"], &m["recover"], &m["boundary"]);
    let header = outer.vis.span().byte_range().start..outer.block.brace_token.span.open().byte_range().start;
    if !outer.attrs.iter().all(|a| a.path().is_ident("doc"))
        || !same(&text[header], &format!("pub fn {validator}({view}: &[u8])->Result<(), {error}>"))?
        || !same(&text[call.span().byte_range()], &format!("{quick}({view})"))?
        || !same(
            &text[fast.span().byte_range()],
            &format!(
                "fn {quick}({view}: &[u8]) -> Result<(), {error}> {{
                let mut {state} = {start};
                let mut {i} = 0;
                while {i} < {view}.len() {{
                    let {byte} = {view}[{i}];
                    if {state} == {start} && {byte} <= 127
                        && {view}.get({i} + 1).map_or(false, |&{byte}| {byte} <= 127)
                    {{
                        {i} += {ascii}::{skip}(&{view}[{i}..]);
                        continue;
                    }}
                    {state} = {step}({state}, {byte});
                    if {state} == {fail} {{ return Err({fix}({view}, {i})); }}
                    {i} += 1;
                }}
                if {state} != {start} {{ Err({fix}({view}, {view}.len())) }} else {{ Ok(()) }}
            }}"
            ),
        )?
        || !same(
            &text[recover.span().byte_range()],
            &format!(
                "#[inline(never)]
            fn {fix}({view}: &[u8], {position}: usize) -> {error} {{
                let mut {back} = {position}.saturating_sub(1);
                while {back} > 0 && !{boundary}({view}[{back}]) {{ {back} -= 1; }}
                let {upto} = {cmp}::min({view}.len(), {position}.saturating_add(1));
                let mut {err} = {careful}(&{view}[{back}..{upto}]).unwrap_err();
                {err}.{valid} += {back};
                {err}
            }}"
            ),
        )?
        || !same(
            &text[slow.span().byte_range()],
            &format!(
                "fn {careful}({view}: &[u8]) -> Result<(), {error}> {{
                let mut {state} = {start};
                let mut {valid} = 0;
                for ({j}, &{byte}) in {view}.iter().enumerate() {{
                    {state} = {step}({state}, {byte});
                    if {state} == {start} {{ {valid} = {j} + 1; }}
                    else if {state} == {fail} {{
                        let {invalid} = Some({cmp}::max(1, {j} - {valid}));
                        return Err({error} {{ {valid}, {invalid} }});
                    }}
                }}
                if {state} != {start} {{ Err({error} {{ {valid}, {invalid}: None }}) }} else {{ Ok(()) }}
            }}"
            ),
        )?
    {
        return Ok(None);
    }
    Ok(Some(m))
}
