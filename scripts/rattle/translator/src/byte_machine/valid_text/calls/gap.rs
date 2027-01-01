//! Inserting a borrowed byte range into an owned vector. Keep the borrow,
//! assertion and reserve in place. Only the two-copy region transfers the
//! allocation. Set the new length when returning ownership, since the
//! stock public set_len contract permits only a shorter initialized prefix.
mod render;
#[cfg(test)]
mod tests;

use super::{Input, Route, id, method, name, only, pos};
use crate::byte_machine::{
    same,
    syntax::{name as local_name, parameter},
};
use anyhow::{Context, Result};
use syn::{Expr, ExprCall, Item, Stmt, TraitItemFn, punctuated::Punctuated, spanned::Spanned};

const CHILD: &str = "rattle_byte_gap";
const PRIVATE: &str = "__bald_gap_";

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::byte_machine) struct Gap {
    pub method: String,
    index: String,
    old: String,
    call: String,
    rust: String,
    verified: String,
}

struct Calls<'a> {
    first: &'a ExprCall,
    second: &'a ExprCall,
    resize: &'a syn::ExprMethodCall,
}

struct Names {
    index: String,
    src: String,
    length: String,
    ptr: String,
}

fn copies(block: &syn::ExprUnsafe) -> Option<Calls<'_>> {
    let [
        Stmt::Expr(Expr::Call(first), Some(_)),
        Stmt::Expr(Expr::Call(second), Some(_)),
        Stmt::Expr(Expr::MethodCall(resize), Some(_)),
    ] = block.block.stmts.as_slice()
    else {
        return None;
    };
    (first.args.len() == 3 && second.args.len() == 3 && resize.args.len() == 1).then_some(Calls {
        first,
        second,
        resize,
    })
}

fn find<'a>(input: &Input<'a>, route: &Route, rows: &str) -> Option<&'a TraitItemFn> {
    let tr = only(input.ast.items.iter().filter_map(|item| match item {
        Item::Trait(t) if t.ident == route.vec_trait => Some(t),
        _ => None,
    }))?;
    let get = |s| pos(input.file, s);
    let row = only(rows.lines().filter_map(|line| {
        let row = line.strip_prefix("byte_gap\t")?.split('\t').collect::<Vec<_>>();
        (get(row.first()?)? == id(&tr.ident)).then_some(row)
    }))?;
    let [_, member, shared, unique, guard, shift, fill] = row.as_slice() else { return None };
    let f = method(tr, get(member)?)?;
    let [_, _, check, _, Stmt::Expr(Expr::Unsafe(operations), None)] = f.default.as_ref()?.stmts.as_slice() else {
        return None;
    };
    let calls = copies(operations)?;
    (method(tr, get(shared)?)?.sig.ident == route.borrow
        && method(tr, get(unique)?)?.sig.ident == route.edits.as_ref()?.vector
        && get(guard)? == check.span().byte_range().start
        && get(shift)? == calls.first.func.span().byte_range().start
        && get(fill)? == calls.second.func.span().byte_range().start)
        .then_some(f)
}

fn names(f: &TraitItemFn) -> Option<Names> {
    let index = parameter(f.sig.inputs.iter().nth(1)?)?;
    let [Stmt::Local(input), Stmt::Local(len), _, _, Stmt::Expr(Expr::Unsafe(block), None)] =
        f.default.as_ref()?.stmts.as_slice()
    else {
        return None;
    };
    let src = local_name(&input.pat)?;
    let length = local_name(&len.pat)?;
    let Expr::Path(path) = copies(block)?.first.func.as_ref() else { return None };
    let ptr = path.path.segments.first()?.ident.to_string();
    let all = [&index, &src, &length, &ptr];
    if !all.iter().all(|s| name(s)) || index == length || index == src || length == src {
        return None;
    }
    Some(Names { index, src, length, ptr })
}

// The formatted message and its arguments are not consumed or rebuilt.
// They still execute on the same failing path, before any reservation.
fn guard(stmt: &Stmt, index: &str, length: &str, code: &str) -> Result<bool> {
    let Stmt::Macro(m) = stmt else { return Ok(false) };
    if !m.attrs.is_empty() || !m.mac.path.is_ident("assert") || m.semi_token.is_none() {
        return Ok(false);
    }
    let Some(first) = m
        .mac
        .parse_body_with(Punctuated::<Expr, syn::Token![,]>::parse_terminated)
        .ok()
        .and_then(|a| a.into_iter().next())
    else {
        return Ok(false);
    };
    same(&code[first.span().byte_range()], &format!("{index} <= {length}"))
}

fn arguments(code: &str, call: &ExprCall, path: &str, expected: [&str; 3]) -> Result<bool> {
    if !call.attrs.is_empty() || !same(&code[call.func.span().byte_range()], path)? {
        return Ok(false);
    }
    for (arg, want) in call.args.iter().zip(expected) {
        if !same(&code[arg.span().byte_range()], want)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn checked(f: &TraitItemFn, read: &str, write: &str, code: &str) -> Result<Option<Gap>> {
    let Some(n) = names(f) else { return Ok(None) };
    let Names { index, src, length, ptr } = &n;
    let key = f.sig.ident.to_string();
    let [syn::GenericParam::Type(param)] = f.sig.generics.params.iter().collect::<Vec<_>>().as_slice() else {
        return Ok(None);
    };
    let ty = &param.ident;
    let Some(arg) = f.sig.inputs.iter().nth(2).and_then(parameter) else { return Ok(None) };
    if code.contains(PRIVATE) || code.contains(CHILD) || !name(&key) || !name(&arg) || !name(&ty.to_string()) {
        return Ok(None);
    }
    let [view, measure, check, reserve, Stmt::Expr(Expr::Unsafe(block), None)] =
        f.default.as_ref().context("missing insert body")?.stmts.as_slice()
    else {
        return Ok(None);
    };
    let Some(calls) = copies(block) else { return Ok(None) };
    let count = format!("{src}.len()");
    let to = format!("self.{write}().as_mut_ptr()");
    let signature = format!("fn {key}<{ty}: AsRef<[u8]>>(&mut self, {index}:usize, {arg}: {ty})");
    let code_at = |s: proc_macro2::Span| &code[s.byte_range()];
    if !same(code_at(f.sig.span()), &signature)?
        || !same(code_at(view.span()), &format!("let {src} = {arg}.as_ref();"))?
        || !same(code_at(measure.span()), &format!("let {length} = self.{read}().len();"))?
        || !guard(check, index, length, code)?
        || !same(code_at(reserve.span()), &format!("self.{write}().reserve({count});"))?
        || !block.attrs.is_empty()
        || !arguments(
            code,
            calls.first,
            &format!("{ptr}::copy"),
            [
                &format!("self.{read}().as_ptr().add({index})"),
                &format!("{to}.add({index} + {count})"),
                &format!("{length} - {index}"),
            ],
        )?
        || !arguments(
            code,
            calls.second,
            &format!("{ptr}::copy_nonoverlapping"),
            [&format!("{src}.as_ptr()"), &format!("{to}.add({index})"), &count],
        )?
        || !same(code_at(calls.resize.span()), &format!("self.{write}().set_len({length} + {count})"))?
    {
        return Ok(None);
    }
    let call = format!(
        "let {PRIVATE}vec = self.{write}();\n        \
         let {PRIVATE}owned = ::core::mem::take({PRIVATE}vec);\n        \
         *{PRIVATE}vec = unsafe {{ {CHILD}::grow({PRIVATE}owned, {index}, {src}, {count}) }};"
    );
    let rust = calls.kernel(code, &n, false)?;
    syn::parse_file(&rust)?;
    Ok(Some(Gap {
        method: key,
        index: index.clone(),
        old: code_at(block.span()).into(),
        call,
        rust,
        verified: calls.kernel(code, &n, true)?,
    }))
}

pub(super) fn select(input: &Input<'_>, route: &Route, rows: &str) -> Result<Option<Gap>> {
    let Some(f) = find(input, route, rows) else { return Ok(None) };
    checked(f, &route.borrow, &route.edits.as_ref().context("missing vector projection")?.vector, input.code)
}
