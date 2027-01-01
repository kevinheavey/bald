//! The rustc side supplies identities. Check the straight-line arithmetic
//! and table representation independently. Only the matched function is
//! moved. All of its executable source, including inline attributes, comes
//! from the selected package.
use super::{Plan, Sites, automaton::Tables};
use crate::expansion::tokens;
use anyhow::{Context, Result, ensure};
use std::{collections::BTreeMap, ops::Range};
use syn::{Expr, FnArg, Item, ItemConst, ItemFn, Lit, Local, Pat, Stmt, spanned::Spanned};

fn number(expr: &Expr) -> Option<u8> {
    let Expr::Lit(e) = expr else { return None };
    let Lit::Int(k) = &e.lit else { return None };
    k.base10_parse().ok()
}

pub(super) fn array(expr: &Expr) -> Option<Vec<u8>> {
    let Expr::Array(a) = expr else { return None };
    a.elems.iter().map(number).collect()
}

pub(super) fn name(p: &Pat) -> Option<String> {
    let Pat::Ident(i) = p else { return None };
    Some(i.ident.to_string())
}

pub(super) fn parameter(arg: &FnArg) -> Option<String> {
    let FnArg::Typed(arg) = arg else { return None };
    name(&arg.pat)
}

pub(super) fn init(l: &Local) -> Option<&Expr> {
    Some(l.init.as_ref()?.expr.as_ref())
}

pub(super) fn same(actual: &str, expected: &str) -> Result<bool> {
    // Compare integer values across radices and underscores, keeping
    // suffixes and the rest of the tokens (including punctuation) exact.
    fn normalized(input: &str) -> Result<Vec<String>> {
        let mut result = tokens(input)?;
        // A colon or assignment before a reference can be marked joint.
        // Neither :& nor =& is a Rust operator.
        for i in 0..result.len().saturating_sub(1) {
            if matches!(result[i].as_str(), "joint::" | "joint:=") && result[i + 1] == "&" {
                result[i] = result[i][6..].to_owned();
            }
        }
        for t in &mut result {
            if matches!(t.as_str(), "joint:," | "joint:;") {
                *t = t[6..].into();
            }
            if t.starts_with(|c: char| c.is_ascii_digit())
                && let Ok(v) = syn::parse_str::<syn::LitInt>(t)
            {
                *t = format!("{}{}", v.base10_digits(), v.suffix());
            }
        }
        Ok(result)
    }
    Ok(normalized(actual)? == normalized(expected)?)
}

pub(super) fn function(file: &syn::File, pos: usize) -> Option<&ItemFn> {
    file.items.iter().find_map(|item| match item {
        Item::Fn(f) if f.sig.ident.span().byte_range().start == pos => Some(f),
        _ => None,
    })
}

fn constants<'a>(file: &'a syn::File, s: &Sites, range: Range<usize>) -> Option<Vec<&'a ItemConst>> {
    s.constants
        .range(range)
        .map(|(_, &pos)| {
            file.items.iter().find_map(|item| match item {
                Item::Const(c) if c.ident.span().byte_range().start == pos => Some(c),
                _ => None,
            })
        })
        .collect()
}

struct Bindings {
    state: String,
    point: String,
    byte: String,
    class: String,
    s: String,
    c: String,
    index: String,
    ch: String,
    buffer: String,
    init: Range<usize>,
    header: Range<usize>,
    invoke: Range<usize>,
    check: Range<usize>,
    reject: Range<usize>,
    scalar: Range<usize>,
}

fn bindings(f: &ItemFn, step: &ItemFn, sites: &Sites) -> Option<Bindings> {
    let args = step.sig.inputs.iter().map(parameter).collect::<Option<Vec<_>>>()?;
    let [state, point, byte]: [String; 3] = args.try_into().ok()?;
    let [Stmt::Local(class), Stmt::Local(widen), _, _] = step.block.stmts.as_slice() else { return None };
    let class = name(&class.pat)?;
    let Expr::Call(convert) = init(widen)? else { return None };
    if convert.func.span().byte_range().start != sites.widen {
        return None;
    }
    let [.., Stmt::Local(seed), Stmt::Expr(Expr::While(w), _), _] = f.block.stmts.as_slice() else {
        return None;
    };
    let Pat::Tuple(seed_pat) = &seed.pat else { return None };
    let [s, c, index]: [String; 3] = seed_pat.elems.iter().map(name).collect::<Option<Vec<_>>>()?.try_into().ok()?;
    let [Stmt::Expr(Expr::Call(call), _), _, Stmt::Expr(Expr::If(branch), _)] = w.body.stmts.as_slice() else {
        return None;
    };
    if call.func.span().byte_range().start != sites.call {
        return None;
    }
    let Expr::Index(b) = call.args.last()? else { return None };
    let Expr::Path(path) = &*b.expr else { return None };
    let buffer = path.path.get_ident()?.to_string();
    let [Stmt::Local(value), Stmt::Expr(Expr::Return(_), _)] = branch.then_branch.stmts.as_slice() else { return None };
    let ch = name(&value.pat)?;
    let Expr::Unsafe(u) = init(value)? else { return None };
    let [Stmt::Expr(Expr::Call(new), None)] = u.block.stmts.as_slice() else { return None };
    if new.func.span().byte_range().start != sites.scalar {
        return None;
    }
    let Expr::If(reject) = &*branch.else_branch.as_ref()?.1 else { return None };
    if !matches!(reject.then_branch.stmts.as_slice(), [Stmt::Expr(Expr::Return(_), _)]) || reject.else_branch.is_some()
    {
        return None;
    }
    Some(Bindings {
        state,
        point,
        byte,
        class,
        s,
        c,
        index,
        ch,
        buffer,
        init: seed.span().byte_range(),
        header: w.cond.span().byte_range(),
        invoke: w.body.stmts[0].span().byte_range().start..branch.if_token.span.byte_range().start,
        check: branch.cond.span().byte_range(),
        reject: reject.cond.span().byte_range(),
        scalar: value.span().byte_range(),
    })
}

fn typed_tables(
    text: &str,
    classes: &ItemConst,
    table: &ItemConst,
    accept: &ItemConst,
    reject: &ItemConst,
) -> Result<Option<Tables>> {
    if [classes, table, accept, reject].iter().any(|c| {
        c.attrs.iter().any(|a| !a.path().is_ident("doc") && &text[a.span().byte_range()] != "#[rustfmt::skip]")
    }) {
        return Ok(None);
    }
    for (c, ty) in [(classes, "[u8;256]"), (table, "&[u8]"), (accept, "usize"), (reject, "usize")] {
        if !same(&text[c.ty.span().byte_range()], ty)? {
            return Ok(None);
        }
    }
    let Expr::Reference(borrow) = &*table.expr else { return Ok(None) };
    let (Some(accept), Some(reject), Some(classes), Some(transitions)) =
        (number(&accept.expr), number(&reject.expr), array(&classes.expr), array(&borrow.expr))
    else {
        return Ok(None);
    };
    let Ok(classes) = classes.try_into() else { return Ok(None) };
    Ok(Some(Tables { accept, reject, classes, transitions }))
}

// Match the arithmetic before attaching a proof to it. This pattern is
// never emitted. The generated module contains the original text.
pub(super) fn recognize(text: &str, sites: &Sites, rows: &str) -> Result<Option<Plan>> {
    let file = syn::parse_file(text)?;
    let (Some(f), Some(step)) = (function(&file, sites.caller), function(&file, sites.step)) else { return Ok(None) };
    let Some(Bindings {
        state,
        point,
        byte,
        class,
        s,
        c,
        index,
        ch,
        buffer,
        init,
        header,
        invoke,
        check,
        reject,
        scalar,
    }) = bindings(f, step, sites)
    else {
        return Ok(None);
    };
    let (Some(run), Some(body)) =
        (constants(&file, sites, f.span().byte_range()), constants(&file, sites, step.span().byte_range()))
    else {
        return Ok(None);
    };
    let ([start, done, fail], [classes, lead, table]) = (run.as_slice(), body.as_slice()) else { return Ok(None) };
    if !std::ptr::eq(*start, *done) || !std::ptr::eq(*lead, *done) {
        return Ok(None);
    }
    let Some(tables) = typed_tables(text, classes, table, done, fail)? else { return Ok(None) };
    let end = &done.ident;
    let bad = &fail.ident;
    let name = &step.sig.ident;
    if !same(&text[init], &format!("let (mut {s}, mut {c}, mut {index}) = ({end},0,0);"))?
        || !same(&text[header], &format!("{index} < {buffer}.len()"))?
        || !same(&text[invoke], &format!("{name}(&mut {s}, &mut {c}, {buffer}[{index}]); {index} += 1;"))?
        || !same(&text[check], &format!("{s} == {end}"))?
        || !same(&text[reject], &format!("{s} == {bad}"))?
        || !same(&text[scalar], &format!("let {ch} = unsafe {{ char::from_u32_unchecked({c}) }};"))?
    {
        return Ok(None);
    }
    let mut attrs = step.attrs.iter().skip_while(|a| a.path().is_ident("doc"));
    let begin = if let Some(attr) = attrs.next() {
        if attrs.next().is_some() || !same(&text[attr.span().byte_range()], "#[inline]")? {
            return Ok(None);
        }
        attr.span().byte_range().start
    } else {
        step.vis.span().byte_range().start
    };
    let range = step.vis.span().byte_range().start..step.span().byte_range().end;
    if !same(
        &text[range.clone()],
        &format!(
            "pub fn {name}({state}: &mut usize, {point}: &mut u32, {byte}: u8) {{
            let {class} = {}[{byte} as usize];
            let {byte} = u32::from({byte});
            if *{state} == {end} {{
                *{point} = (255 >> {class}) & {byte};
            }} else {{
                *{point} = ({byte} & 63) | (*{point} << 6);
            }}
            *{state} = {}[*{state} + {class} as usize] as usize;
        }}",
            classes.ident, table.ident
        ),
    )? {
        return Ok(None);
    }
    let mut names = BTreeMap::from([
        ("caller", f.sig.ident.to_string()),
        ("step", name.to_string()),
        ("s", s),
        ("c", c),
        ("index", index),
        ("ch", ch),
        ("state", state),
        ("point", point),
        ("byte", byte),
        ("table", table.ident.to_string()),
        ("classes", classes.ident.to_string()),
        ("lead", end.to_string()),
        ("fail", bad.to_string()),
        ("buffer", buffer),
        ("accept", tables.accept.to_string()),
        ("reject", tables.reject.to_string()),
    ]);
    let ids = [classes.ident.span().byte_range().start, table.ident.span().byte_range().start];
    let validator = super::lookup::recognize(text, &file, &sites.file, rows, ids, &tables, &mut names)?;
    let reader = super::reader::recognize(text, &file, f, sites, rows, &mut names)?;
    let spelling = if let Some(roles) = tables.alphabet().filter(|_| reader.is_some()) {
        names.extend(roles);
        true
    } else {
        false
    };
    let language = if let Some(closed) = validator.as_ref().filter(|_| spelling) {
        super::validation::recognize(text, &file, sites, rows, closed, &mut names)?
    } else {
        None
    };
    ensure!(
        names
            .values()
            .map(String::as_str)
            .chain(sites.module.split("::"))
            .all(|v| v.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')),
        "unsupported decoder identifier"
    );
    let original =
        [*done, *fail, *classes, *table].iter().map(|item| text[item.span().byte_range()].to_owned()).collect();
    let windows = tables.windows().context("generating scalar certificate")?;
    Ok(Some(Plan {
        file: sites.file.clone(),
        module: sites.module.clone(),
        names,
        original,
        windows,
        spelling,
        validator,
        language,
        prefix: None,
        casts: None,
        valid_text: None,
        reader,
        generic: !f.sig.generics.params.is_empty(),
        functions: [text[f.span().byte_range()].to_owned(), text[step.span().byte_range()].to_owned()],
        transition: text[begin..range.end].to_owned(),
        body: step.block.brace_token.span.open().byte_range().start - begin,
    }))
}
