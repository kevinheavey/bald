//! Reconstruct the complete expected MIR from the original. Track both
//! concrete payload types at every use, including tuple constructors used
//! as callbacks. The second Deref body must be the same specialization
//! as the first, modulo the leaf type and its new impl header.
use super::*;

fn function(s: &str, accept: impl Fn(&str) -> bool) -> Result<&str> {
    let mut found = s
        .match_indices("fn ")
        .filter(|(i, _)| *i == 0 || s.as_bytes()[i - 1] == b'\n')
        .filter(|(i, _)| accept(s[*i..].lines().next().unwrap()));
    let (start, _) = found.next().context("missing borrowed enum function")?;
    let end = s[start..].find("\n}\n").context("missing function end")? + start + 3;
    let body = &s[start..end];
    // A second identical constructor can appear in the CTFE inventory.
    ensure!(found.all(|(i, _)| s[i..].starts_with(body)), "ambiguous borrowed enum function");
    Ok(body)
}

fn lifted(s: &str, data: &str, old: &str, left: &str, right: &str) -> String {
    ["", "::"].into_iter().fold(s.to_owned(), |s, sep| {
        s.replace(&format!("{data}{sep}<'_, '_, {old}>"), &format!("{data}{sep}<{left}, {right}>"))
    })
}

fn substitute(s: &str, data: &str, t: &str, replacement: &str) -> Result<String> {
    let body = lifted(s, data, t, replacement, replacement);
    let operand = format!("&{t}");
    // Only a complete reference type can change here. In particular,
    // do not replace the prefix of a different type in this body.
    let mut out = String::new();
    let mut at = 0;
    for (i, _) in body.match_indices(&operand) {
        let end = i + operand.len();
        if body[end..].starts_with([',', ';', ')', '>', ' ']) {
            ensure!(!body[..i].rsplit('\n').next().unwrap().contains('"'), "borrow substitution in a literal");
            out.push_str(&body[at..i]);
            out.push_str(replacement);
            at = end;
        }
    }
    out.push_str(&body[at..]);
    Ok(out)
}

pub(super) fn verify(old: &str, new: &str, p: &Plan, names: &Names) -> Result<usize> {
    let data = &p.data;
    let module = data.strip_suffix(leaf(data)).unwrap();
    let method = leaf(&p.method);
    let payload = &names.payload;
    let parameter = &names.parameter;
    // With a private producer a change of nominal type arguments still
    // matters if this crate explicitly asks for the name or TypeId.
    ensure!(
        !["core::any::type_name", "core::any::TypeId", "core::intrinsics::type_id", "core::intrinsics::type_name"]
            .iter()
            .any(|pattern| old.contains(pattern)),
        "observed type identity in the borrowed enum crate"
    );
    let pointee = &names.deref;
    let deref = function(old, |s| s.ends_with(&format!(">::deref(_1: &{data}<'_, '_, {pointee}>) -> &{pointee} {{")))?;
    let expected = substitute(deref, data, pointee, "&str")?;
    let mut before = old.replace(deref, &expected);
    let second = substitute(deref, data, pointee, "&[u8]")?;
    let (head, tail) = second.split_once(">::deref(").context("missing Deref identity")?;
    let header = tail.lines().next().unwrap();
    let extra = function(new, |s| {
        s.starts_with(&format!("fn {module}<impl at ")) && s.ends_with(&format!(">::deref({header}"))
    })?;
    let (added, body) = extra.split_once(">::deref(").context("missing byte slice Deref")?;
    ensure!(head != added && tail == body && new.matches(extra).count() == 1, "wrong specialized Deref");
    let after = new.replacen(&format!("{extra}\n"), "", 1);
    let producer = function(&before, |s| {
        s.contains(&format!(">::{method}(")) && s.contains(&format!("{data}<'_, '_, {parameter}>"))
    })?;
    let projection = format!("<{parameter} as {module}{TRAIT}>::Borrow<'_>");
    let generic = substitute(producer, data, parameter, &projection)?;
    before = before.replace(producer, &generic);
    for (i, v) in names.variants.iter().enumerate() {
        let ctor = function(&before, |s| s.starts_with(&format!("fn {data}::{v}(_1: &{payload}) -> ")))?;
        let mapped = lifted(ctor, data, payload, PARAMS[0], PARAMS[1]).replace(&format!("&{payload}"), PARAMS[i]);
        before = before.replace(ctor, &mapped);
    }
    for kind in TYPES {
        let referent = format!("&{kind}");
        let prefix = format!("{}::<'_>::{method}::<'_, ", p.receiver);
        let call = format!("{prefix}{kind}, ");
        let count = p.calls.values().filter(|c| c.kind == kind).count();
        ensure!(before.matches(&call).count() == count, "unaccounted producer calls on {kind}");
        before = lifted(&before, data, kind, &referent, &referent).replace(&call, &format!("{prefix}{referent}, "));
    }
    crate::mir_labels::compare(&before, &after).context("changed operations in borrowed enum translation")
}
