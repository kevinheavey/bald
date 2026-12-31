//! Collect possible inactive entries inside item macro arguments. Rattle
//! parses these before it has filtered out nested target-specific syntax.
//! The Rust compiler evaluates the predicates. An unchanged full expansion
//! and MIR still have to justify the edits, since these are opaque tokens.
use super::{
    attributes::{Plan, Site},
    *,
};
use proc_macro2::{Delimiter as D, TokenStream, TokenTree as T};
use std::collections::BTreeSet;
use syn::{Meta, visit::Visit};

#[derive(Default)]
struct Scan {
    sites: Vec<Site>,
}

fn punct(t: &T, c: char) -> bool {
    matches!(t,T::Punct(p) if p.as_char()==c)
}

fn entry(tokens: &[T]) -> Option<(Site, usize)> {
    let start = tokens.first()?.span().byte_range().start;
    let mut conditions = Vec::new();
    let mut i = 0;
    while let [mark, T::Group(g), ..] = &tokens[i..] {
        if !punct(mark, '#') || g.delimiter() != D::Bracket {
            break;
        }
        match syn::parse2::<Meta>(g.stream()).ok()? {
            Meta::List(m) if m.path.is_ident("cfg") => {
                // Reject fragments which could splice several predicates
                // into the temporary cfg! witness.
                let mut args = m.tokens.into_iter().collect::<Vec<_>>();
                if args.last().is_some_and(|t| punct(t, ',')) {
                    args.pop();
                }
                let arg = args.into_iter().collect::<TokenStream>();
                syn::parse2::<Meta>(arg.clone()).ok()?;
                conditions.push(arg.to_string());
            }
            Meta::NameValue(m) if m.path.is_ident("doc") => {}
            _ => return None,
        }
        i += 2;
    }
    if conditions.is_empty() {
        return None;
    }
    let (kind, n) = match &tokens[i..] {
        [T::Ident(_), semi, ..] if punct(semi, ';') => ("inactive macro entry", 2),
        [T::Ident(m), T::Ident(_), T::Group(g), ..]
            if m == "mod"
                && g.delimiter() == D::Brace
                && g.stream().into_iter().any(|t| matches!(t,T::Ident(w) if w=="union")) =>
        {
            ("inactive macro module", 3)
        }
        _ => return None,
    };
    let end = tokens[i + n - 1].span().byte_range().end;
    Some((Site { range: start..end, kind, selection: Some(format!("all({})", conditions.join(","))) }, i + n))
}

impl Scan {
    fn group(&mut self, stream: TokenStream) {
        let tokens = stream.into_iter().collect::<Vec<_>>();
        let mut index = 0;
        while let Some(t) = tokens.get(index) {
            if punct(t, '#')
                && let Some((site, n)) = entry(&tokens[index..])
            {
                self.sites.push(site);
                index += n;
                continue;
            }
            if let T::Group(inner) = t
                && inner.delimiter() == D::Brace
            {
                self.group(inner.stream());
            }
            index += 1;
        }
    }
}

impl Visit<'_> for Scan {
    fn visit_item_macro(&mut self, i: &syn::ItemMacro) {
        if i.ident.is_none() {
            self.group(i.mac.tokens.clone());
        }
    }
}

fn disabled(id: &str, p: &Package, r: &Resolver<'_>, keys: BTreeSet<String>) -> Result<BTreeSet<String>> {
    use std::fmt::Write;
    let temp = tempfile::tempdir()?;
    let mut rules = String::from("#![no_std]\n");
    for (i, key) in keys.iter().enumerate() {
        writeln!(rules, "pub const ACTIVE_{i}:bool=::core::cfg!({key});")?;
    }
    fs::write(temp.path().join("lib.rs"), rules)?;
    let mut result = keys.clone();
    for test in [false, true] {
        let code = r.expansion(id, p, temp.path(), test, false)?;
        let lines = code.lines().collect::<BTreeSet<_>>();
        for (i, key) in keys.iter().enumerate() {
            let yes = lines.contains(format!("pub const ACTIVE_{i}: bool = true;").as_str());
            let no = lines.contains(format!("pub const ACTIVE_{i}: bool = false;").as_str());
            ensure!(yes ^ no, "ambiguous cfg observation for {key}");
            if yes {
                result.remove(key);
            }
        }
    }
    Ok(result)
}

pub(super) fn plan(src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<Plan> {
    let mut files = vec![];
    crate::specialize::files(src, &mut files)?;
    let mut possible = Plan::new();
    for path in files {
        let text = fs::read_to_string(&path)?;
        if !text.contains("cfg") || !text.contains('!') || !text.contains(';') {
            continue;
        }
        let Ok(unit) = syn::parse_file(&text) else {
            continue;
        };
        let mut scan = Scan::default();
        scan.visit_file(&unit);
        if !scan.sites.is_empty() {
            let offset = if text.starts_with('\u{feff}') { 3 } else { 0 };
            for site in &mut scan.sites {
                site.range.start += offset;
                site.range.end += offset;
                let raw = text.get(site.range.clone()).context("invalid macro argument span")?;
                ensure!(raw.starts_with(['#', '/']) && raw.ends_with([';', '}']), "misplaced cfg argument");
            }
            possible.insert(path, scan.sites);
        }
    }
    if possible.is_empty() {
        return Ok(possible);
    }
    let mut inputs = r.inputs(id, p, src, false)?;
    inputs.extend(r.inputs(id, p, src, true)?);
    let mut plan = Plan::new();
    for (path, sites) in possible {
        if inputs.contains(&format!("{:?}", path.canonicalize()?)) {
            plan.insert(path, sites);
        }
    }
    if plan.is_empty() {
        return Ok(plan);
    }
    let keys = plan.values().flatten().filter_map(|s| s.selection.clone()).collect();
    let off = disabled(id, p, r, keys)?;
    plan.retain(|_, sites| {
        sites.retain(|site| site.selection.as_ref().is_some_and(|s| off.contains(s)));
        !sites.is_empty()
    });
    Ok(plan)
}
