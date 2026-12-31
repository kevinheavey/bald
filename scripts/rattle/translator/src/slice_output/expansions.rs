//! A bracket in a macro body may be used at different types by different
//! invocations. Materialize an entire local, single-impl invocation before
//! resolving any bracket. Never edit the macro definition or its operands.
use super::*;
use syn::{spanned::Spanned, visit::Visit};

#[derive(Debug, PartialEq, Eq)]
struct Expansion {
    name: String,
    body: String,
    old_header: String,
    new_header: String,
    methods: usize,
}

type Selected = BTreeMap<Site, Expansion>;

fn split(raw: &str) -> Result<(&str, &str)> {
    raw.split_once("slice-output-complete\n").context("missing slice output inventory")
}

fn capture(src: &Path, incoming: &Owners, raw: &str) -> Result<Selected> {
    let mut owners = incoming.clone();
    let mut items = BTreeMap::<_, Vec<_>>::new();
    let mut headers = BTreeMap::<_, Vec<_>>::new();
    let mut brackets = Vec::new();
    for row in split(raw)?.0.lines() {
        match row.split('\t').collect::<Vec<_>>().as_slice() {
            ["impl" | "element", k, "index", ..] => {
                owners.insert((*k).to_string());
            }
            ["expanded-bracket", k, a, b, m] => brackets.push((*k, *a, *b, *m)),
            ["expanded-item", a, b, body] => items.entry((*a, *b)).or_default().push(*body),
            ["expanded-impl", a, b, m, _, old, new] => headers.entry((*a, *b, *m)).or_default().push((*old, *new)),
            _ => (),
        }
    }
    let mut out = Selected::new();
    for (k, a, b, m) in brackets {
        if !owners.contains(k) {
            continue;
        }
        let spot = site(src, a, b)?;
        if let Some(prior) = out.get(&spot) {
            ensure!(prior.name == m, "ambiguous slice macro invocation");
            continue;
        }
        let Some(&[body]) = items.get(&(a, b)).map(Vec::as_slice) else { bail!("slice macro must generate one item") };
        let Some(&[(old, new)]) = headers.get(&(a, b, m)).map(Vec::as_slice) else {
            bail!("slice macro must generate one trait impl")
        };
        let source = syn::parse_str::<syn::LitStr>(body)?.value();
        let tokens = source
            .parse::<proc_macro2::TokenStream>()
            .map_err(|_| anyhow::anyhow!("invalid slice expansion"))?
            .to_string();
        let item = syn::parse_str::<syn::ItemImpl>(&tokens)?;
        ensure!(
            item.attrs.is_empty()
                && item.trait_.is_some()
                && item.unsafety.is_none()
                && item.defaultness.is_none()
                && !item.items.is_empty()
                && !tokens.contains('\n')
                && item
                    .items
                    .iter()
                    .all(|x| matches!(x,syn::ImplItem::Fn(f) if f.attrs.iter().all(|a|a.path().is_ident("inline")))),
            "slice macro must contain only trait methods"
        );
        out.insert(
            spot,
            Expansion {
                name: m.into(),
                body: tokens,
                old_header: old.into(),
                new_header: new.into(),
                methods: item.items.len(),
            },
        );
    }
    Ok(out)
}

#[derive(Default)]
struct Calls(BTreeSet<(usize, usize, String)>);
impl<'a> Visit<'a> for Calls {
    fn visit_item_macro(&mut self, item: &'a syn::ItemMacro) {
        let mac = &item.mac;
        if let Some(name) = mac.path.get_ident()
            && item.ident.is_none()
            && item.semi_token.is_none()
            && matches!(mac.delimiter, syn::MacroDelimiter::Brace(_))
            && item.attrs.iter().all(|a| a.path().is_ident("cfg"))
        {
            let r = mac.span().byte_range();
            self.0.insert((r.start, r.end, name.to_string()));
        }
    }
}

fn replace(src: &Path, selected: &Selected) -> Result<Vec<Value>> {
    let mut changes = BTreeMap::<_, Vec<_>>::new();
    let mut invocations = BTreeMap::new();
    for ((file, a, b), expansion) in selected {
        if !invocations.contains_key(file) {
            let mut calls = Calls::default();
            let text = fs::read_to_string(file)?;
            calls.visit_file(&syn::parse_file(&text)?);
            invocations.insert(file, (text, calls.0));
        }
        let (text, calls) = &invocations[file];
        ensure!(calls.contains(&(*a, *b, expansion.name.clone())), "expected direct braced slice macro invocation");
        let source = text.get(*a..*b).context("slice macro coordinates")?;
        let replacement = format!("{}{}", expansion.body, "\n".repeat(source.matches('\n').count()));
        changes.entry(file.clone()).or_default().push((*a..*b, replacement));
    }
    edit::replace(src, changes)
}

// Names in rustc's MIR include the definition site of a macro impl.
// After expansion only its own header may name the invocation site.
// Require rustc's stable impl identity, bounds, trait and method list
// throughout. Do not rewrite paths in instructions or string literals.
fn compare(selected: &Selected, before: &str, after: &str) -> Result<()> {
    let (first, a) = split(before)?;
    let (second, b) = split(after)?;
    let signatures = |text: &str| {
        let mut rows = text.lines().filter(|s| s.starts_with("impl-identity\t")).map(str::to_owned).collect::<Vec<_>>();
        rows.sort();
        rows
    };
    let declarations = signatures(first);
    ensure!(
        declarations.len() >= selected.len() && declarations == signatures(second),
        "slice expansion changed trait signatures"
    );
    let mut missing = selected.values().map(|e| (e.new_header.as_str(), e.methods)).collect::<BTreeMap<_, _>>();
    ensure!(missing.len() == selected.len(), "duplicate slice impl headers");
    ensure!(a.lines().count() == b.lines().count(), "slice expansion changed Rust MIR length");
    for (i, (old, new)) in a.lines().zip(b.lines()).enumerate() {
        if old == new {
            continue;
        }
        let acceptable = selected.values().any(|e| {
            let Some((prefix, tail)) = old.split_once(&e.old_header) else { return false };
            if !prefix.starts_with("fn ")
                || prefix.contains(['"', '(', '='])
                || !tail.starts_with("::")
                || new != format!("{prefix}{}{tail}", e.new_header)
            {
                return false;
            }
            let count = missing.get_mut(e.new_header.as_str()).unwrap();
            if *count == 0 {
                return false;
            }
            *count -= 1;
            true
        });
        ensure!(acceptable, "slice expansion changed Rust MIR at line {}: {:?} -> {:?}", i + 1, old, new);
    }
    ensure!(missing.values().all(|n| *n == 0), "missing slice impl body");
    Ok(())
}

pub(super) fn materialize(
    src: &Path,
    incoming: &Owners,
    modes: &[bool],
    read: impl Fn(bool, bool) -> Result<String>,
) -> Result<(Vec<String>, Vec<Value>)> {
    let inspect = || modes.iter().map(|&test| read(test, false)).collect::<Result<Vec<_>>>();
    let before = inspect()?;
    let selections = before.iter().map(|s| capture(src, incoming, s)).collect::<Result<Vec<_>>>()?;
    let selected = &selections[0];
    for other in &selections[1..] {
        // A test binary and a library have distinct crate disambiguators.
        // Check each DefPathHash against the same mode after the edit.
        ensure!(
            selected.len() == other.len()
                && selected.iter().all(|(site, item)| other
                    .get(site)
                    .is_some_and(|candidate| item.name == candidate.name && item.body == candidate.body)),
            "slice macro expansion differs under cfg(test)"
        );
    }
    if selected.is_empty() {
        return Ok((before, vec![]));
    }
    let edits = replace(src, selected)?;
    let after = inspect()?;
    for ((a, b), mode) in before.iter().zip(&after).zip(&selections) {
        compare(mode, a, b)?;
        ensure!(capture(src, incoming, b)?.is_empty(), "unaccounted expanded slice brackets");
    }
    Ok((after, edits))
}
