//! Rattle's native function pointer traits exclude C callbacks. Keep all
//! data and signatures. Only convert the pointer when observing its address.
use super::*;

pub(crate) fn candidate(facts: &str) -> bool {
    facts.lines().any(|l| l.starts_with("c_enum\t"))
}

#[derive(Debug, PartialEq, Eq)]
struct Variant {
    name: String,
    pointer: Option<String>,
}
#[derive(Debug, PartialEq, Eq)]
struct Declaration {
    owner: String,
    variants: Vec<Variant>,
    derives: BTreeMap<String, usize>,
}
type Declarations = BTreeMap<PathBuf, BTreeMap<usize, Declaration>>;

fn plan(src: &Path, facts: &str) -> Result<Declarations> {
    let mut records = Declarations::new();
    for row in facts.lines().filter(|l| l.starts_with("c_enum\t")) {
        let parts = row.split('\t').collect::<Vec<_>>();
        let [_, name, call, kind @ ("Hash" | "Debug"), owner, "true", fields @ ..] = parts.as_slice() else {
            bail!("expected the standard callback enum derive")
        };
        let (file, pos) = at(src, name)?;
        let (other, site) = at(src, call)?;
        ensure!(file == other && site < pos && fields.len() > 1, "unrecognized callback enum {owner}");
        let mut variants = vec![];
        for (i, description) in fields.iter().enumerate() {
            let mut pieces = description.splitn(4, ':');
            let label = pieces.next().context("missing variant")?;
            ensure!(
                pieces.next() == Some("isize") && pieces.next() == Some(i.to_string().as_str()),
                "callback enum requires ordered isize tags"
            );
            let pointer = match pieces.next() {
                Some("") => None,
                Some(field) if field.starts_with("cb:") && !field.contains('|') => Some(field[3..].to_owned()),
                _ => bail!("expected unit or single C callback variant at {owner}::{label}"),
            };
            variants.push(Variant { name: label.to_owned(), pointer });
        }
        ensure!(variants.iter().any(|v| v.pointer.is_some()), "missing C callback");
        let item = records.entry(file).or_default().entry(pos).or_insert_with(|| Declaration {
            owner: owner.to_string(),
            variants: vec![],
            derives: BTreeMap::new(),
        });
        ensure!(
            item.owner == *owner
                && (item.variants.is_empty() || item.variants == variants)
                && item.derives.insert(kind.to_string(), site).is_none(),
            "inconsistent C callback enum {owner}"
        );
        item.variants = variants;
    }
    Ok(records)
}

// The item can be passed intact to a declarative macro which adds a cfg.
// Find the exact enum identifier that rustc reported, then parse the
// enclosing declaration with the original token spans.
fn declaration(stream: proc_macro2::TokenStream, pos: usize) -> Result<Option<syn::ItemEnum>> {
    use proc_macro2::{Delimiter, TokenTree as T};
    let tree = stream.into_iter().collect::<Vec<_>>();
    for (i, t) in tree.iter().enumerate() {
        let span = t.span().byte_range();
        if !span.contains(&pos) {
            continue;
        }
        if let T::Group(g) = t {
            return declaration(g.stream(), pos);
        }
        ensure!(
            matches!(t, T::Ident(_))
                && span.start == pos
                && i > 0
                && matches!(&tree[i-1],T::Ident(w) if w=="enum")
                && matches!(tree.get(i+1),Some(T::Group(g)) if g.delimiter()==Delimiter::Brace),
            "missing direct enum declaration"
        );
        let mut start = i - 1;
        if matches!(&tree[..start],[..,T::Ident(w),T::Group(g)] if w=="pub"&&g.delimiter()==Delimiter::Parenthesis) {
            start -= 2;
        } else if matches!(&tree[..start],[..,T::Ident(w)] if w=="pub") {
            start -= 1;
        }
        while matches!(&tree[..start],[..,T::Punct(mark),T::Group(g)] if mark.as_char()=='#'&&g.delimiter()==Delimiter::Bracket)
        {
            start -= 2;
        }
        return Ok(Some(syn::parse2(tree[start..=i + 1].iter().cloned().collect())?));
    }
    Ok(None)
}

fn fields(item: &syn::ItemEnum, site: &Declaration) -> Result<()> {
    let mut actual = site.variants.iter().peekable();
    for variant in &item.variants {
        ensure!(
            variant.attrs.iter().all(|a| a.path().is_ident("doc") || a.path().is_ident("cfg"))
                && variant.discriminant.is_none(),
            "unsupported callback enum variant attributes or discriminant"
        );
        if !actual.peek().is_some_and(|v| variant.ident == v.name) {
            ensure!(
                variant.attrs.iter().any(|a| a.path().is_ident("cfg")),
                "missing callback variant in compiler input"
            );
            continue;
        }
        let entry = actual.next().unwrap();
        let valid = match (&variant.fields, &entry.pointer) {
            (syn::Fields::Unit, None) => true,
            (syn::Fields::Unnamed(f), Some(_)) => {
                f.unnamed.len() == 1
                    && f.unnamed[0].attrs.is_empty()
                    && matches!(f.unnamed[0].ty, syn::Type::BareFn(_) | syn::Type::Path(_))
            }
            _ => false,
        };
        ensure!(valid, "unrecognized callback variant {}", entry.name);
    }
    ensure!(actual.next().is_none(), "missing callback enum declaration");
    Ok(())
}

fn implementations(guard: &str, name: &syn::Ident, site: &Declaration) -> Result<String> {
    let mut output = String::new();
    let raw = "unsafe { ::core::mem::transmute::<_, *const ()>(*__bald_callback) }";
    if site.derives.contains_key("Debug") {
        write!(
            output,
            r#"
{guard}
#[automatically_derived]
impl ::core::fmt::Debug for {name} {{
    fn fmt(&self,__bald_fmt:&mut ::core::fmt::Formatter<'_>)->::core::fmt::Result {{
        match self {{
"#
        )?;
        for variant in &site.variants {
            let v = &variant.name;
            if variant.pointer.is_some() {
                writeln!(
                    output,
                    r#"Self::{v}(__bald_callback)=>__bald_fmt.debug_tuple("{v}").field(&{raw}).finish(),"#
                )?;
            } else {
                writeln!(output, r#"Self::{v}=>__bald_fmt.write_str("{v}"),"#)?;
            }
        }
        output.push_str("}\n}\n}\n");
    }
    if site.derives.contains_key("Hash") {
        write!(
            output,
            r#"
{guard}
#[automatically_derived]
impl ::core::hash::Hash for {name} {{
    fn hash<__BaldHasher: ::core::hash::Hasher>(&self,__bald_state:&mut __BaldHasher) {{
        match self {{
"#
        )?;
        // Rust's derive hashes the signed discriminant, followed by
        // each field. Hashing Rattle's Discriminant would use write_u64,
        // observable by a hasher that overrides the integer methods.
        for (tag, variant) in site.variants.iter().enumerate() {
            let v = &variant.name;
            let number = format!("::core::hash::Hasher::write_isize(__bald_state,{tag}isize)");
            if variant.pointer.is_some() {
                writeln!(
                    output,
                    "Self::{v}(__bald_callback)=>{{{number}; ::core::hash::Hasher::write_usize(__bald_state,({raw}) as usize);}},"
                )?;
            } else {
                writeln!(output, "Self::{v}=>{number},")?;
            }
        }
        output.push_str("}\n}\n}\n");
    }
    syn::parse_file(&output)?;
    Ok(output)
}

fn rewrite(
    text: &str,
    item: &syn::ItemEnum,
    site: &Declaration,
    changes: &mut Vec<(Range<usize>, String)>,
) -> Result<()> {
    ensure!(
        item.generics.params.is_empty()
            && item.generics.where_clause.is_none()
            && site.owner.rsplit("::").next().is_some_and(|n| item.ident == n),
        "unexpected enum identity"
    );
    fields(item, site)?;
    let mut guard = String::new();
    let mut pending = site.derives.clone();
    for attr in &item.attrs {
        if attr.path().is_ident("cfg") {
            guard.push_str(text.get(attr.span().byte_range()).context("missing callback enum guard")?);
        } else if attr.path().is_ident("derive") {
            let list =
                attr.parse_args_with(syn::punctuated::Punctuated::<syn::Ident, syn::Token![,]>::parse_terminated)?;
            let mut keep = vec![];
            let mut remove = false;
            for id in list {
                let name = id.to_string();
                if let Some(byte) = pending.remove(&name) {
                    ensure!(byte == id.span().byte_range().start, "incorrect callback enum derive");
                    remove = true;
                } else {
                    ensure!(matches!(name.as_str(), "Clone" | "Copy"), "unreviewed derive on callback enum");
                    keep.push(name);
                }
            }
            if remove {
                changes.push((
                    attr.span().byte_range(),
                    if keep.is_empty() { String::new() } else { format!("#[derive({})]", keep.join(",")) },
                ));
            }
        } else {
            ensure!(
                attr.path().is_ident("doc") || attr.path().is_ident("allow"),
                "unsupported callback enum attribute"
            );
        }
    }
    ensure!(pending.is_empty(), "callback enum derive is not explicit");
    let at = item.brace_token.span.close().byte_range().end;
    changes.push((at..at, implementations(&guard, &item.ident, site)?));
    Ok(())
}

pub(crate) fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, facts: &str) -> Result<Value> {
    let records = plan(src, facts)?;
    ensure!(
        !records.is_empty() && records == plan(src, &r.discover_mode(id, p, src, !p.test)?)?,
        "callback enum differs under cfg(test)"
    );
    let before = [r.forward(id, p, src, false)?, r.forward(id, p, src, true)?];
    let mut inventory = vec![];
    for (file, items) in records {
        let mut text = fs::read_to_string(&file)?;
        let tokens =
            text.parse::<proc_macro2::TokenStream>().map_err(|_| anyhow::anyhow!("invalid callback enum source"))?;
        let mut changes = vec![];
        for (position, site) in items {
            let item = declaration(tokens.clone(), position)?.context("missing callback enum")?;
            rewrite(&text, &item, &site, &mut changes)?;
            let variants = site
                .variants
                .iter()
                .enumerate()
                .map(|(tag, v)| json!({"name":v.name,"isize":tag,"callback":v.pointer}))
                .collect::<Vec<_>>();
            inventory.push(json!({"enum":site.owner,"file":file.strip_prefix(src)?,"byte":position,
                "derives":site.derives,"variants":variants}));
        }
        changes.sort_by_key(|(span, _)| span.start);
        let mut limit = text.len();
        for (span, code) in changes.into_iter().rev() {
            ensure!(span.end <= limit && text.get(span.clone()).is_some(), "invalid callback enum edit");
            limit = span.start;
            text.replace_range(span, &code);
        }
        fs::write(file, text)?;
    }
    let mut after = vec![];
    for test in [false, true] {
        r.check_lints(id, p, src, test)?;
        ensure!(!candidate(&r.discover_mode(id, p, src, test)?), "remaining callback enum derive");
        after.push(r.forward(id, p, src, test)?);
    }
    let tracked = crate::script::check_forward_locations(&p.src, src, &before[0], Some(&before[1]), &after)?;
    Ok(json!({"rule":"C callback enum derives","classification":"experimental","enums":inventory,
        "checked":["library","test"],"tracked_references":tracked,
        "limit":"x86-64 Linux, unit and single C callback variants with default isize tags. Debug and Hash observe only the actual in-process address."}))
}
