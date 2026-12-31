//! A use of the public alias in another crate's impl of the original
//! trait asks Rattle to prove the very impl it is defining. Expose the
//! already supplied projection only there. All ordinary clients retain
//! their original source.
use super::*;
use crate::storage::at;
use syn::{GenericArgument, Item, PathArguments, Type, spanned::Spanned};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Site {
    file: PathBuf,
    offset: usize,
    provider: String,
    owner: String,
    implementation: String,
    entry: String,
    data: String,
    stack: String,
}

pub(super) type Clients = BTreeSet<Site>;

pub(super) fn parse(src: &Path, records: &str, state: &str) -> Result<Clients> {
    let mut sites = BTreeSet::new();
    for line in records.lines().filter_map(|s| s.strip_prefix("assoc_client\t")) {
        let items: Vec<_> = line.split('\t').collect();
        let [status, provider, owner, implementation, pos, entry, data, stack] = items.as_slice() else {
            bail!("incomplete record consumer")
        };
        ensure!(*status == state, "record consumer saw the wrong dependency layer");
        let (file, offset) = at(src, pos)?;
        ensure!(
            sites.insert(Site {
                file,
                offset,
                provider: provider.to_string(),
                owner: owner.to_string(),
                implementation: implementation.to_string(),
                entry: entry.to_string(),
                data: data.to_string(),
                stack: stack.to_string()
            }),
            "duplicate record consumer"
        );
    }
    Ok(sites)
}

pub(super) fn files(sites: &Clients) -> BTreeSet<PathBuf> {
    sites.iter().map(|s| s.file.clone()).collect()
}

pub(super) fn verify(before: &Clients, after: &Clients) -> Result<()> {
    // A new type spelling can change later offsets. Compare each
    // implementation's identity, resolved trait and associated items.
    let keys = |sites: &Clients| sites.iter().map(|s| Site { offset: 0, ..s.clone() }).collect::<BTreeSet<_>>();
    let original = keys(before);
    ensure!(
        original.len() == before.len() && before.len() == after.len() && original == keys(after),
        "changed record consumer or associated projection"
    );
    Ok(())
}

fn element(ty: &Type) -> Result<&syn::TypePath> {
    let inner = match ty {
        Type::Array(a) => a,
        Type::Path(p) if p.qself.is_none() => {
            let args = arguments(p)?;
            ensure!(args.len() == 1, "expected a single stored array");
            let GenericArgument::Type(Type::Array(a)) = &args[0] else { bail!("expected storage array") };
            a
        }
        _ => bail!("expected array or single owner of an array"),
    };
    let Type::Path(p) = &*inner.elem else { bail!("expected a record type path") };
    Ok(p)
}

fn arguments(p: &syn::TypePath) -> Result<&syn::punctuated::Punctuated<GenericArgument, syn::Token![,]>> {
    let path = &p.path;
    ensure!(
        p.qself.is_none() && path.segments.iter().rev().skip(1).all(|seg| seg.arguments.is_empty()),
        "unexpected record path"
    );
    let seg = path.segments.last().context("missing record path")?;
    let PathArguments::AngleBracketed(args) = &seg.arguments else { bail!("missing record arguments") };
    Ok(&args.args)
}

fn expand(src: &str, syntax: &syn::File, site: &Site) -> Result<(std::ops::Range<usize>, String)> {
    let (imp, decl) = syntax
        .items
        .iter()
        .find_map(|item| {
            let Item::Impl(imp) = item else { return None };
            imp.items.iter().find_map(|m| match m {
                syn::ImplItem::Type(d) if d.ident.span().byte_range().start == site.offset => Some((imp, d)),
                _ => None,
            })
        })
        .context("expected a module-level associated type implementation")?;
    ensure!(decl.ident == site.stack, "storage member changed");
    let (_, path, _) = imp.trait_.as_ref().context("missing trait implementation")?;
    let trait_name = path.segments.last().context("missing trait path")?;
    let PathArguments::AngleBracketed(params) = &trait_name.arguments else { bail!("missing storage parameter") };
    let q = element(&decl.ty)?;
    let args = arguments(q)?;
    ensure!(args.len() == 2 && params.args.len() == 1, "expected an element parameter and Self");
    let (
        GenericArgument::Type(Type::Path(t)),
        GenericArgument::Type(Type::Path(s)),
        GenericArgument::Type(Type::Path(p)),
    ) = (&args[0], &args[1], &params.args[0])
    else {
        bail!("unexpected record type arguments")
    };
    let input = t.path.get_ident().context("expected the type parameter of the storage implementation")?;
    ensure!(
        t.qself.is_none()
            && s.qself.is_none()
            && s.path.is_ident("Self")
            && p.qself.is_none()
            && p.path.is_ident(input),
        "expected the corresponding type parameter and Self"
    );
    let first = q.path.segments.last().context("missing record name")?.ident.span().byte_range().start;
    let range = q.span().byte_range();
    let original = src.get(range.clone()).context("invalid consumer record span")?;
    ensure!(
        !original.contains(['\n', '\r', '!', '#']) && !original.contains("/*") && !original.contains("//"),
        "expected a direct record path on a single line"
    );
    let prefix = if q.path.segments.len() == 1 {
        if path.segments.len() > 1 {
            src.get(path.span().byte_range().start..trait_name.ident.span().byte_range().start)
                .context("invalid storage trait path")?
                .to_owned()
        } else {
            format!("::{}::", site.provider)
        }
    } else {
        src.get(range.start..first).context("invalid record prefix")?.to_owned()
    };
    ensure!(!prefix.contains(['\n', '\r', '!', '#']) && !prefix.contains("/*"), "unsupported storage qualifier");
    Ok((
        range,
        format!("{prefix}{PREFIX}{}<{input},Self,::core::marker::PhantomData<Self::{}>>", site.entry, site.data),
    ))
}

pub(super) fn apply(src: &Path, sites: &Clients) -> Result<Vec<Value>> {
    let mut changes = vec![];
    for file in files(sites) {
        let mut text = fs::read_to_string(&file)?;
        let syntax = syn::parse_file(&text)?;
        let mut end = text.len();
        for site in sites.iter().rev().filter(|s| s.file == file) {
            let (range, new) = expand(&text, &syntax, site)?;
            ensure!(range.end <= end, "overlapping record consumers");
            end = range.start;
            changes.push(json!({"file":file.strip_prefix(src)?,"byte":end,"provider":site.provider,
                 "owner":site.owner,"impl":site.implementation,"original":&text[range.clone()],"replacement":new}));
            text.replace_range(range, &new);
        }
        fs::write(&file, text)?;
    }
    Ok(changes)
}
