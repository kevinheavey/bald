use super::*;
use syn::{FnArg, Generics, Ident, Item, PathArguments, ReturnType, Signature, Type, TypeParamBound, spanned::Spanned};

pub(super) struct Parameters {
    pub element: String,
    pub implementations: Vec<(String, String)>,
}
pub(super) type Types = BTreeMap<String, Parameters>;
type Edits = BTreeMap<usize, (usize, String)>;

fn element(g: &Generics) -> Result<&Ident> {
    let mut params = g.type_params();
    let first = params.next().context("missing predicate element")?;
    ensure!(
        params.next().is_none() && first.default.is_none() && g.const_params().next().is_none(),
        "predicate needs one ordinary type parameter"
    );
    Ok(&first.ident)
}

fn single(ty: &Type, name: &str) -> bool {
    matches!(ty,Type::Path(p) if p.qself.is_none() && p.path.is_ident(name))
}

fn edit(edits: &mut Edits, start: usize, end: usize, replacement: String) -> Result<()> {
    let replacement = (end, replacement);
    ensure!(
        edits.insert(start, replacement.clone()).is_none_or(|old| old == replacement),
        "ambiguous callback at a shared trait bound"
    );
    Ok(())
}

fn parameter(
    text: &str,
    edits: &mut Edits,
    family: &Family,
    signature: &Signature,
    generics: &Generics,
) -> Result<String> {
    let sig = signature;
    ensure!(
        sig.ident == family.method
            && sig.generics.params.is_empty()
            && sig.generics.where_clause.is_none()
            && sig.variadic.is_none()
            && sig.abi.is_none()
            && sig.asyncness.is_none()
            && sig.constness.is_none()
            && sig.unsafety.is_none(),
        "unsupported required method"
    );
    let mut args = sig.inputs.iter();
    let (Some(FnArg::Receiver(receiver)), Some(FnArg::Typed(arg)), None) = (args.next(), args.next(), args.next())
    else {
        bail!("expected receiver and predicate")
    };
    ensure!(
        receiver.colon_token.is_none()
            && receiver.reference.is_none()
            && receiver.attrs.is_empty()
            && arg.attrs.is_empty(),
        "expected an ordinary receiver and predicate"
    );
    let Type::Reference(reference) = &*arg.ty else { bail!("expected a borrowed predicate") };
    let Type::ImplTrait(opaque) = &*reference.elem else { bail!("expected an anonymous predicate") };
    ensure!(
        reference.lifetime.is_none() && reference.mutability.is_none() && opaque.bounds.len() == 1,
        "unsupported predicate constraints"
    );
    let Some(TypeParamBound::Trait(bound)) = opaque.bounds.first() else { bail!("expected a predicate trait bound") };
    let name = element(generics)?.to_string();
    ensure!(
        bound.lifetimes.is_none()
            && bound.paren_token.is_none()
            && matches!(bound.modifier, syn::TraitBoundModifier::None),
        "unsupported predicate binder"
    );
    let PathArguments::Parenthesized(params) = &bound.path.segments.last().context("empty predicate path")?.arguments
    else {
        bail!("expected function syntax")
    };
    ensure!(params.inputs.len()==family.arity && params.inputs.iter().all(|t|
        matches!(t,Type::Reference(r) if r.lifetime.is_none() && r.mutability.is_none() && single(&r.elem,&name)))
        && matches!(&params.output,ReturnType::Type(_,ty) if single(ty,"bool")),
        "predicate arguments must be shared element references");
    let ReturnType::Type(_, out) = &sig.output else { bail!("missing return iterator") };
    ensure!(matches!(&**out,Type::ImplTrait(it) if it.bounds.len()==1), "unsupported iterator return bounds");
    let raw = text.get(bound.span().byte_range()).context("missing predicate spelling")?;
    ensure!(!raw.contains(['\n', '\r', '/', '!']), "unsupported predicate syntax");
    let end = generics.gt_token.context("missing generic list")?.span.byte_range().start;
    let sep = if generics.params.trailing_punct() { " " } else { ", " };
    edit(edits, end, end, format!("{sep}{PARAM}: {raw}"))?;
    let r = opaque.span().byte_range();
    edit(edits, r.start, r.end, PARAM.into())?;
    Ok(name)
}

fn extend(
    path: &syn::Path,
    offset: usize,
    family: &Family,
    element: &str,
    param: &str,
    edits: &mut Edits,
) -> Result<()> {
    let last = path.segments.last().context("missing private trait path")?;
    let PathArguments::AngleBracketed(args) = &last.arguments else { bail!("expected a trait type parameter") };
    ensure!(
        last.ident == family.name
            && args.args.len() == 1
            && matches!(args.args.first(),Some(syn::GenericArgument::Type(ty)) if single(ty,element)),
        "unexpected predicate trait path"
    );
    let pos = offset + args.gt_token.span.byte_range().start;
    let sep = if args.args.trailing_punct() { " " } else { ", " };
    syn::parse_str::<Ident>(param)?;
    edit(edits, pos, pos, format!("{sep}{param}"))
}

fn family(text: &str, group: &Family, edits: &mut Edits) -> Result<Parameters> {
    ensure!(!text.contains(PARAM), "predicate parameter name already in use");
    let source = syn::parse_file(text)?;
    let decl = source
        .items
        .iter()
        .find_map(|it| match it {
            Item::Trait(t) if t.ident.span().byte_range().start == group.declaration => Some(t),
            _ => None,
        })
        .context("expected a top-level predicate trait")?;
    ensure!(
        decl.ident == group.name
            && matches!(decl.vis, syn::Visibility::Inherited)
            && decl.auto_token.is_none()
            && decl.unsafety.is_none()
            && decl.generics.params.len() == 1,
        "predicate lift needs a private ordinary trait"
    );
    let method = decl
        .items
        .iter()
        .find_map(|it| match it {
            syn::TraitItem::Fn(f)
                if f.sig.ident.span().byte_range().start == group.signature && f.default.is_none() =>
            {
                Some(&f.sig)
            }
            _ => None,
        })
        .context("missing required predicate method")?;
    let element = parameter(text, edits, group, method, &decl.generics)?;
    let mut implementations = vec![];
    for &(header, item) in group.implementations.values() {
        let imp = source
            .items
            .iter()
            .find_map(|it| match it {
                Item::Impl(i) if i.impl_token.span.byte_range().start == header => Some(i),
                _ => None,
            })
            .context("missing slice implementation")?;
        let Some((None, path, _)) = &imp.trait_ else { bail!("expected a positive implementation") };
        let Type::Reference(reference) = &*imp.self_ty else { bail!("expected a slice reference") };
        let Type::Slice(slice) = &*reference.elem else { bail!("expected a slice") };
        let method = imp
            .items
            .iter()
            .find_map(|it| match it {
                syn::ImplItem::Fn(f) if f.sig.ident.span().byte_range().start == item => Some(&f.sig),
                _ => None,
            })
            .context("missing predicate implementation")?;
        let name = parameter(text, edits, group, method, &imp.generics)?;
        ensure!(single(&slice.elem, &name), "expected the slice's own element type");
        extend(path, 0, group, &name, PARAM, edits)?;
        let prefix = if reference.mutability.is_some() { "&mut " } else { "&" };
        implementations.push((format!("{prefix}[{name}]"), name));
    }
    for (usage, sites) in &group.uses {
        for &(a, b, _) in sites {
            let raw = text.get(a..b).context("unknown predicate bound")?;
            let path = syn::parse_str::<syn::Path>(raw)?;
            extend(&path, a, group, &usage.element, &usage.predicate, edits)?;
        }
    }
    Ok(Parameters { element, implementations })
}

pub(super) fn stage(src: &Path, groups: &Plan) -> Result<(Vec<Value>, Types)> {
    let mut files = BTreeMap::<&PathBuf, Edits>::new();
    let mut parameters = Types::new();
    let mut details = vec![];
    for (path, group) in groups {
        let text = fs::read_to_string(src.join(&group.file))?;
        let info = family(&text, group, files.entry(&group.file).or_default())?;
        let calls = group
            .uses
            .iter()
            .map(|(u, sites)| {
                json!({"owner":u.owner,"receiver":u.receiver,
            "element":u.element,"predicate":u.predicate,"bindings_and_calls":sites})
            })
            .collect::<Vec<_>>();
        details.push(json!({"source":group.file,"trait":path,"method":group.method,"parameter":PARAM,
            "arity":group.arity,"implementations":group.implementations,"consumers":calls}));
        parameters.insert(path.clone(), info);
    }
    for (file, edits) in files {
        let file = src.join(file);
        let mut text = fs::read_to_string(&file)?;
        let mut limit = text.len();
        for (start, (end, replacement)) in edits.into_iter().rev() {
            ensure!(start <= end && end <= limit && text.get(start..end).is_some(), "overlapping predicate changes");
            text.replace_range(start..end, &replacement);
            limit = start;
        }
        syn::parse_file(&text)?;
        fs::write(file, text)?;
    }
    Ok((details, parameters))
}
