//! Keep a bool-indexed newtype's constant usable in other constants,
//! promoted borrows and patterns. Each concrete implementation constructs
//! exactly the old value. No consumer expression is changed.
use super::*;
use syn::{Expr, ImplItem, PathArguments, Type, spanned::Spanned};

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub(super) struct Constructor {
    pub(super) witness: String,
    pub(super) member: String,
    integer: String,
    bits: String,
}

impl Constructor {
    fn new(key: &str, ty: &str, left: &str, right: &str) -> Result<Self> {
        ensure!(left == right, "different constructor values for {key}");
        let digest = crate::reports::digest_bytes(key.as_bytes());
        Ok(Self {
            witness: format!("__BaldValue{}", &digest[..16]),
            member: format!("__BALD_VALUE_{}", digest[..16].to_ascii_uppercase()),
            integer: ty.into(),
            bits: left.parse::<u128>()?.to_string(),
        })
    }
}

pub(super) fn present(map: &Registry) -> bool {
    map.values().any(|e| matches!(e, Rule::Constructor(_)))
}

fn forward(
    text: &str,
    pos: usize,
    decl: usize,
    key: &str,
    selected: &Constructor,
) -> Result<(Range<usize>, usize, String)> {
    let ast = syn::parse_file(text)?;
    let (imp, peers) = provider::items(&ast, pos)?;
    ensure!(
        provider::docs(&imp.attrs) && imp.trait_.is_none() && imp.unsafety.is_none() && imp.defaultness.is_none(),
        "unsupported newtype impl {key}"
    );
    let flag = provider::parameter(&imp.generics)?;
    let Type::Path(path) = &*imp.self_ty else { bail!("expected named newtype") };
    ensure!(
        path.qself.is_none() && path.path.leading_colon.is_none() && path.path.segments.len() == 1,
        "qualified newtype {key}"
    );
    let id = &path.path.segments[0].ident;
    let PathArguments::AngleBracketed(args) = &path.path.segments[0].arguments else {
        bail!("missing boolean argument")
    };
    ensure!(
        args.args.len() == 1
            && matches!(&args.args[0],syn::GenericArgument::Type(Type::Path(p)) if p.qself.is_none()&&p.path.is_ident(flag)),
        "indirect boolean argument in {key}"
    );
    let item = imp
        .items
        .iter()
        .find_map(|entry| match entry {
            ImplItem::Const(c) if c.ident.span().byte_range().start == decl => Some(c),
            _ => None,
        })
        .context("missing constant in boolean impl")?;
    let name = &item.ident;
    ensure!(
        key.ends_with(&format!("::{id}::{name}"))
            && item.defaultness.is_none()
            && item.generics.params.is_empty()
            && item.generics.where_clause.is_none()
            && provider::docs(&item.attrs)
            && matches!(&item.ty,Type::Path(p) if p.qself.is_none()&&p.path.is_ident("Self")),
        "expected simple Self constant {key}"
    );
    let Expr::Call(call) = &item.expr else { bail!("missing newtype initializer") };
    ensure!(
        call.attrs.is_empty()
            && matches!(&*call.func,Expr::Path(p) if p.attrs.is_empty()&&p.path.is_ident("Self"))
            && call.args.len() == 1,
        "expected direct Self constructor {key}"
    );
    let Expr::Lit(lit) = &call.args[0] else { bail!("nonliteral newtype initializer") };
    let syn::Lit::Int(value) = &lit.lit else { bail!("expected integer initializer") };
    ensure!(
        lit.attrs.is_empty() && value.base10_parse::<u128>()?.to_string() == selected.bits,
        "constructor literal differs from evaluated value"
    );
    let declaration = item.span().byte_range();
    let point = peers.last().context("missing newtype module")?.span().byte_range().end;
    let prefix = text.get(declaration.start..item.expr.span().byte_range().start).context("invalid constant header")?;
    let expr = text.get(item.expr.span().byte_range()).context("invalid constant body")?;
    let Constructor { witness, member, .. } = selected;
    let code = format!(
        r#"
#[doc(hidden)]
pub trait {witness}: ::core::marker::Sized {{
    #[doc(hidden)]
    const {member}: Self;
}}
impl {witness} for {id}<false> {{ const {member}: Self = {expr}; }}
impl {witness} for {id}<true> {{ const {member}: Self = {expr}; }}
impl<const {flag}: bool> {id}<{flag}> where Self: {witness} {{
    {prefix}<Self as {witness}>::{member};
}}
"#
    );
    Ok((declaration, point, code))
}

pub(super) fn declarations(src: &Path, facts: &str, map: &mut Registry, edits: &mut Edits) -> Result<()> {
    let mut appended = BTreeMap::<(PathBuf, usize), String>::new();
    for row in facts.lines().filter(|s| s.starts_with("boolean_value\tliteral\t")) {
        let parts = row.split('\t').collect::<Vec<_>>();
        let [_, _, key, ty, left, right, site, decl] = parts.as_slice() else {
            bail!("invalid newtype constant record")
        };
        let (file, pos) = at(src, site)?;
        let (other, decl) = at(src, decl)?;
        ensure!(file == other, "constant declared outside its impl");
        let current = Constructor::new(key, ty, left, right)?;
        let text = fs::read_to_string(&file)?;
        let (span, point, code) = forward(&text, pos, decl, key, &current)?;
        let padding = text[span.clone()].chars().filter(|ch| *ch == '\n').collect();
        edits.add(src, &file, span, padding, "move constant")?;
        appended.entry((file, point)).or_default().push_str(&code);
        ensure!(
            map.insert(key.to_string(), Rule::Constructor(current)).is_none(),
            "overlapping newtype constants for {key}"
        );
    }
    for ((file, point), code) in appended {
        edits.add(src, &file, point..point, code, "forward newtype constants")?;
    }
    Ok(())
}

#[derive(Debug, Default, PartialEq, Eq)]
struct Evidence {
    declarations: BTreeSet<String>,
    reads: Vec<String>,
}

fn inventory(facts: &str, map: &Registry, after: bool) -> Result<Evidence> {
    let mut observed = Evidence::default();
    for line in facts.lines().filter(|s| s.starts_with("boolean_read\t") || s.starts_with("boolean_value\t")) {
        let parts = line.split('\t').collect::<Vec<_>>();
        match parts.as_slice() {
            ["boolean_value", role, key, ty, l, r, _, _] => {
                let Some(Rule::Constructor(item)) = map.get(*key) else { continue };
                let expected = if after { format!("{}::{}", item.witness, item.member) } else { "literal".to_owned() };
                ensure!(
                    expected == *role
                        && item == &Constructor::new(key, ty, l, r)?
                        && observed.declarations.insert(key.to_string()),
                    "forwarding changed the value of {key}"
                );
            }
            ["boolean_read", key, "expression" | "pattern", flag, caller] if !caller.is_empty() => {
                if matches!(map.get(*key), Some(Rule::Constructor(_))) {
                    ensure!(matches!(*flag, "true" | "false"), "unresolved boolean argument of {key}");
                    observed.reads.push(line.to_owned());
                }
            }
            _ => bail!("invalid typed newtype evidence"),
        }
    }
    // Keep rustc's body and visit order. A sorted inventory could miss
    // two expressions exchanging their resolved constants in one body.
    Ok(observed)
}

pub(super) fn before(facts: &str, map: &Registry) -> Result<()> {
    if present(map) {
        inventory(facts, map, false)?;
    }
    Ok(())
}

pub(super) fn check(original: &str, current: &str, map: &Registry) -> Result<()> {
    ensure!(inventory(original, map, false)? == inventory(current, map, true)?, "newtype declarations or uses changed");
    Ok(())
}
pub(super) fn required(facts: &str, map: &Registry) -> Result<bool> {
    Ok(inventory(facts, map, false)? != Evidence::default())
}
