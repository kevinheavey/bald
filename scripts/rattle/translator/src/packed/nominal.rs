//! Packed storage for nominal integers. Declare the conversion in the
//! module that owns the private tuple fields. All reads and writes have
//! the logical ID type, including nested tuple constructors.
use super::*;

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub(super) struct Id {
    integer: String,
    // Outermost constructor first, each path is resolved by rustc.
    chain: Vec<String>,
}

pub(super) fn parse(s: &str) -> Result<Id> {
    let (leaf, names) = s.strip_prefix("nominal:").and_then(|v| v.split_once(':')).context("invalid nominal layout")?;
    let id = Id { integer: leaf.into(), chain: names.split(',').map(str::to_owned).collect() };
    id.width()?;
    let (owner, _) = id.outer()?;
    for key in &id.chain {
        let (module, name) = key.rsplit_once("::").context("invalid ID path")?;
        ensure!(module == owner && syn::parse_str::<syn::Ident>(name).is_ok(), "nonlocal ID constructor");
    }
    Ok(id)
}

impl Id {
    fn outer(&self) -> Result<(&str, &str)> {
        self.chain.first().and_then(|k| k.rsplit_once("::")).context("missing nominal type")
    }
    pub(super) fn width(&self) -> Result<usize> {
        match self.integer.as_str() {
            "u16" | "i16" => Ok(2),
            "u32" | "i32" => Ok(4),
            "u64" | "i64" => Ok(8),
            _ => bail!("unsupported nominal integer"),
        }
    }

    pub(super) fn path(&self, provider: &str) -> Result<String> {
        let (owner, name) = self.outer()?;
        let path = owner.split_once("::").map_or("", |(_, p)| p);
        let prefix = if path.is_empty() { String::new() } else { format!("::{path}") };
        Ok(format!("{provider}{prefix}::__BaldWireId{name}"))
    }

    fn wrapper(&self, default: bool) -> Result<String> {
        let (_, name) = self.outer()?;
        let wire = format!("__BaldWireId{name}");
        let bytes = self.width()?;
        let projection = ".0".repeat(self.chain.len());
        let mut value = format!("::core::primitive::{}::from_ne_bytes(self.0)", self.integer);
        for key in self.chain.iter().rev() {
            let (_, ty) = key.rsplit_once("::").context("missing ID constructor")?;
            value = format!("{ty}({value})");
        }
        let mut code = format!(
            r#"
#[doc(hidden)]
#[repr(transparent)]
#[derive(Clone,Copy)]
pub(crate) struct {wire}([u8; {bytes}]);
impl {wire} {{
    #[inline(always)]
    pub(crate) const fn __bald_load_integer(self) -> {name} {{ {value} }}
    #[inline(always)]
    pub(crate) const fn __bald_store_integer(x: {name}) -> Self {{ Self(x{projection}.to_ne_bytes()) }}
}}
const _: () = {{
    assert!(::core::mem::size_of::<{wire}>() == {bytes});
    assert!(::core::mem::align_of::<{wire}>() == 1);
}};
"#
        );
        if default {
            code.push_str(&format!(
                r#"
impl ::core::default::Default for {wire} {{
    #[inline]
    fn default() -> Self {{ Self::__bald_store_integer(<{name} as ::core::default::Default>::default()) }}
}}
"#
            ));
        }
        Ok(code)
    }
}

fn default_required(item: &syn::ItemStruct) -> Result<bool> {
    let mut default = false;
    for attr in &item.attrs {
        if attr.path().is_ident("derive") {
            for path in
                attr.parse_args_with(syn::punctuated::Punctuated::<syn::Path, syn::Token![,]>::parse_terminated)?
            {
                if path.is_ident("Default") {
                    default = true;
                } else {
                    ensure!(
                        path.is_ident("Clone") || path.is_ident("Copy"),
                        "unsupported derive on a packed ID record"
                    );
                }
            }
        } else {
            ensure!(
                attr.path().is_ident("doc") || attr.path().is_ident("repr"),
                "unsupported attribute on a packed ID record"
            );
        }
    }
    Ok(default)
}

// Match the same physical, unconditional constructors in both compiler
// configurations. A single byte representation may serve multiple records.
pub(super) fn helpers(plan: &Plan) -> Result<BTreeMap<PathBuf, String>> {
    let mut todo = BTreeMap::new();
    let mut seen = BTreeSet::new();
    for ((file, at), key) in &plan.declarations {
        for field in plan.records[key].fields.values() {
            let FieldKind::Nominal(id) = &field.kind else { continue };
            let unit = syn::parse_file(&fs::read_to_string(file)?)?;
            let item = structure(&unit, *at)?;
            let default = default_required(item)?;
            let outer = id.chain.first().context("missing ID type")?;
            let (home, _) = plan.ids.get(outer).context("missing ID declaration")?;
            let defs = syn::parse_file(&fs::read_to_string(home)?)?;
            for layer in &id.chain {
                let (path, pos) = plan.ids.get(layer).context("missing inner ID")?;
                let ty = structure(&defs, *pos)?;
                let valid = ty.attrs.iter().all(|a| ["doc", "repr", "derive"].iter().any(|k| a.path().is_ident(k)));
                ensure!(
                    path == home
                        && layer.rsplit_once("::").is_some_and(|(_, name)| ty.ident == name)
                        && ty.generics.params.is_empty()
                        && valid
                        && matches!(&ty.fields,syn::Fields::Unnamed(f) if f.unnamed.len()==1 && f.unnamed[0].attrs.is_empty()),
                    "expected an unconditional local tuple ID"
                );
                seen.insert(layer);
            }
            let (prior, needs) = todo.entry((home, outer)).or_insert((id, false));
            ensure!(*prior == id, "conflicting ID storage");
            *needs |= default;
        }
    }
    ensure!(seen.into_iter().eq(plan.ids.keys()), "unused ID constructor evidence");
    let mut files = BTreeMap::<PathBuf, String>::new();
    for ((home, _), (id, default)) in todo {
        files.entry(home.clone()).or_default().push_str(&id.wrapper(default)?);
    }
    Ok(files)
}

fn structure(unit: &syn::File, at: usize) -> Result<&syn::ItemStruct> {
    unit.items
        .iter()
        .find_map(|i| match i {
            syn::Item::Struct(s) if s.ident.span().byte_range().start == at => Some(s),
            _ => None,
        })
        .context("packed ID must be defined at module level")
}
