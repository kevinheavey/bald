//! Pointer-pair volatile accesses in the selected release application.
use crate::{graph::Package, resolve::Resolver};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};
use syn::{spanned::Spanned, visit::Visit};
mod native;
mod observe;
pub(crate) use observe::{Caller, Family, Payload};

pub const NAME: &str = "rt_volatile";
pub const MANIFEST: &str = "volatile-dependency.json";
pub const REFERENCE: &str = "pub use ::core::ptr::{read_volatile, write_volatile};\n";

pub(crate) const MARKER: &str = "__RtPointerSlot";
pub(crate) const TRAIT: &str = "
/// Payloads admitted for the volatile transfers of this application.
///
/// # Safety
/// A payload must have exactly two pointer fields in adjacent machine
/// words. The volatile operations require the original exclusion guarantees.
#[doc(hidden)]
pub unsafe trait __RtPointerSlot {}
";

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Identity {
    pub methods: BTreeMap<String, String>,
    // Keep multiplicity when one method has several volatile operations.
    operations: Vec<(String, String)>,
}

#[derive(Debug, Clone)]
pub(crate) enum Projection {
    Provider(Identity),
    Consumer {
        provider: String,
        methods: BTreeMap<String, String>,
        payload: String,
        fields: [String; 2],
        calls: BTreeMap<String, usize>,
    },
}

impl Payload {
    pub(crate) fn declaration(&self, source: &str) -> Result<(String, [String; 2])> {
        let parsed = syn::parse_file(source)?;
        let mut found = parsed.items.iter().filter_map(|i| match i {
            syn::Item::Struct(s) if s.ident.span().byte_range().start == self.location.byte => Some(s),
            _ => None,
        });
        let item = found.next().context("payload needs a direct top-level declaration")?;
        ensure!(
            found.next().is_none() && item.generics.params.is_empty() && item.fields.len() == 2,
            "changed volatile payload"
        );
        let name = item.ident.to_string();
        ensure!(self.name.rsplit("::").next() == Some(name.as_str()), "different volatile type name");
        let mut names = [String::new(), String::new()];
        for (i, field) in item.fields.iter().enumerate() {
            let label = field.ident.as_ref().map_or_else(|| i.to_string(), ToString::to_string);
            ensure!(self.fields[i].split(':').next() == Some(label.as_str()), "changed volatile payload fields");
            names[i] = label;
        }
        Ok((name, names))
    }
}

fn rewrite(src: &Path, family: Family) -> Result<Vec<Value>> {
    #[derive(Default)]
    struct Calls(BTreeMap<usize, syn::Path>);
    impl<'a> Visit<'a> for Calls {
        fn visit_expr_call(&mut self, e: &'a syn::ExprCall) {
            if let syn::Expr::Path(f) = &*e.func
                && f.qself.is_none()
            {
                self.0.insert(f.path.span().byte_range().start, f.path.clone());
            }
            syn::visit::visit_expr_call(self, e);
        }
    }
    let mut files = BTreeMap::<PathBuf, Vec<_>>::new();
    for site in family.accesses {
        files.entry(site.location.file.clone()).or_default().push(site);
    }
    let mut changes = vec![];
    for (file, mut sites) in files {
        let path = src.join(&file);
        let mut code = fs::read_to_string(&path)?;
        let mut calls = Calls::default();
        calls.visit_file(&syn::parse_file(&code)?);
        sites.sort_by_key(|s| s.location.byte);
        let mut end = code.len();
        for site in sites.into_iter().rev() {
            let start = site.location.byte;
            let f = calls.0.remove(&start).context("volatile operation needs a direct call")?;
            let op = format!("{}_volatile", site.operation);
            let target = f.segments.last().context("missing volatile operation")?;
            let range = f.span().byte_range();
            ensure!(
                target.ident == op && range.end <= end && f.segments.iter().all(|s| s.arguments.is_empty()),
                "unsupported volatile call syntax"
            );
            let replacement = format!("::{NAME}::{op}");
            changes.push(json!({"owner":site.owner,"file":file,"byte":start,"source":&code[range.clone()],"replacement":replacement}));
            code.replace_range(range, &replacement);
            end = start;
        }
        syn::parse_file(&code)?;
        fs::write(path, code)?;
    }
    Ok(changes)
}

impl Projection {
    pub(crate) fn apply(
        &self,
        root: &Path,
        src: &Path,
        id: &str,
        p: &Package,
        r: &Resolver<'_>,
    ) -> Result<(Option<String>, Value)> {
        ensure!(p.cargo_source.is_some() && p.edition != "2015", "require a private application projection");
        match self {
            Self::Provider(expected) => {
                ensure!(fs::read_to_string(src.join("lib.rs"))?.contains(TRAIT), "missing volatile marker");
                let inspect = |test| Family::inspect(src, &r.volatile(id, p, src, test, id)?);
                let family = inspect(false)?;
                ensure!(family.identity() == *expected && family == inspect(true)?, "changed volatile access family");
                let sites = r.check_facade(id, p, src, (NAME, REFERENCE), || rewrite(src, family))?;
                let (label, archive) = native::publish(root)?;
                let edit = json!({
                    "rule":"volatile pointer pair transfers","classification":"foreign","library":label,
                    "scope":"selected application only","methods":expected.methods,"sites":sites,"archive":archive,
                    "rust_facade_sha256":crate::reports::digest_bytes(REFERENCE.as_bytes()),
                    "verification":"Qualified Rust MIR with original volatile operations in library and test configurations. LLVM memory operations and native code checked separately.",
                    "limit":"The original unsafe preconditions remain. These are two-word volatile transfers, not atomic operations. Concurrent conflicting accesses are a data race. No proof of synchronization or race freedom."
                });
                crate::save_json(&src.parent().context("volatile library directory")?.join(MANIFEST), &edit)?;
                Ok((Some(label), edit))
            }
            Self::Consumer { provider, methods, payload, fields, calls } => {
                let inspect = |test| Caller::inspect(src, &r.volatile(id, p, src, test, provider)?, methods);
                let caller = inspect(false)?;
                let ty = &caller.payload;
                ensure!(
                    ty.name == *payload && ty.fields == *fields && caller.calls == *calls && caller == inspect(true)?,
                    "volatile client or payload changed after projection"
                );
                let file = src.join(&ty.location.file);
                let mut source = fs::read_to_string(&file)?;
                let (name, [first, second]) = ty.declaration(&source)?;
                ensure!(
                    source.contains(&format!("unsafe impl ::{provider}::{MARKER} for {name} {{}}")),
                    "missing volatile payload marker"
                );
                // The two words travel as opaque pointers. Neither adapter
                // interprets which word contains data or a function address.
                source.push_str(&format!(
                    r#"
const _: () = {{
    ::core::assert!(::core::mem::size_of::<{name}>() == 16);
    ::core::assert!(::core::mem::align_of::<{name}>() == 8);
    ::core::assert!((::core::mem::offset_of!({name}, {first}) == 0 && ::core::mem::offset_of!({name}, {second}) == 8)
        || (::core::mem::offset_of!({name}, {first}) == 8 && ::core::mem::offset_of!({name}, {second}) == 0));
}};
"#
                ));
                syn::parse_file(&source)?;
                fs::write(file, source)?;
                ensure!(
                    caller == inspect(false)? && caller == inspect(true)?,
                    "volatile payload checks changed bindings"
                );
                Ok((
                    None,
                    json!({
                        "rule":"volatile payload layout","classification":"experimental","provider":provider,
                        "scope":"selected application only","payload":payload,"rust_fields":fields,"calls":calls,
                        "limit":"A pair of opaque pointer words. Both field orders are valid. No interchange of typed records across the ABI."
                    }),
                ))
            }
        }
    }
}
