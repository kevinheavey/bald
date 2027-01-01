use super::*;
use crate::reports::digest_bytes;
use syn::spanned::Spanned;

const ADAPTER: &str = include_str!("allocator.rs.in");

#[derive(Debug, PartialEq, Eq)]
pub(super) struct Selection {
    start: usize,
    owner: String,
    provider: String,
    ty: String,
    implementation: String,
    methods: BTreeMap<String, String>,
}

pub(super) fn capture(src: &Path, raw: &str) -> Result<Option<Selection>> {
    let mut lines = raw.lines().filter(|l| !l.starts_with("startup-") && !l.starts_with("process-input"));
    ensure!(lines.next_back() == Some("entry-complete"), "incomplete entry point inventory");
    let Some(first) = lines.next() else { return Ok(None) };
    ensure!(first == "system_installed", "unsupported allocator imports in executable");
    let mut selection: Option<Selection> = None;
    for row in lines {
        let fields = row.split('\t').collect::<Vec<_>>();
        let ["allocation", site, owner, provider, ty, implementation, op, target] = fields.as_slice() else {
            anyhow::bail!("unrecognized executable allocator operation")
        };
        let (path, start) = crate::storage::at(src, site)?;
        ensure!(path == src.join("main.rs"), "global allocator must be in main.rs");
        let current = selection.get_or_insert_with(|| Selection {
            start,
            owner: (*owner).into(),
            provider: (*provider).into(),
            ty: (*ty).into(),
            implementation: (*implementation).into(),
            methods: BTreeMap::new(),
        });
        ensure!(
            current.start == start
                && current.owner == *owner
                && current.provider == *provider
                && current.ty == *ty
                && current.implementation == *implementation
                && *target == format!("{implementation}::{op}")
                && current.methods.insert((*op).into(), (*target).into()).is_none(),
            "ambiguous global allocator implementation"
        );
    }
    let s = selection.context("unsupported global allocator, expected a concrete dependency type")?;
    ensure!(
        s.methods.keys().map(String::as_str).eq(["alloc", "alloc_zeroed", "dealloc", "realloc"]),
        "installation requires four explicit GlobalAlloc methods"
    );
    Ok(Some(s))
}

impl Selection {
    pub(super) fn install(
        &self,
        root: &Path,
        src: &Path,
        p: &Package,
        labels: &BTreeMap<String, String>,
    ) -> Result<(String, Value)> {
        let mut providers = p.deps.iter().filter(|dep| ident(dep) == self.provider);
        let provider = providers.next().context("allocator must be supplied by a direct dependency")?;
        ensure!(
            providers.next().is_none() && !p.deps.iter().any(|d| ident(d) == system::NAME),
            "allocator dependency collision"
        );
        let label = &labels[provider];
        let dir = support::checked_package(root, label, &self.provider)?;
        let library =
            support::dependency(root, &dir, system::MANIFEST, system::NAME)?.context("missing System dependency")?;
        ensure!(library == system::standard_library(root)?, "unexpected System archive or interface");
        let supplied: Value = serde_json::from_slice(&fs::read(dir.join(system::MANIFEST))?)?;
        ensure!(
            supplied["explicit_implementations"].as_array().is_some_and(|a| !a.is_empty()),
            "provider has no explicit allocator implementation"
        );
        let file = src.join("main.rs");
        let original = fs::read_to_string(&file)?;
        let syntax = syn::parse_file(&original)?;
        let mut choices = syntax.items.iter().filter_map(|i| match i {
            syn::Item::Static(s) if s.static_token.span.byte_range().start == self.start => Some(s),
            _ => None,
        });
        let item = choices.next().context("no directly declared allocator static")?;
        let [attr] = item.attrs.as_slice() else { anyhow::bail!("attributed global allocator") };
        ensure!(
            choices.next().is_none()
                && item.ident == self.owner
                && matches!(item.vis, syn::Visibility::Inherited)
                && matches!(item.mutability, syn::StaticMutability::None)
                && matches!(&attr.meta,syn::Meta::Path(path) if path.is_ident("global_allocator")),
            "expected a private global allocator static"
        );
        let module = format!("__bald_allocator_{}", &digest_bytes(original.as_bytes())[..16]);
        ensure!(!original.contains(&module) && !original.contains(system::NAME), "allocator helper collision");
        let range = attr.span().byte_range();
        let blank: String =
            original[range.clone()].chars().map(|c| if matches!(c, '\n' | '\r') { c } else { ' ' }).collect();
        ensure!(blank.len() == range.len(), "non-ASCII global allocator attribute");
        let adapter = ADAPTER.replace("__MODULE__", &module).replace("__OWNER__", &self.owner);
        let mut generated = original.clone();
        generated.replace_range(range.clone(), &blank);
        generated.push('\n');
        generated.push_str(&adapter);
        syn::parse_file(&generated)?;
        fs::write(file, &generated)?;
        Ok((
            library.clone(),
            json!({"rule":"program allocator","classification":"foreign",
            "library":library,"allocator_provider":label,"type":self.ty,"implementation":self.implementation,
            "owner":self.owner,"methods":self.methods,"attribute":[range.start,range.end],
            "source_sha256":digest_bytes(original.as_bytes()),"output_sha256":digest_bytes(generated.as_bytes()),
            "adapter_sha256":digest_bytes(adapter.as_bytes()),
            "verification":"Rust compiler allocation functions agree on a static and implementation in the ordinary and test executables.",
            "limit":"The allocator bridge and linked executable are unproved. MIR does not establish successful linking or runtime behavior."}),
        ))
    }
}
