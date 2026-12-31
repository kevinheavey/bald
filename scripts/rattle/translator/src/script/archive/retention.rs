//! Preserve a private, unreferenced #[used] C function pointer. rustc
//! emits an aligned SHF_GNU_RETAIN slot on this target. Pulling a .o
//! from the archive alone would still allow section garbage collection.
use super::*;
use syn::{Item, spanned::Spanned};

#[derive(Debug, PartialEq, Eq, serde::Serialize)]
pub(super) struct Slot {
    owner: String,
    declaration: String,
    symbol: String,
}

pub(super) fn active(library: &Library) -> bool {
    library.cargo.as_ref().is_some_and(|s| s.hooks.active())
}

fn pointer<'a>(library: &Library, facts: &'a str, before: bool) -> Result<Option<(Slot, &'a str)>> {
    let mut pointer = None;
    for row in facts.lines().filter(|s| s.starts_with("pointer\t")) {
        let fields = row.split('\t').collect::<Vec<_>>();
        let ["pointer", owner, path, name, loc, used] = fields.as_slice() else {
            bail!("invalid native function pointer evidence")
        };
        let used = used.parse::<bool>()?;
        if !active(library) && !used {
            continue;
        }
        ensure!(
            active(library)
                && pointer.is_none()
                && used == before
                && identifier(name)
                && library.exports.contains_key(*name),
            "missing, changed or ambiguous native retention"
        );
        pointer =
            Some((Slot { owner: owner.to_string(), declaration: path.to_string(), symbol: name.to_string() }, *loc));
    }
    ensure!(active(library) == pointer.is_some(), "startup hooks require one retained C pointer");
    Ok(pointer)
}

pub(super) fn bindings(
    library: &Library,
    facts: &str,
    before: bool,
) -> Result<(BTreeMap<String, Value>, Option<Slot>)> {
    let slot = pointer(library, facts, before)?.map(|(s, _)| s);
    let calls = facts.lines().filter(|s| !s.starts_with("pointer\t")).collect::<Vec<_>>().join("\n");
    let imported = declarations(library, &calls)?;
    if let Some(s) = &slot {
        ensure!(
            imported.get(&s.symbol).is_some_and(|d| d["path"] == s.declaration && d["safety"] == "unsafe"),
            "retained function differs from the foreign declaration"
        );
    }
    Ok((imported, slot))
}

fn find(items: &[Item], at: usize) -> Option<&syn::ItemStatic> {
    for item in items {
        match item {
            Item::Static(s) if s.ident.span().byte_range().start == at => return Some(s),
            Item::Mod(m) if m.content.is_some() => {
                if let Some(s) = find(&m.content.as_ref()?.1, at) {
                    return Some(s);
                }
            }
            _ => (),
        }
    }
    None
}

pub(super) fn prepare(
    library: &Library,
    source: &Path,
    facts: &str,
    tree: &syn::File,
    text: &mut String,
) -> Result<Value> {
    let (slot, site) = pointer(library, facts, true)?.context("missing native anchor")?;
    let (path, at) = crate::storage::at(source, site)?;
    ensure!(
        path == source.join("lib.rs") && fs::read_to_string(&path)? == *text,
        "retention needs unmodified library source"
    );
    let item = find(&tree.items, at).context("expected a top-level retained static")?;
    let [attr] = item.attrs.as_slice() else { bail!("unexpected retained pointer attributes") };
    ensure!(
        matches!(&attr.meta,syn::Meta::Path(p) if p.is_ident("used"))
            && matches!(item.vis, syn::Visibility::Inherited)
            && matches!(item.mutability, syn::StaticMutability::None)
            && matches!(&*item.ty,syn::Type::BareFn(f) if f.unsafety.is_some()&&f.variadic.is_none()&&f.lifetimes.is_none()&&
            f.abi.as_ref().and_then(|abi|abi.name.as_ref()).is_some_and(|s|s.value()=="C"))
            && matches!(&*item.expr,syn::Expr::Path(p) if p.qself.is_none()&&p.attrs.is_empty()),
        "expected a private immutable retained C function pointer"
    );
    let range = attr.span().byte_range();
    let marker = text.get(range.clone()).context("invalid retained marker range")?;
    let blanks =
        marker.bytes().map(|b| if matches!(b, b'\r' | b'\n') { char::from(b) } else { ' ' }).collect::<String>();
    text.replace_range(range.clone(), &blanks);
    Ok(json!({"rule":"native pointer retention","classification":"foreign","slot":slot,"attribute":range.start}))
}

pub(super) fn stage(stage: &Path, digest: &str, slot: &Slot, record: &mut Value) -> Result<String> {
    let label = format!("__bald_retained_{digest}");
    let symbol = &slot.symbol;
    ensure!(identifier(symbol) && identifier(&label), "invalid retained symbol");
    let source = format!(
        r#".section .data.rel.ro.{label},"awR",@progbits
.p2align 3
.type {label},@object
{label}:
.quad {symbol}
.size {label},.-{label}
.section .note.GNU-stack,"",@progbits
"#
    );
    let hash = digest_bytes(source.as_bytes());
    fs::write(stage.join("retained.s"), source)?;
    record["retention"] = json!({"slot":slot,"label":label,"sha256":hash,"relocation":"R_X86_64_64",
        "size":8,"alignment":8,"retained":true,"requires_review":true});
    Ok(format!(
        r#"genrule(
    name = "checked_retained_{digest}",
    srcs = ["retained.s"],
    outs = ["checked_{digest}.s"],
    cmd = "cp $(location retained.s) $@ && printf '%s\\n' '{hash}  $@' | sha256sum -c --quiet -",
)
cc_library(
    name = "retained_{digest}",
    srcs = [":checked_retained_{digest}"],
    deps = [":native_{digest}"],
    linkstatic = True,
    alwayslink = True,
)
"#
    ))
}
