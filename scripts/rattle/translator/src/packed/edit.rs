use super::*;
use crate::reports::digest_bytes;
use std::ops::Range;
use syn::{ItemStruct, spanned::Spanned, visit::Visit};

mod unions;

const PREFIX: &str = "__BaldWire";
const LOAD: &str = "__bald_load_integer";

fn wire(ty: &str, pack: usize) -> String {
    let base = format!("{PREFIX}{}", ty.to_ascii_uppercase());
    if pack == 1 { base } else { format!("{base}Align{pack}") }
}

fn wrapper(ty: &str, bytes: usize, pack: usize, library: &str) -> String {
    let name = wire(ty, pack);
    let repr = if pack == 1 { "transparent".to_string() } else { format!("C, align({pack})") };
    format!(
        r#"
#[doc(hidden)]
#[repr({repr})]
#[derive(Clone,Copy,PartialEq,Eq,Default)]
pub struct {name}([u8; {bytes}]);
impl {name} {{
    #[inline(always)]
    pub const fn {LOAD}(self) -> {ty} {{ {ty}::from_ne_bytes(self.0) }}
    #[inline(always)]
    pub const fn __bald_store_integer(x: {ty}) -> Self {{ Self(x.to_ne_bytes()) }}
}}
impl ::{library}::fmt::Debug for {name} {{
    fn fmt(&self, f: &mut ::{library}::fmt::Formatter<'_>) -> ::{library}::fmt::Result {{
        ::{library}::fmt::Debug::fmt(&self.{LOAD}(), f)
    }}
}}
"#
    )
}

#[derive(Default)]
struct Items<'a> {
    records: BTreeMap<usize, &'a ItemStruct>,
    unions: BTreeMap<usize, &'a syn::ItemUnion>,
}

impl<'a> Visit<'a> for Items<'a> {
    fn visit_item_struct(&mut self, item: &'a ItemStruct) {
        self.records.insert(item.ident.span().byte_range().start, item);
    }

    fn visit_item_union(&mut self, item: &'a syn::ItemUnion) {
        self.unions.insert(item.ident.span().byte_range().start, item);
    }
}

#[derive(Default)]
struct Changes {
    replace: BTreeMap<usize, (usize, String)>,
    insert: BTreeMap<usize, (String, String)>,
    deref: BTreeMap<usize, String>,
}

impl Changes {
    fn replace(&mut self, r: Range<usize>, new: String) -> Result<()> {
        ensure!(r.start < r.end && self.replace.insert(r.start, (r.end, new)).is_none(), "overlapping record changes");
        Ok(())
    }

    fn apply(mut self, mut text: String) -> Result<String> {
        let mut changes = self.replace;
        // A read may be the entire input to a packed store. Keep all
        // dereferences inside the constructor in that case.
        for (at, prefix) in self.deref {
            self.insert.entry(at).or_default().1.push_str(&prefix);
        }
        for (at, (a, b)) in self.insert {
            let entry = changes.entry(at).or_insert_with(|| (at, String::new()));
            entry.1.insert_str(0, &(a + &b));
        }
        let mut limit = text.len();
        for (start, (end, new)) in changes.into_iter().rev() {
            ensure!(end <= limit && text.get(start..end).is_some(), "invalid or overlapping record changes");
            text.replace_range(start..end, &new);
            limit = start;
        }
        Ok(text)
    }
}

fn declaration(
    input: &str,
    s: &ItemStruct,
    key: &str,
    plan: &Plan,
    types: &mut BTreeMap<(String, usize), usize>,
    changes: &mut Changes,
) -> Result<()> {
    let name = &s.ident;
    let records = &plan.records;
    let record = &records[key];
    let Representation::Packed(pack) = record.representation else { bail!("expected a packed record") };
    ensure!(
        key.rsplit("::").next().is_some_and(|n| name == n) && s.generics.params.is_empty(),
        "record identity differs at {name}"
    );
    let syn::Fields::Named(fields) = &s.fields else { bail!("packed records require named fields") };
    ensure!(
        fields.named.len() == record.fields.len() && record.size > 0,
        "packed source differs from layout of {name}"
    );
    let mut repr = None;
    for attr in &s.attrs {
        if attr.path().is_ident("repr") {
            ensure!(repr.is_none(), "multiple representations on {name}");
            let kinds =
                attr.parse_args_with(syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated)?;
            let mut packing = None;
            for k in &kinds {
                match k {
                    syn::Meta::Path(path) if path.is_ident("C") => (),
                    syn::Meta::Path(path) if path.is_ident("packed") => packing = Some(1),
                    syn::Meta::List(list) if list.path.is_ident("packed") => {
                        packing = Some(list.parse_args::<syn::LitInt>()?.base10_parse::<usize>()?);
                    }
                    _ => bail!("unexpected packing on {name}"),
                }
            }
            let rust = plan.rust_layout.contains(key);
            ensure!(
                kinds.len() == if rust { 1 } else { 2 }
                    && kinds.iter().any(|k| matches!(k,syn::Meta::Path(p) if p.is_ident("C"))) != rust
                    && packing == Some(pack)
                    && matches!(pack, 1 | 2 | 4),
                "expected matching packing on {name}"
            );
            repr = Some(attr.span().byte_range());
        }
    }
    changes.replace(repr.context("expected an explicit packed representation")?, "#[repr(C)]".into())?;
    let mut checks = format!(
        " const _: () = {{ assert!(::core::mem::size_of::<{name}>() == {}); assert!(::core::mem::align_of::<{name}>() == {});",
        record.size, record.align
    );
    let mut pos = 0usize;
    let mut alignment = 1;
    for fld in &fields.named {
        let label = fld.ident.as_ref().context("packed field has no name")?;
        let desc = record.fields.get(&label.to_string()).context("unknown packed field")?;
        ensure!(
            desc.align.is_power_of_two() && desc.wrapped() == (desc.align > pack),
            "inconsistent packing at {name}.{label}"
        );
        let stored = desc.align.min(pack);
        alignment = alignment.max(stored);
        ensure!(pos.checked_next_multiple_of(stored) == Some(desc.offset), "unexpected padding before {name}.{label}");
        pos = desc.offset.checked_add(desc.bytes).context("packed size overflow")?;
        checks.push_str(&format!(" assert!(::core::mem::offset_of!({name}, {label}) == {});", desc.offset));
        let range = fld.ty.span().byte_range();
        let kind = match &desc.kind {
            FieldKind::Plain => continue,
            FieldKind::Payload(owner) => {
                let union = records.get(owner).context("unknown packed union payload")?;
                let (module, payload) = owner.rsplit_once("::").context("unqualified payload")?;
                ensure!(
                    pack == 1
                        && union.representation == Representation::Union
                        && union.size == desc.bytes
                        && union.align == desc.align
                        && key.rsplit_once("::").map(|(m, _)| m) == Some(module)
                        && matches!(&fld.ty, syn::Type::Path(p) if p.qself.is_none() && p.path.is_ident(payload)),
                    "expected a same-module packed union type"
                );
                changes.replace(range, unions::carrier(payload))?;
                continue;
            }
            FieldKind::Member => bail!("unexpected union member in {name}"),
            FieldKind::Nominal(id) => {
                let width = id.width()?;
                ensure!(
                    pack == 1
                        && desc.bytes == width
                        && desc.align == width
                        && matches!(&fld.ty,syn::Type::Path(p) if p.qself.is_none()),
                    "unsupported packed ID type"
                );
                let ty = input.get(range.clone()).context("invalid ID field location")?;
                checks.push_str(&format!(
                    " assert!(::core::mem::size_of::<{ty}>() == {width}); assert!(::core::mem::align_of::<{ty}>() == {width});"
                ));
                changes.replace(range, id.path("crate")?)?;
                continue;
            }
            FieldKind::Integer(ty) => ty,
        };
        let width = match kind.as_str() {
            "i16" | "u16" => 2,
            "i32" | "u32" => 4,
            "i64" | "u64" => 8,
            kind => bail!("unsupported packed integer {kind}"),
        };
        // Retain the original (possibly aliased) type in the checks.
        // rustc supplied both the normalized primitive and its layout.
        ensure!(
            desc.bytes == width
                && desc.align == width
                && matches!(&fld.ty, syn::Type::Path(p) if p.qself.is_none() && p.path.segments.iter().all(|s| s.arguments.is_empty())),
            "expected a direct packed integer type"
        );
        let ty = input.get(range.clone()).context("missing packed field type")?;
        checks.push_str(&format!(
            " assert!(::core::mem::size_of::<{ty}>() == {width}); assert!(::core::mem::align_of::<{ty}>() == {width});"
        ));
        types.insert((kind.clone(), pack), desc.bytes);
        changes.replace(range, format!("crate::{}", wire(kind, pack)))?;
    }
    ensure!(
        alignment == record.align && pos.checked_next_multiple_of(alignment) == Some(record.size),
        "unexpected alignment or trailing padding in {name}"
    );
    checks.push_str(" };");
    let end = fields.brace_token.span.close().byte_range().end;
    changes.insert.entry(end).or_default().0.push_str(&checks);
    Ok(())
}

fn compound(code: &str, access: &Access, constructor: &str, changes: &mut Changes) -> Result<()> {
    let syn::Expr::Binary(expr) = syn::parse_str(code)? else { bail!("expected a direct packed assignment") };
    let syn::Expr::Field(left) = &*expr.left else { bail!("expected a packed field place") };
    let indexed = access.op == "indexed";
    let local = if indexed {
        let syn::Expr::Index(index) = &*left.base else { bail!("expected a packed index") };
        ensure!(index.attrs.is_empty(), "attributes on packed index");
        &index.expr
    } else {
        &left.base
    };
    ensure!(
        expr.attrs.is_empty()
            && left.attrs.is_empty()
            && matches!(&left.member, syn::Member::Named(id) if id==&access.field)
            && matches!(&**local,syn::Expr::Path(path) if path.attrs.is_empty() && path.path.get_ident().is_some()),
        "expected a simple local packed field place"
    );
    let range = expr.op.span().byte_range();
    let op = code.get(range.clone()).and_then(|s| s.strip_suffix('=')).context("invalid packed assignment")?;
    ensure!(matches!(op, "+" | "-" | "*" | "/" | "%" | "&" | "|" | "^" | "<<" | ">>"), "unknown packed assignment");
    let place = code.get(left.span().byte_range()).context("invalid packed place")?;
    if indexed {
        // Borrow the naturally aligned wire field after evaluating the RHS.
        // Move the entire index once, preserving bounds checks, side effects
        // and the old value if the integer operation fails. Nested edits of
        // the moved tokens are caught by Changes::apply.
        changes.replace(access.start..access.start + range.end, "match (".into())?;
        changes.insert.entry(access.end).or_default().0.push_str(&format!(
            ", &mut {place}) {{ (__bald_rhs, __bald_place) => *__bald_place = {constructor}(__bald_place.{LOAD}() {op} __bald_rhs) }}"
        ));
        return Ok(());
    }
    // Keep the original RHS tokens in situ, including any nested packed
    // reads. Tuple evaluation is left-to-right. Only the final store can
    // change the field, even when a checked arithmetic operation panics.
    changes.replace(access.start + range.start..access.start + range.end, format!("= {constructor}(match ("))?;
    changes
        .insert
        .entry(access.end)
        .or_default()
        .0
        .push_str(&format!(", {place}.{LOAD}()) {{ (__bald_rhs, __bald_old) => __bald_old {op} __bald_rhs }})"));
    Ok(())
}

fn operations(
    input: &str,
    file: &Path,
    id: &str,
    direct: &BTreeSet<String>,
    plan: &Plan,
    changes: &mut Changes,
) -> Result<usize> {
    let mut count = 0;
    let mut bindings = BTreeSet::new();
    for a in plan.accesses.iter().filter(|a| a.file == file) {
        let code = input.get(a.start..a.end).context("invalid packed expression coordinates")?;
        let read = a.op == "read";
        let site = site_kind(&a.op);
        let span = (format!("{}:{}", file.display(), a.start), format!("{}:{}", file.display(), a.end), site);
        ensure!(!plan.unchanged.contains(&span), "packed and ordinary field share an expression {code}");
        ensure!(bindings.insert((a.start, a.end, site)), "ambiguous packed expression {code}");
        count += 1;
        let record = &plan.records[&a.owner];
        let kind = &record.fields[&a.field].kind;
        if *kind == FieldKind::Member {
            unions::operation(code, a, changes)?;
            continue;
        }
        if read {
            // A read may also be the entire input to a store. Decode
            // before closing the outer constructor at that same byte.
            let method = if matches!(kind, FieldKind::Payload(_)) { "__bald_union_load" } else { LOAD };
            changes.insert.entry(a.end).or_default().0.insert_str(0, &format!(".{method}()"));
            continue;
        }
        let provider = a.owner.split_once("::").context("unqualified packed type")?.0;
        let module = if provider == id {
            "crate".to_owned()
        } else {
            ensure!(direct.contains(provider), "initializing a packed field through an indirect dependency");
            format!("::{provider}")
        };
        let short = if a.op == "short" {
            ensure!(code == a.field, "invalid packed shorthand");
            format!("{}: ", a.field)
        } else {
            String::new()
        };
        let constructor = match (&record.representation, kind) {
            (Representation::Packed(pack), FieldKind::Integer(ty)) => {
                format!("{module}::{}::__bald_store_integer", wire(ty, *pack))
            }
            (Representation::Packed(1), FieldKind::Nominal(id)) if module == "crate" => {
                format!("{}::__bald_store_integer", id.path("crate")?)
            }
            (Representation::Packed(1), FieldKind::Payload(owner)) => {
                let (_, full) = owner.split_once("::").context("unqualified payload path")?;
                format!("{module}::{full}::__bald_union_store")
            }
            _ => bail!("invalid packed constructor"),
        };
        if matches!(a.op.as_str(), "compound" | "indexed") {
            compound(code, a, &constructor, changes)?;
            continue;
        }
        let open = &mut changes.insert.entry(a.start).or_default().1;
        ensure!(open.is_empty(), "nested packed constructors start at the same byte");
        *open = format!("{short} {constructor}(");
        changes.insert.entry(a.end).or_default().0.push(')');
    }
    Ok(count)
}

pub(super) fn rewrite(
    src: &Path,
    entry: &str,
    id: &str,
    direct: &BTreeSet<String>,
    plan: &Plan,
    dialect: Option<&mut String>,
) -> Result<Vec<Value>> {
    let mut files = vec![];
    crate::specialize::files(src, &mut files)?;
    files.sort();
    let mut outputs = BTreeMap::new();
    let mut types = BTreeMap::new();
    let mut helpers = nominal::helpers(plan)?;
    let mut found = 0;
    let mut sites = 0;
    for file in files {
        let text = fs::read_to_string(&file)?;
        ensure!(
            !text.contains(PREFIX)
                && !text.contains(LOAD)
                && !text.contains("__bald_store_integer")
                && !text.contains("__bald_union_"),
            "packed helper name collision"
        );
        let mut changes = Changes::default();
        let mut inactive = Vec::new();
        let decls = plan.declarations.iter().filter(|((f, _), _)| *f == file).collect::<Vec<_>>();
        if !decls.is_empty() {
            let syntax = syn::parse_file(&text)?;
            let mut items = Items::default();
            items.visit_file(&syntax);
            for (&byte, item) in &items.unions {
                if unions::other_pointer_width(item) {
                    ensure!(!plan.declarations.contains_key(&(file.clone(), byte)), "active 32-bit union");
                    let span = item.span().byte_range();
                    let original = text.get(span.clone()).context("invalid disabled union span")?;
                    let masked =
                        original.bytes().map(|c| if c.is_ascii_whitespace() { char::from(c) } else { ' ' }).collect();
                    inactive.push(
                        json!({"name":item.ident.to_string(),"offset":byte,"sha256":digest_bytes(original.as_bytes())}),
                    );
                    changes.replace(span, masked)?;
                }
            }
            for ((_, byte), key) in decls {
                if plan.records[key].representation == Representation::Union {
                    let item = items.unions.get(byte).context("union definition must be explicit")?;
                    unions::declaration(&text, item, key, &plan.records, &mut changes)?;
                } else {
                    let item = items.records.get(byte).context("packed definition must be explicit")?;
                    declaration(&text, item, key, plan, &mut types, &mut changes)?;
                }
                found += 1;
            }
        }
        let accesses = operations(&text, &file, id, direct, plan, &mut changes)?;
        sites += accesses;
        if !changes.replace.is_empty() || accesses > 0 || file == src.join(entry) || helpers.contains_key(&file) {
            let mut edited = changes.apply(text.clone())?;
            if let Some(s) = helpers.remove(&file) {
                edited.push_str(&s);
            }
            outputs.insert(file, (text, edited, accesses, inactive));
        }
    }
    ensure!(found == plan.declarations.len() && sites == plan.accesses.len(), "incomplete packed rewrite");
    ensure!(helpers.is_empty(), "missing nominal integer module");
    let entry = outputs.get_mut(&src.join(entry)).context("missing packed crate root")?;
    // The .rs compatibility prelude exposes core::fmt. An explicitly
    // selected Rust dialect in a .rt root uses the std re-export instead.
    // Assemble both from the same rewritten source and wrapper inventory.
    if let Some(code) = dialect {
        code.clone_from(&entry.1);
        for ((ty, pack), width) in &types {
            code.push_str(&wrapper(ty, *width, *pack, "std"));
        }
    }
    for ((ty, pack), width) in types {
        entry.1.push_str(&wrapper(&ty, width, pack, "core"));
    }
    let mut result = vec![];
    for (file, (old, new, accesses, inactive)) in outputs {
        if old == new {
            continue;
        }
        let mut operations = BTreeMap::<_, usize>::new();
        for a in plan.accesses.iter().filter(|a| a.file == file) {
            let operation = match &plan.records[&a.owner].fields[&a.field].kind {
                FieldKind::Member => match a.op.as_str() {
                    "read" => "union_read",
                    "part" => "union_projection",
                    "make" => "union_initializer",
                    _ => bail!("unknown union operation"),
                },
                FieldKind::Payload(_) if a.op == "read" => "payload_load",
                FieldKind::Payload(_) => "payload_store",
                FieldKind::Integer(_) => a.op.as_str(),
                FieldKind::Nominal(_) if a.op == "read" => "id_load",
                FieldKind::Nominal(_) => "id_store",
                FieldKind::Plain => bail!("unexpected plain record operation"),
            };
            *operations.entry(operation).or_default() += 1;
        }
        ensure!(operations.values().sum::<usize>() == accesses, "incomplete record operation inventory");
        result.push(json!({"file":file.strip_prefix(src)?,"accesses":accesses,"operations":operations,"inactive_32bit_unions":inactive,
            "before":digest_bytes(old.as_bytes()),"after":digest_bytes(new.as_bytes())}));
        fs::write(file, new)?;
    }
    Ok(result)
}
