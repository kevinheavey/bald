//! Match layout without changing field evaluation order in derived traits.
use super::*;
use inventory::Shape;

fn parameter(item: &syn::ItemStruct, layout: &Shape) -> Result<Option<String>> {
    ensure!(item.generics.where_clause.is_none(), "bounded record in union layout");
    let mut generics = item.generics.params.iter();
    match (generics.next(), generics.next()) {
        (None, None) => Ok(None),
        (Some(syn::GenericParam::Type(t)), None)
            if layout.private && t.attrs.is_empty() && t.bounds.is_empty() && t.default.is_none() =>
        {
            Ok(Some(t.ident.to_string()))
        }
        _ => bail!("unsupported generic record in union layout {}", layout.identity),
    }
}

fn field_names(item: &syn::ItemStruct, layout: &Shape) -> Result<Vec<String>> {
    let mut names = vec![];
    for (i, field) in item.fields.iter().enumerate() {
        let name = field.ident.as_ref().map_or_else(|| i.to_string(), ToString::to_string);
        let member = layout.fields.get(&name).context("inactive or unobserved record field")?;
        ensure!(
            member.location.file == layout.location.file
                && !name.starts_with("r#")
                && field.ident.as_ref().is_none_or(|ident| ident.span().byte_range().start == member.location.byte)
                && field.attrs.iter().all(|a| a.path().is_ident("doc")),
            "indirect union layout field {name}"
        );
        names.push(name);
    }
    ensure!(names.len() == layout.fields.len(), "missing record fields");
    Ok(names)
}

fn order<'s>(names: &'s [String], layout: &Shape) -> Result<Vec<&'s str>> {
    let mut order = names.iter().map(String::as_str).collect::<Vec<_>>();
    order.sort_by_key(|n| layout.fields[*n].offset);
    let mut cursor = 0u64;
    for field in &order {
        let f = &layout.fields[*field];
        let start = cursor.checked_add(f.align - 1).context("field alignment overflow")? & !(f.align - 1);
        ensure!(f.size > 0 && start == f.offset, "unsupported record layout {}.{field}", layout.identity);
        cursor = f.offset + f.size;
    }
    Ok(order)
}

fn traits(
    extra: &mut String,
    name: &str,
    names: &[String],
    traits: &BTreeSet<String>,
    param: Option<&str>,
) -> Result<()> {
    let generic = param.map_or(String::new(), |p| format!("<{p}>"));
    let bound = |tr: &str| param.map_or(String::new(), |p| format!("<{p}: ::core::{tr}>"));
    if traits.contains("Clone") {
        writeln!(
            extra,
            "\n#[automatically_derived]\nimpl{} ::core::clone::Clone for {name}{generic} {{",
            bound("clone::Clone")
        )?;
        writeln!(extra, "    #[inline]\n    fn clone(&self) -> Self {{")?;
        // The built-in derive uses a bitwise copy for monomorphic Copy
        // types and clones in declaration order in the general case.
        if traits.contains("Copy") && param.is_none() {
            writeln!(extra, "        *self")?;
        } else {
            writeln!(extra, "        Self {{")?;
            for field in names {
                writeln!(extra, "            {field}: ::core::clone::Clone::clone(&self.{field}),")?;
            }
            writeln!(extra, "        }}")?;
        }
        writeln!(extra, "    }}\n}}")?;
    }
    if traits.contains("Debug") {
        writeln!(
            extra,
            "\n#[automatically_derived]\nimpl{} ::core::fmt::Debug for {name}{generic} {{",
            bound("fmt::Debug")
        )?;
        writeln!(extra, "    fn fmt(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {{")?;
        writeln!(extra, "        f.debug_struct(\"{name}\")")?;
        for field in names {
            writeln!(extra, "            .field(\"{field}\", &self.{field})")?;
        }
        writeln!(extra, "            .finish()\n    }}\n}}")?;
    }
    Ok(())
}

pub(super) fn member_checks(
    extra: &mut String,
    ty: &str,
    m: &inventory::Member,
    data: &Inventory,
    calls: &mut BTreeSet<String>,
) -> Result<()> {
    writeln!(extra, "    ::core::assert!(::core::mem::size_of::<{ty}>() == {});", m.size)?;
    writeln!(extra, "    ::core::assert!(::core::mem::align_of::<{ty}>() == {});", m.align)?;
    if let Some(child) = data.shapes.get(&m.child)
        && child.generic
    {
        write!(extra, "    <{ty}>::__ov_layout({}, {}", child.size, child.align)?;
        for member in child.fields.values() {
            write!(extra, ", {}", member.offset)?;
        }
        writeln!(extra, ");")?;
        calls.insert(m.child.clone());
    }
    Ok(())
}

fn checks(
    ctx: &mut Edits<'_>,
    item: &syn::ItemStruct,
    layout: &Shape,
    param: Option<&str>,
    data: &Inventory,
) -> Result<()> {
    let name = item.ident.to_string();
    let mut extra = String::new();
    if let Some(t) = param {
        write!(extra, "\nimpl<{t}> {name}<{t}> {{\n    pub(crate) const fn __ov_layout(s: usize, a: usize")?;
        for i in 0..layout.fields.len() {
            write!(extra, ", p{i}: usize")?;
        }
        writeln!(extra, ") {{")?;
        writeln!(extra, "        ::core::assert!(::core::mem::size_of::<Self>() == s);")?;
        writeln!(extra, "        ::core::assert!(::core::mem::align_of::<Self>() == a);")?;
        for (i, field) in layout.fields.keys().enumerate() {
            writeln!(extra, "        ::core::assert!(::core::mem::offset_of!(Self, {field}) == p{i});")?;
        }
        writeln!(extra, "    }}\n}}")?;
    } else {
        writeln!(extra, "\nconst _: () = {{")?;
        writeln!(extra, "    ::core::assert!(::core::mem::size_of::<{name}>() == {});", layout.size)?;
        writeln!(extra, "    ::core::assert!(::core::mem::align_of::<{name}>() == {});", layout.align)?;
        for (i, field) in item.fields.iter().enumerate() {
            let id = field.ident.as_ref().map_or_else(|| i.to_string(), ToString::to_string);
            let m = &layout.fields[&id];
            writeln!(extra, "    ::core::assert!(::core::mem::offset_of!({name}, {id}) == {});", m.offset)?;
            let ty = ctx.source(field.ty.span())?;
            member_checks(&mut extra, &ty, m, data, ctx.calls)?;
        }
        writeln!(extra, "}};")?;
    }
    ctx.extra.push_str(&extra);
    Ok(())
}

pub(super) fn lower(ctx: &mut Edits<'_>, item: &syn::ItemStruct, instances: &[&Shape], data: &Inventory) -> Result<()> {
    let first = instances[0];
    let param = parameter(item, first)?;
    let names = field_names(item, first)?;
    let ordered = order(&names, first)?;
    for shape in instances.iter().skip(1) {
        ensure!(
            field_names(item, shape)? == names && order(&names, shape)? == ordered,
            "different field order for concrete instances of {}",
            first.identity
        );
    }
    checks(ctx, item, first, param.as_deref(), data)?;
    if names == ordered {
        return Ok(());
    }
    ensure!(
        matches!(item.fields, syn::Fields::Named(_))
            && item.fields.iter().all(|f| matches!(f.vis, syn::Visibility::Inherited)),
        "reordering requires private named fields in {}",
        first.identity
    );
    let builtins = derives(&item.attrs)?;
    ensure!(
        builtins.iter().all(|name| matches!(name.as_str(), "Copy" | "Clone" | "Debug")),
        "order-sensitive derive on {}",
        first.identity
    );
    let mut attributes = "#[repr(C)]".to_string();
    if builtins.contains("Copy") {
        attributes.push_str("\n#[derive(Copy)]");
    }
    let derive = item.attrs.iter().find(|a| a.path().is_ident("derive"));
    let at = item.vis.span().byte_range().start;
    let start =
        if matches!(item.vis, syn::Visibility::Inherited) { item.struct_token.span.byte_range().start } else { at };
    let span = if let Some(a) = derive {
        a.span().byte_range()
    } else {
        attributes.push('\n');
        start..start
    };
    ctx.changes.push((span, attributes));
    let mut declarations = BTreeMap::new();
    for (field, name) in item.fields.iter().zip(&names) {
        declarations.insert(name.as_str(), ctx.source(field.span())?);
    }
    for (slot, source) in item.fields.iter().zip(&ordered) {
        ctx.changes.push((slot.span().byte_range(), declarations[source].clone()));
    }
    traits(&mut ctx.extra, &item.ident.to_string(), &names, &builtins, param.as_deref())?;
    ctx.ordered
        .push(json!({"record":first.identity,"declaration":names,"layout":ordered,"preserved_derives":builtins}));
    Ok(())
}
