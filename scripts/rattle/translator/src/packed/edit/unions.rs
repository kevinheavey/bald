//! Public C unions have no active-member tag. Preserve every byte (including
//! uninitialized bytes) on copies. A field read still requires unsafe code.
use super::*;
use std::fmt::Write;

// Rattle rejects union syntax even under a false cfg. The driver targets
// only x86-64. Mask this exact inactive guard and retain all coordinates.
pub(super) fn other_pointer_width(item: &syn::ItemUnion) -> bool {
    crate::graph::TARGET == "x86_64-unknown-linux-gnu"
        && item.attrs.iter().any(|attr| {
            attr.path().is_ident("cfg")
                && matches!(attr.parse_args::<syn::Meta>(), Ok(syn::Meta::NameValue(test))
            if test.path.is_ident("target_pointer_width")
            && matches!(&test.value, syn::Expr::Lit(syn::ExprLit{lit:syn::Lit::Str(width),..}) if width.value()=="32"))
        })
}

pub(super) fn carrier(name: &str) -> String {
    format!("{PREFIX}Payload_{name}")
}

pub(super) fn declaration(
    input: &str,
    item: &syn::ItemUnion,
    key: &str,
    records: &Registry,
    changes: &mut Changes,
) -> Result<()> {
    let name = item.ident.to_string();
    let record = &records[key];
    let size = record.size;
    let align = record.align;
    ensure!(
        matches!(item.vis, syn::Visibility::Public(_))
            && !name.starts_with("r#")
            && key.rsplit("::").next() == Some(&name)
            && item.generics.params.is_empty()
            && item.generics.where_clause.is_none()
            && item.fields.named.len() == record.fields.len()
            && size > 0
            && align.is_power_of_two(),
        "inconsistent C union declaration {key}"
    );
    let mut cfg = String::new();
    let mut derives = BTreeSet::new();
    let mut repr = None;
    for attr in &item.attrs {
        if attr.path().is_ident("repr") {
            ensure!(repr.is_none() && attr.parse_args::<syn::Ident>()? == "C", "expected plain C union {key}");
            repr = Some(attr.span().byte_range());
        } else if attr.path().is_ident("derive") {
            for id in
                attr.parse_args_with(syn::punctuated::Punctuated::<syn::Ident, syn::Token![,]>::parse_terminated)?
            {
                ensure!(derives.insert(id.to_string()), "duplicate C union derive");
            }
        } else if attr.path().is_ident("cfg") {
            cfg.push_str(input.get(attr.span().byte_range()).context("missing union guard")?);
        } else {
            ensure!(attr.path().is_ident("doc"), "unsupported C union attribute on {key}");
        }
    }
    ensure!(derives == BTreeSet::from(["Copy".into(), "Clone".into()]), "expected Copy and Clone on {key}");
    let mut members = Vec::new();
    let mut longest = 0;
    let mut strictest = 1;
    for f in &item.fields.named {
        let label = f.ident.as_ref().context("anonymous C union member")?.to_string();
        ensure!(
            matches!(f.vis, syn::Visibility::Public(_))
                && !label.starts_with("r#")
                && f.attrs.iter().all(|a| a.path().is_ident("doc")),
            "unsupported union member {key}.{label}"
        );
        let field = record.fields.get(&label).context("unexpected union member")?;
        ensure!(
            field.offset == 0 && field.bytes > 0 && field.align.is_power_of_two() && field.kind == FieldKind::Member,
            "invalid C union member layout {key}.{label}"
        );
        longest = longest.max(field.bytes);
        strictest = strictest.max(field.align);
        let ty = input.get(f.ty.span().byte_range()).context("missing C union member type")?;
        members.push((label, ty, field));
    }
    ensure!(
        strictest == align && longest.checked_next_multiple_of(align) == Some(size),
        "invalid C union size or alignment {key}"
    );

    let types = members.iter().map(|(_, ty, _)| format!("{ty},")).collect::<String>();
    let storage = format!(
        "{{ __bald_union_bytes: ::core::mem::MaybeUninit<[u8; {size}]>, __bald_union_types: ::core::marker::PhantomData<({types})> }}"
    );
    let mut out = format!("struct {name} {storage}\n{cfg} const _: () = {{\n");
    writeln!(out, "    ::core::assert!(::core::mem::size_of::<{name}>() == {size});")?;
    writeln!(out, "    ::core::assert!(::core::mem::align_of::<{name}>() == {align});")?;
    writeln!(out, "    ::core::assert!(::core::mem::offset_of!({name}, __bald_union_bytes) == 0);")?;
    for (_, ty, field) in &members {
        writeln!(out, "    ::core::assert!(::core::mem::size_of::<{ty}>() == {});", field.bytes)?;
        writeln!(out, "    ::core::assert!(::core::mem::align_of::<{ty}>() == {});", field.align)?;
    }
    writeln!(out, "}};\n{cfg} impl {name} {{")?;
    for (member, ty, _) in members {
        writeln!(
            out,
            r#"    #[doc(hidden)]
    #[inline(always)]
    pub const fn __bald_union_make_{member}(value: {ty}) -> Self {{
        let mut result = Self {{
            __bald_union_bytes: ::core::mem::MaybeUninit::uninit(),
            __bald_union_types: ::core::marker::PhantomData,
        }};
        // The layout assertions above cover the address, alignment and extent.
        // No reference to the member exists until after the write.
        unsafe {{ (*result.__bald_union_bytes.as_mut_ptr().cast::<::core::mem::MaybeUninit<{ty}>>()).write(value) }};
        result
    }}
    #[doc(hidden)]
    #[inline(always)]
    // Keep the dereference at the use site. Forming the pointer
    // requires no read of any member or its uninitialized siblings.
    pub const fn __bald_union_ptr_{member}(&self) -> *const {ty} {{
        self.__bald_union_bytes.as_ptr().cast::<{ty}>()
    }}"#
        )?;
    }
    if records.values().any(|r| r.fields.values().any(|f| matches!(&f.kind, FieldKind::Payload(k) if k == key))) {
        let packed = carrier(&name);
        // No pointer cast or typed reference to an under-aligned value.
        // The marker preserves the Send/Sync restrictions of the union.
        writeln!(
            out,
            r#"    #[doc(hidden)]
    #[inline(always)]
    pub const fn __bald_union_store(self) -> {packed} {{
        {packed} {{ __bald_union_bytes: self.__bald_union_bytes, __bald_union_types: ::core::marker::PhantomData }}
    }}
}}
{cfg}
#[doc(hidden)]
#[allow(non_camel_case_types)]
#[repr(C)]
#[derive(Clone,Copy)]
pub struct {packed} {{
    __bald_union_bytes: ::core::mem::MaybeUninit<[u8; {size}]>,
    __bald_union_types: ::core::marker::PhantomData<{name}>,
}}
{cfg} const _: () = {{
    ::core::assert!(::core::mem::size_of::<{packed}>() == {size});
    ::core::assert!(::core::mem::align_of::<{packed}>() == 1);
    ::core::assert!(::core::mem::offset_of!({packed}, __bald_union_bytes) == 0);
}};
{cfg} impl {packed} {{
    #[doc(hidden)]
    #[inline(always)]
    pub const fn __bald_union_load(self) -> {name} {{
        {name} {{ __bald_union_bytes: self.__bald_union_bytes, __bald_union_types: ::core::marker::PhantomData }}
    }}"#
        )?;
    }
    out.push('}');
    changes.replace(repr.context("missing C union representation")?, format!("#[repr(C,align({align}))]"))?;
    changes.replace(
        item.union_token.span.byte_range().start..item.fields.brace_token.span.close().byte_range().end,
        out,
    )?;
    Ok(())
}

pub(super) fn operation(code: &str, access: &Access, changes: &mut Changes) -> Result<()> {
    let name = &access.field;
    let offset = access.start;
    if matches!(access.op.as_str(), "read" | "part") {
        let syn::Expr::Field(expr) = syn::parse_str(code)? else { bail!("expected a direct C union read") };
        ensure!(
            expr.attrs.is_empty()
                && matches!(&expr.member, syn::Member::Named(id) if id == name)
                && expr.member.span().byte_range().end == code.len(),
            "unexpected union read"
        );
        let start = offset + expr.member.span().byte_range().start;
        // Project from the pointed-to place without copying the
        // enclosing struct. For a.b.c we emit (*a.ptr_b()).c.
        let (prefix, suffix) = if access.op == "part" { ("(*", "())") } else { ("*", "()") };
        changes.deref.entry(offset).or_default().insert_str(0, prefix);
        changes.replace(start..access.end, format!("__bald_union_ptr_{name}{suffix}"))?;
    } else {
        let expr = syn::parse_str::<syn::ExprStruct>(code)?;
        let field = expr.fields.first().context("missing union initializer")?;
        ensure!(
            expr.attrs.is_empty()
                && expr.qself.is_none()
                && expr.fields.len() == 1
                && expr.dot2_token.is_none()
                && field.attrs.is_empty()
                && access.op == "make"
                && matches!(&field.member, syn::Member::Named(id) if id == name),
            "expected a plain C union initializer"
        );
        let value = field.expr.span().byte_range();
        let path_end = expr.path.span().byte_range().end;
        for part in [&code[path_end..value.start], &code[value.end..]] {
            ensure!(!part.contains("/*") && !part.contains("//"), "comments in union initializer");
        }
        // Leave the value in place so nested field rewrites still apply.
        changes.replace(offset + path_end..offset + value.start, format!("::__bald_union_make_{name}("))?;
        changes.replace(offset + value.end..access.end, ")".into())?;
    }
    Ok(())
}
