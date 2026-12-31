//! Aligned, uninitialized storage. Initialization writes only one field
//! and the original unsafe call sites remain responsible for selecting it.
use super::*;
use inventory::{Operation, Shape};

fn plain_place(e: &syn::Expr) -> bool {
    match e {
        syn::Expr::Path(p) => p.attrs.is_empty() && p.qself.is_none() && p.path.get_ident().is_some(),
        syn::Expr::Field(f) => f.attrs.is_empty() && plain_place(&f.base),
        _ => false,
    }
}

pub(super) fn use_site(text: &str, name: &str, op: &Operation) -> Result<String> {
    let range = op.location.byte..op.end;
    let code = text.get(range).context("invalid union source")?;
    ensure!(!code.contains("/*") && !code.contains("//"), "comments inside union use");
    let member = &op.member;
    if op.make {
        let init = syn::parse_str::<syn::ExprStruct>(code)?;
        let field = init.fields.first().context("missing initialized field")?;
        ensure!(
            init.attrs.is_empty()
                && init.qself.is_none()
                && init.path.is_ident(name)
                && init.fields.len() == 1
                && init.dot2_token.is_none()
                && field.attrs.is_empty()
                && matches!(&field.member,syn::Member::Named(id) if id == member.as_str()),
            "expected direct union construction of {name}.{member}"
        );
        let value = code.get(field.expr.span().byte_range()).context("invalid union initializer")?;
        Ok(format!("{name}::__ov_make_{member}({value})"))
    } else {
        let view = syn::parse_str::<syn::ExprField>(code)?;
        ensure!(
            view.attrs.is_empty()
                && plain_place(&view.base)
                && matches!(&view.member,syn::Member::Named(id) if id == member.as_str()),
            "expected a shared read from a named place for {name}.{member}"
        );
        let place = code.get(view.base.span().byte_range()).context("invalid union place")?;
        Ok(format!("(*{name}::__ov_read_{member}(&{place}))"))
    }
}

pub(super) fn lower(ctx: &mut Edits<'_>, item: &syn::ItemUnion, layout: &Shape, data: &Inventory) -> Result<()> {
    let name = item.ident.to_string();
    let derives = derives(&item.attrs)?;
    ensure!(
        matches!(item.vis, syn::Visibility::Inherited)
            && item.generics.params.is_empty()
            && item.generics.where_clause.is_none()
            && derives == BTreeSet::from(["Clone".to_owned(), "Copy".into()]),
        "expected a private, non-generic Copy and Clone union {name}"
    );
    let mut arms = Vec::new();
    for field in &item.fields.named {
        let ident = field.ident.as_ref().context("expected named union field")?;
        let member = ident.to_string();
        ensure!(
            matches!(field.vis, syn::Visibility::Inherited)
                && field.attrs.iter().all(|attr| attr.path().is_ident("cfg") || attr.path().is_ident("doc"))
                && !member.starts_with("r#"),
            "unsupported union field declaration {name}.{member}"
        );
        let Some(info) = layout.fields.get(&member) else {
            ensure!(field.attrs.iter().any(|a| a.path().is_ident("cfg")), "unresolved field {name}.{member}");
            continue;
        };
        ensure!(
            info.location.byte == ident.span().byte_range().start && info.location.file == layout.location.file,
            "indirect union field {name}.{member}"
        );
        let ty = ctx.source(field.ty.span())?;
        arms.push((member, ty));
    }
    ensure!(arms.len() == layout.fields.len() && !arms.is_empty(), "missing union field evidence for {name}");
    let size = layout.size;
    let alignment = layout.align;
    let types = arms.iter().map(|(_, ty)| format!("{ty},")).collect::<String>();
    let decl = format!(
        "#[repr(C, align({alignment}))]\n#[derive(Copy)]\nstruct {name} {{\n    __ov_bytes: ::core::mem::MaybeUninit<[u8; {size}]>,\n    __ov_types: ::core::marker::PhantomData<({types})>,\n}}"
    );
    let attr = item.attrs.iter().find(|a| a.path().is_ident("derive")).context("missing derives")?;
    ensure!(item.attrs.last().is_some_and(|a| a.path().is_ident("derive")), "unexpected attributes on {name}");
    let range = attr.span().byte_range().start..item.fields.brace_token.span.close().byte_range().end;
    ctx.changes.push((range, decl));
    let extra = &mut ctx.extra;
    writeln!(
        extra,
        "\n#[automatically_derived]\nimpl ::core::clone::Clone for {name} {{\n    #[inline]\n    fn clone(&self) -> Self {{ *self }}\n}}"
    )?;
    writeln!(extra, "const _: () = {{")?;
    writeln!(extra, "    ::core::assert!(::core::mem::size_of::<{name}>() == {size});")?;
    writeln!(extra, "    ::core::assert!(::core::mem::align_of::<{name}>() == {alignment});")?;
    writeln!(extra, "    ::core::assert!(::core::mem::offset_of!({name}, __ov_bytes) == 0);")?;
    for (member, ty) in &arms {
        let field = &layout.fields[member];
        records::member_checks(extra, ty, field, data, ctx.calls)?;
    }
    writeln!(extra, "}};\nimpl {name} {{")?;
    for (member, ty) in arms {
        let used =
            |make| data.operations.iter().any(|o| o.record == layout.identity && o.member == member && o.make == make);
        if used(true) {
            writeln!(
                extra,
                r#"    #[inline(always)]
    fn __ov_make_{member}(value: {ty}) -> Self {{
        let mut storage = Self {{
            __ov_bytes: ::core::mem::MaybeUninit::uninit(),
            __ov_types: ::core::marker::PhantomData,
        }};
        // The size and alignment checks above cover each typed write.
        unsafe {{ storage.__ov_bytes.as_mut_ptr().cast::<{ty}>().write(value) }};
        storage
    }}"#
            )?;
        }
        if used(false) {
            writeln!(
                extra,
                r#"    // SAFETY: the caller must select an initialized field of this type.
    #[inline(always)]
    unsafe fn __ov_read_{member}(&self) -> &{ty} {{
        unsafe {{ &*self.__ov_bytes.as_ptr().cast::<{ty}>() }}
    }}"#
            )?;
        }
    }
    writeln!(extra, "}}")?;
    Ok(())
}
