//! A method's elided output lifetime would follow its new &self receiver.
//! Give the original input its own lifetime, and have rustc check both
//! coercion directions against the original bare function type.
use super::evidence::File;
use anyhow::{Result, bail, ensure};
use std::{collections::BTreeMap, ops::Range};
use syn::{
    Field, Type,
    spanned::Spanned,
    visit::{self, Visit},
};

const LIFETIME: &str = "'__rattle_arg";

struct Borrows<'a> {
    arities: &'a BTreeMap<usize, usize>,
    edits: Vec<(Range<usize>, String)>,
    unsupported: bool,
}

impl<'ast> Visit<'ast> for Borrows<'_> {
    fn visit_type_reference(&mut self, r: &'ast syn::TypeReference) {
        if r.lifetime.is_none() {
            let at = r.and_token.span.byte_range().end;
            self.edits.push((at..at, format!("{LIFETIME} ")));
        }
        visit::visit_type_reference(self, r);
    }

    fn visit_lifetime(&mut self, l: &'ast syn::Lifetime) {
        if l.ident == "_" {
            self.edits.push((l.span().byte_range(), LIFETIME.into()));
        } else if l.ident != "static" {
            self.unsupported = true;
        }
    }

    fn visit_type_path(&mut self, t: &'ast syn::TypePath) {
        if let Some(n) = self.arities.get(&t.span().byte_range().start) {
            let end = t.path.segments.last().unwrap();
            if *n != 1 || t.qself.is_some() {
                self.unsupported = true;
            } else {
                match &end.arguments {
                    syn::PathArguments::None => {
                        let at = end.ident.span().byte_range().end;
                        self.edits.push((at..at, format!("<{LIFETIME}>")));
                    }
                    syn::PathArguments::AngleBracketed(g)
                        if !g.args.iter().any(|a| matches!(a, syn::GenericArgument::Lifetime(_))) =>
                    {
                        let at = g.lt_token.span.byte_range().end;
                        self.edits.push((at..at, format!("{LIFETIME}, ")));
                    }
                    syn::PathArguments::AngleBracketed(_) => (),
                    _ => self.unsupported = true,
                }
            }
        }
        visit::visit_type_path(self, t);
    }

    fn visit_type(&mut self, t: &'ast Type) {
        if matches!(t, Type::BareFn(_) | Type::ImplTrait(_) | Type::Macro(_) | Type::Infer(_) | Type::Verbatim(_)) {
            self.unsupported = true;
        }
        visit::visit_type(self, t);
    }
}

pub(super) struct Slot {
    pub name: String,
    pub method: String,
    pub arguments: String,
    pub unsafe_call: bool,
    pub validation: String,
}

impl Slot {
    pub fn new(field: &Field, source: &str, info: &File) -> Result<Self> {
        let Type::BareFn(fun) = &field.ty else { bail!("callback type alias or non-function field") };
        ensure!(
            fun.abi.is_none() && fun.lifetimes.is_none() && fun.variadic.is_none(),
            "callback ABI, variadics or explicit binders are unsupported"
        );
        ensure!(
            matches!(field.vis, syn::Visibility::Inherited)
                && field.attrs.iter().all(|a| a.path().is_ident("doc") || a.path().is_ident("cfg")),
            "callback field visibility or attributes"
        );
        let name = field.ident.as_ref().unwrap().to_string();
        let mut borrows = Borrows { arities: &info.lifetimes, edits: vec![], unsupported: false };
        for arg in &fun.inputs {
            ensure!(arg.attrs.is_empty(), "callback parameter attributes");
            borrows.visit_type(&arg.ty);
        }
        let count = borrows.edits.len();
        borrows.visit_return_type(&fun.output);
        ensure!(
            !borrows.unsupported && count <= 1 && (count == 1 || borrows.edits.is_empty()),
            "ambiguous callback lifetimes for {name}"
        );
        let rewrite = |range: Range<usize>| -> Result<String> {
            let mut text = source[range.clone()].to_owned();
            let mut limit = range.end;
            for (r, s) in borrows.edits.iter().rev() {
                if range.start <= r.start && r.end <= range.end {
                    ensure!(r.end <= limit, "overlapping callback lifetimes");
                    text.replace_range(r.start - range.start..r.end - range.start, s);
                    limit = r.start;
                }
            }
            Ok(text)
        };
        let generic = if count == 0 { String::new() } else { format!("<{LIFETIME}>") };
        let mut args = Vec::new();
        let mut inputs = String::new();
        for (i, arg) in fun.inputs.iter().enumerate() {
            let arg_name = format!("__rattle_arg{i}");
            let ty = rewrite(arg.ty.span().byte_range())?;
            inputs.push_str(&format!(", {arg_name}: {ty}"));
            args.push(arg_name);
        }
        let output = match &fun.output {
            syn::ReturnType::Default => String::new(),
            _ => format!(" {}", rewrite(fun.output.span().byte_range())?),
        };
        let unsafe_call = fun.unsafety.is_some();
        let qualifier = if unsafe_call { "unsafe " } else { "" };
        let method = format!("{qualifier}fn {name}{generic}(&self{inputs}){output}");
        let validation = if count == 0 {
            String::new()
        } else {
            let range = fun.span().byte_range();
            let original = &source[range.clone()];
            let explicit = rewrite(range)?;
            format!(
                "#[allow(dead_code)] const _: () = {{
                type Before = {original};
                type After = for{generic} {explicit};
                fn forward(x: Before) -> After {{ x }}
                fn backward(x: After) -> Before {{ x }}
            }};\n"
            )
        };
        Ok(Self { name, method, arguments: args.join(", "), unsafe_call, validation })
    }
}
