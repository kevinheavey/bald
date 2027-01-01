//! Pair type-checked locations with complete syntax nodes. Edits are
//! rejected if they would remove other bounds, arguments or lifetimes.
use super::*;
use syn::{GenericArgument, ItemImpl, PathArguments, Type, TypeParamBound, WherePredicate, visit::Visit};

#[derive(Default)]
struct Impls<'a>(Vec<&'a ItemImpl>);
impl<'a> Visit<'a> for Impls<'a> {
    fn visit_item_impl(&mut self, imp: &'a ItemImpl) {
        self.0.push(imp);
        syn::visit::visit_item_impl(self, imp)
    }
}

fn parameter(ty: &Type, name: &str) -> bool {
    matches!(ty,Type::Path(p) if p.qself.is_none()&&p.path.is_ident(name))
}

impl Source {
    fn implementations(&self) -> Vec<&ItemImpl> {
        let mut all = Impls::default();
        all.visit_file(&self.ast);
        all.0
    }
    pub(super) fn equality(&self, site: Range<usize>, d: &Bound<'_>) -> Result<(Range<usize>, String)> {
        for imp in self.implementations() {
            let Some(clause) = &imp.generics.where_clause else { continue };
            for predicate in &clause.predicates {
                let WherePredicate::Type(condition) = predicate else { continue };
                if condition.lifetimes.is_some() || !parameter(&condition.bounded_ty, d.owner) {
                    continue;
                }
                for bound in &condition.bounds {
                    let TypeParamBound::Trait(ty) = bound else { continue };
                    let Some(segment) = ty.path.segments.last() else { continue };
                    let PathArguments::AngleBracketed(args) = &segment.arguments else { continue };
                    let Some(GenericArgument::AssocType(assoc)) = args.args.first() else { continue };
                    if assoc.span().byte_range() != site {
                        continue;
                    }
                    let generic = assoc.generics.as_ref().context("missing array element argument")?;
                    ensure!(
                        ty.paren_token.is_none()
                            && ty.lifetimes.is_none()
                            && matches!(ty.modifier, syn::TraitBoundModifier::None)
                            && args.args.len() == 1
                            && args.colon2_token.is_none()
                            && assoc.ident == d.family.member
                            && generic.args.len() == 1
                            && matches!(generic.args.first(),Some(GenericArgument::Type(t)) if parameter(t,d.element)),
                        "unsupported array equality"
                    );
                    let valid = match &assoc.ty {
                        Type::Array(a) => {
                            parameter(&a.elem, d.element)
                                && matches!(&a.len,syn::Expr::Path(p) if p.qself.is_none()&&p.path.is_ident(d.len))
                        }
                        other => parameter(other, "Self"),
                    };
                    ensure!(valid, "unexpected array equality type");
                    let rhs = &self.text[assoc.ty.span().byte_range()];
                    let extra = format!(" + crate::{}::Storage<{}, Stored = {rhs}>", d.family.module, d.element);
                    return Ok((args.span().byte_range(), extra));
                }
            }
        }
        bail!("cannot match array equality to an isolated where bound")
    }

    pub(super) fn output(&self, start: usize, owner: &str) -> Result<Range<usize>> {
        for imp in self.implementations() {
            for item in &imp.items {
                let syn::ImplItem::Fn(f) = item else { continue };
                if f.sig.span().byte_range().start != start {
                    continue;
                }
                let syn::ReturnType::Type(_, ty) = &f.sig.output else { break };
                let Type::Reference(r) = &**ty else { break };
                let Type::Path(p) = &*r.elem else { break };
                let Some(segment) = p.path.segments.last() else { break };
                let PathArguments::AngleBracketed(g) = &segment.arguments else { break };
                let Some(GenericArgument::Type(t)) = g.args.last() else { break };
                ensure!(g.args.len() == 2 && parameter(t, owner), "array output does not match the resolved parameter");
                return Ok(t.span().byte_range());
            }
        }
        bail!("cannot name the associated array output")
    }
}
