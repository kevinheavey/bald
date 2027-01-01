//! Add contracts only to the selected generic trait and its sized
//! implementation. Keep the projection and unsafe conversion bodies.
use super::*;

pub(super) fn clauses(r: &Route, source: &str) -> Result<String> {
    let mut edits = Vec::new();
    for item in syn::parse_file(source)?.items {
        match item {
            Item::Trait(t) if t.ident == r.slice_trait => {
                edits.push((t.brace_token.span.open().byte_range().end, "\n    ghost octets: { Self → List ℕ };"));
                for item in t.items {
                    let TraitItem::Fn(f) = item else { continue };
                    if f.sig.ident == r.unchecked {
                        let code = f.default.context("missing generic unsafe conversion")?;
                        ensure!(f.sig.unsafety.is_some(), "expected an unsafe default");
                        edits.push((
                            code.brace_token.span.open().byte_range().start,
                            "requires { IsUtf8 (octets self.now) } ensures { result.now ≡ octets self.now } ",
                        ));
                    } else if f.sig.ident == r.project {
                        edits.push((
                            f.semi_token.context("missing required projection")?.span.byte_range().start,
                            " ensures { result.now ≡ octets self.now }",
                        ));
                    }
                }
            }
            Item::Impl(i) if i.trait_.as_ref().is_some_and(|(_, tr, _)| tr.is_ident(&r.slice_trait)) => {
                ensure!(
                    matches!(i.items.as_slice(),[ImplItem::Fn(f)] if f.sig.ident==r.project),
                    "expected only the array view"
                );
                edits.push((i.brace_token.span.open().byte_range().end, "\n    ghost octets = { λ b. b };"));
            }
            _ => continue,
        }
    }
    ensure!(edits.len() == 4, "missing sized contracts");
    let mut body = source.to_owned();
    for (at, text) in edits.into_iter().rev() {
        body.insert_str(at, text);
    }
    Ok(format!(
        "#![dialect(Rust)]\nghost {{ from Rattle.core.specs.Text.Utf8 use IsUtf8 }};\n\
        ghost {{ from Prim.Native.Nat use ℕ }};\nghost {{ from std.List use List }};\n{body}"
    ))
}
