//! Specialize the Display argument in a resolved formatter write.
//! Rust and Rattle can use different Unicode data. Evaluate the actual
//! Rust escape_debug on each non-ASCII scalar. Keep the two standard
//! Display operations, including their different writes to a formatter.
use super::{Changes, File, coords, digest_bytes, part};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::fmt::Write;
use syn::{Expr, Token, punctuated::Punctuated, spanned::Spanned};

pub(super) fn version() -> String {
    let (major, minor, patch) = char::UNICODE_VERSION;
    format!("{major}.{minor}.{patch}")
}

fn write(src: &str, arg: (usize, usize)) -> Result<String> {
    let call: syn::Macro = syn::parse_str(src)?;
    let args = call.parse_body_with(Punctuated::<Expr, Token![,]>::parse_terminated)?;
    let args = args.into_iter().collect::<Vec<_>>();
    let [Expr::Path(dest), Expr::Lit(fmt), Expr::MethodCall(copy)] = args.as_slice() else {
        anyhow::bail!("unsupported scalar debug arguments")
    };
    ensure!(
        matches!(&fmt.lit, syn::Lit::Str(s) if s.value()=="{}")
            && fmt.attrs.is_empty()
            && dest.attrs.is_empty()
            && dest.qself.is_none()
            && dest.path.get_ident().is_some()
            && copy.attrs.is_empty()
            && copy.method == "escape_debug"
            && copy.turbofish.is_none()
            && copy.args.is_empty()
            && coords(copy) == arg
            && matches!(&*copy.receiver,Expr::Path(p) if p.path.get_ident().is_some() && p.qself.is_none() && p.attrs.is_empty()),
        "unsupported scalar debug write"
    );
    let ch = part(src, &*copy.receiver);
    let (start, end) = arg;
    let prefix = &src[..start];
    let suffix = &src[end..];
    // ch and the formatter are both locals. No evaluation moves across
    // a side effect. The enclosing try expression remains unchanged.
    Ok(format!(
        "(if {ch}.is_ascii() {{ {src} }}
        else if crate::__bald_debug_literal({ch}) {{ {prefix}{ch}{suffix} }}
        else {{ {prefix}{ch}.escape_unicode(){suffix} }})"
    ))
}

pub(super) fn project(text: &str, item: &syn::ItemImpl, sites: &File, edits: &mut Changes) -> Result<()> {
    let range = item.span().byte_range();
    let mut count = 0;
    for (&(start, end), &(lo, hi)) in &sites.escapes {
        if range.contains(&start) {
            let src = text.get(start..end).context("invalid scalar debug write span")?;
            edits.0.push((start..end, write(src, (lo - start, hi - start))?));
            count += 1;
        }
    }
    let targets = &sites.targets[&item.impl_token.span.byte_range().start];
    ensure!(
        count == targets.split(',').filter(|t| t.starts_with("core::char::") && t.ends_with("::escape_debug")).count(),
        "unverified scalar debug dispatch"
    );
    Ok(())
}

// Intern the 256-bit truth tables for blocks of 256 code points. There
// is no allocation or Unicode version check at the call site.
fn pack() -> Result<(Vec<u8>, Vec<u8>)> {
    let mut pages = BTreeMap::new();
    let mut index = Vec::new();
    let mut bits = Vec::new();
    for base in (0..=char::MAX as u32).step_by(256) {
        let mut page = [0u8; 32];
        for n in 0..256 {
            let Some(c) = char::from_u32(base + n) else { continue };
            if c.is_ascii() {
                continue;
            }
            if c.escape_debug().eq([c]) {
                page[n as usize / 8] |= 1 << (n % 8);
            } else {
                ensure!(c.escape_debug().eq(c.escape_unicode()), "unrecognized Rust debug character class");
            }
        }
        let id = if let Some(&id) = pages.get(&page) {
            id
        } else {
            let id = u8::try_from(pages.len()).context("too many scalar display classes")?;
            pages.insert(page, id);
            bits.extend_from_slice(&page);
            id
        };
        index.push(id);
    }
    Ok((index, bits))
}

fn literal(bytes: &[u8]) -> String {
    let mut src = String::new();
    for byte in bytes {
        write!(src, "\\x{byte:02x}").unwrap();
    }
    src
}

pub(super) fn emit(root: &mut String, sites: usize) -> Result<Value> {
    if sites == 0 {
        return Ok(Value::Null);
    }
    let (index, bits) = pack()?;
    writeln!(
        root,
        "
#[inline]
fn __bald_debug_literal(c:char) -> bool {{
    let code = c as usize;
    let page = b\"{}\"[code >> 8] as usize;
    b\"{}\"[page * 32 + ((code >> 3) & 31)] & (1u8 << (code & 7)) != 0
}}",
        literal(&index),
        literal(&bits)
    )?;
    Ok(json!({"sites":sites, "unicode":version(), "pages":bits.len()/32,
              "index":digest_bytes(&index), "bits":digest_bytes(&bits)}))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn all_scalar_decisions_are_replayable() -> Result<()> {
        let (index, bits) = pack()?;
        assert_eq!(index.len(), 0x1100);
        assert!(bits.len() <= 256 * 32);
        for ch in '\u{80}'..=char::MAX {
            let n = ch as usize;
            let page = usize::from(index[n >> 8]);
            let byte = bits[page * 32 + ((n >> 3) & 31)];
            if byte & (1 << (n & 7)) != 0 {
                assert!(ch.escape_debug().eq([ch]));
            } else {
                assert!(ch.escape_debug().eq(ch.escape_unicode()));
            }
        }
        Ok(())
    }

    #[test]
    fn only_change_the_exact_default_display_argument() -> Result<()> {
        let src = r#"write!(out,"{}", c.escape_debug())"#;
        let start = src.find("c.").unwrap();
        let code = write(src, (start, src.len() - 1))?;
        for expected in [src, r#"write!(out,"{}", c)"#, r#"write!(out,"{}", c.escape_unicode())"#] {
            assert!(code.contains(expected));
        }
        syn::parse_str::<Expr>(&code)?;
        assert!(write(src, (start + 1, src.len() - 1)).is_err());
        for changed in [
            src.replace("{}", "{:?}"),
            src.replace("{}", "{:>6}"),
            src.replace("c.", "read()."),
            src.replace("out", "a[i]"),
            src.replace("c.escape_debug()", "other(c.escape_debug())"),
        ] {
            let start = changed.find(", ").unwrap() + 2;
            assert!(write(&changed, (start, changed.len() - 1)).is_err(), "{changed}");
        }
        Ok(())
    }
}
