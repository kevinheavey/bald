//! Preserve the selected Rust Debug spelling of text in a byte
//! conversion's Result. The usual formatter for Result still selects the
//! variant, and the error is borrowed in place. Only Ok's &str needs a
//! projection. Extract its implementation from the pinned Rust source.
use super::{Changes, Context, Result, digest_bytes, ensure, escapes, fs, tokens};
use std::{path::Path, process::Command};
use syn::Expr;

fn source() -> Result<String> {
    let rust = Command::new("rustc").args(["--print", "sysroot"]).output()?;
    ensure!(rust.status.success(), "could not locate the Rust formatter");
    let path =
        Path::new(std::str::from_utf8(&rust.stdout)?.trim()).join("lib/rustlib/src/rust/library/core/src/fmt/mod.rs");
    fs::read_to_string(&path).with_context(|| format!("reading {} (rustup component add rust-src)", path.display()))
}

fn adapter(src: &str) -> Result<String> {
    let start = src.find("impl Debug for str {").context("missing Rust str Debug")?;
    let len = src[start..].find("\n}\n").context("unterminated Rust str Debug")? + 2;
    let original = &src[start..start + len];
    ensure!(
        digest_bytes(original.as_bytes()) == "1f08196aa0f2d59ead635e9f6eeda1b00636c41fbaadff5ec74194783d53974f",
        "different Rust str Debug implementation"
    );
    // Retain the ASCII scan, loop, substring writes, early exits and
    // order of evaluation. The private flags allow single quotes
    // inside strings. That byte never leaves the printable ASCII run.
    let method = original
        .replace("impl Debug for str {", "impl Debug for Text<'_> {")
        .replace("let mut rest = self;", "let mut rest = self.0;")
        .replace("&self[", "&self.0[")
        // This is the offset of the first non-printable byte following
        // an entirely ASCII run. A checked slice at the same offset
        // preserves the run and avoids introducing an unsafe requirement
        // into a client which only asked for Result's Debug.
        .replace("unsafe { rest.get_unchecked(non_printable_start..) }", "&rest[non_printable_start..]");
    let start = method.find("let esc = c.escape_debug_ext(").context("missing Rust scalar escape")?;
    let end = method.find("f.write_str(&self.0[").context("missing printable run")?;
    let mut method = method;
    // Every ASCII character which reaches this branch needs an escape.
    // For non-ASCII the original char classifier selects either a
    // literal (in the printable run) or an ordinary Unicode escape.
    method.replace_range(start..end, "if c.is_ascii() || !__bald_debug_literal(c) { ");
    let method = method.replace(
        "Display::fmt(&esc, f)?;",
        "
        if c.is_ascii() {
            Display::fmt(&c.escape_debug(), f)?;
        } else {
            Display::fmt(&c.escape_unicode(), f)?;
        }",
    );
    let mut module = String::from(
        "
        use ::core::fmt::{Debug, Display, Formatter, Write};
        type Result = ::core::fmt::Result;
        pub struct Text<'a>(&'a str);
        pub fn project<'a>(s: &&'a str) -> Text<'a> { Text(*s) }
    ",
    );
    escapes::emit(&mut module, 1)?;
    module.push_str(&method);
    // Keep the helper local to the map argument. In particular, wrapping
    // the source expression itself in a new block shortens temporary loans.
    tokens(&format!("{{ mod __bald_quoted {{ {module} }} __bald_quoted::project }}"))
}

pub(super) fn project(text: &str, lo: usize, hi: usize, changes: &mut Changes) -> Result<()> {
    let call = text.get(lo..hi).context("invalid byte debug span")?;
    ensure!(
        matches!(syn::parse_str::<Expr>(call)?, Expr::MethodCall(m) if m.attrs.is_empty() && m.args.is_empty()),
        "unrecognized byte debug method"
    );
    let transform = adapter(&source()?)?;
    changes.0.push((lo..lo, "(".into()));
    changes.0.push((hi..hi, format!(").as_ref().map({transform})")));
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::super::consumer::Plan;
    use super::*;

    #[test]
    fn preserve_formatter_calls_and_first_error() -> Result<()> {
        let root = tempfile::tempdir()?;
        let source_file = root.path().join("writer.rs");
        let executable = root.path().join("writer");
        let program = r##"
            use std::fmt::{self, Write};
            #[derive(Debug, Default, PartialEq)]
            struct Sink(Vec<(bool, String)>, usize);
            impl Sink {
                fn push(&mut self, is_char: bool, value: String) -> fmt::Result {
                    self.0.push((is_char, value));
                    if self.0.len() == self.1 { Err(fmt::Error) } else { Ok(()) }
                }
            }
            impl Write for Sink {
                fn write_str(&mut self, text: &str) -> fmt::Result {
                    self.push(false, text.to_owned())
                }
                fn write_char(&mut self, c: char) -> fmt::Result {
                    self.push(true, c.to_string())
                }
            }
            fn observe(x: &impl fmt::Debug, n: usize) -> (Sink, fmt::Result) {
                let mut sink = Sink(Vec::new(), n);
                let result = write!(&mut sink, "{0:?} {0:#?} {0:>12.4?} {0:x?}", x);
                (sink, result)
            }
            fn main() {
                for bytes in [b"".as_slice(), b"'\0\\\n\"\t\r\x7f", b"\xbf", b"\xe2\x80",
                              "à\u{300}\u{2e61}a\u{e000}\u{10ffff}\0²".as_bytes()] {
                    let input = std::str::from_utf8(bytes);
                    let adapted = input.as_ref().map(ADAPTER);
                    for n in 1.. {
                        let original = observe(&input, n);
                        assert_eq!(original, observe(&adapted, n), "{bytes:?}, write {n}");
                        if original.1.is_ok() { break }
                    }
                }
            }
        "##;
        fs::write(&source_file, program.replace("ADAPTER", &adapter(&source()?)?))?;
        let out = Command::new("rustc")
            .args(["--edition=2024", "-Dwarnings"])
            .arg(source_file)
            .arg("-o")
            .arg(&executable)
            .output()?;
        ensure!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let out = Command::new(executable).output()?;
        ensure!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        Ok(())
    }

    #[test]
    fn reject_untracked_or_conditional_debug_dispatch() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let file = dir.path().join("lib.rs");
        let original = "fn f(s:&[u8]){let _ = s.text();}";
        fs::write(&file, original)?;
        let start = original.find("s.text()").unwrap();
        let pos = file.display();
        let row = |name: &str, version: &str| {
            format!("debug_result\t{name}\t{pos}:{start}\t{pos}:{}\t{version}\ncomplete\n", start + 8)
        };
        let name = "wire::Bytes::text";
        let add = |plan: &mut Plan, text: &str| plan.add(dir.path(), text, "wire::View", &Default::default());
        let mut plan = Plan::default();
        assert!(add(&mut plan, &row(name, "0")).is_err());
        for other in ["-", "other::Bytes::text", "wire::Other::text"] {
            for pair in [[name, other], [other, name]] {
                let mut plan = Plan::default();
                add(&mut plan, &row(pair[0], &escapes::version()))?;
                assert!(add(&mut plan, &row(pair[1], &escapes::version())).is_err());
            }
        }
        let mut plan = Plan::default();
        add(&mut plan, &row(name, &escapes::version()))?;
        let error = plan.rewrite(dir.path(), "wire::View", Some("wire")).unwrap_err();
        assert_eq!(error.to_string(), "unverified byte result formatter");
        assert_eq!(fs::read_to_string(file)?, original);
        Ok(())
    }

    #[test]
    fn only_the_selected_formatter_can_authorize_the_projection() -> Result<()> {
        let src = source()?;
        assert!(!adapter(&src)?.contains("get_unchecked"));
        let changed = src.replace("let mut rest = self;", "let mut rest = &self[1..];");
        assert!(adapter(&changed).is_err());
        assert!(adapter("").is_err());
        for n in 0..=127u8 {
            let handled = !(0x20..=0x7e).contains(&n) || n == b'\\' || n == b'"';
            let c = n as char;
            assert_eq!(handled, format!("{:?}", c.to_string()) != format!("\"{c}\""));
            if handled {
                assert_ne!(c.escape_debug().len(), 1);
                assert_eq!(format!("{:?}", c.to_string()), format!("\"{}\"", c.escape_debug()));
            }
        }
        Ok(())
    }
}
