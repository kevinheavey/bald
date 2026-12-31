//! The two syntaxes describe the same operands. The original Rust compiler
//! and the generated helper's object code provide independent checks.
use super::*;
use std::fmt::Write as _;
use syn::{Expr, Ident, LitStr, Token, ext::IdentExt, parse::ParseStream};

pub(super) const INPUTS: [&str; 6] = ["rdi", "rsi", "rdx", "r10", "r8", "r9"];

#[derive(Clone, Copy, Eq, PartialEq, Debug, Ord, PartialOrd)]
pub(super) enum Effect {
    Read,
    ReadWrite,
    Never,
}

#[derive(Clone, Copy, Eq, PartialEq, Debug, Ord, PartialOrd)]
pub(super) struct Form {
    pub count: usize,
    pub effect: Effect,
}

impl Form {
    pub fn all() -> impl Iterator<Item = Form> {
        (0..=6)
            .map(|count| Self { count, effect: Effect::Read })
            .chain((1..=6).map(|count| Self { count, effect: Effect::ReadWrite }))
            .chain([Self { count: 1, effect: Effect::Never }])
    }

    pub fn mode(self) -> &'static str {
        match self.effect {
            Effect::Read => "ro",
            Effect::ReadWrite => "rw",
            Effect::Never => "exit",
        }
    }

    pub fn symbol(self) -> String {
        format!("bald_linux_{}{}", self.mode(), self.count)
    }

    fn syntax(self, stream: ParseStream) -> syn::Result<()> {
        fn word(s: ParseStream, value: &str) -> syn::Result<()> {
            if s.call(Ident::parse_any)? != value {
                return Err(s.error(format!("expected {value}")));
            }
            Ok(())
        }
        fn literal(s: ParseStream, value: &str) -> syn::Result<()> {
            if s.parse::<LitStr>()?.value() != value {
                return Err(s.error(format!("expected {value}")));
            }
            Ok(())
        }
        fn operand(s: ParseStream, dir: &str, reg: &str) -> syn::Result<()> {
            word(s, dir)?;
            let inside;
            syn::parenthesized!(inside in s);
            literal(&inside, reg)?;
            if !inside.is_empty() {
                return Err(inside.error("unexpected register"));
            }
            Ok(())
        }
        literal(stream, "syscall")?;
        stream.parse::<Token![,]>()?;
        let never = self.effect == Effect::Never;
        if never {
            literal(stream, "ud2")?;
            stream.parse::<Token![,]>()?;
        }
        operand(stream, if never { "in" } else { "inlateout" }, "rax")?;
        stream.parse::<Expr>()?;
        if !never {
            stream.parse::<Token![=>]>()?;
            stream.parse::<Ident>()?;
        }
        stream.parse::<Token![,]>()?;
        for reg in &INPUTS[..self.count] {
            operand(stream, "in", reg)?;
            stream.parse::<Expr>()?;
            stream.parse::<Token![,]>()?;
        }
        if !never {
            for reg in ["rcx", "r11"] {
                operand(stream, "lateout", reg)?;
                stream.parse::<Token![_]>()?;
                stream.parse::<Token![,]>()?;
            }
        }
        word(stream, "options")?;
        let opts;
        syn::parenthesized!(opts in stream);
        word(&opts, "nostack")?;
        opts.parse::<Token![,]>()?;
        word(&opts, if never { "noreturn" } else { "preserves_flags" })?;
        if self.effect == Effect::Read {
            opts.parse::<Token![,]>()?;
            word(&opts, "readonly")?;
        }
        if !opts.is_empty() || !stream.is_empty() {
            return Err(stream.error("extra assembly options"));
        }
        Ok(())
    }

    pub fn check(self, mac: &syn::Macro) -> Result<()> {
        ensure!(
            mac.path.is_ident("asm") && matches!(mac.delimiter, syn::MacroDelimiter::Paren(_)),
            "indirect assembly invocation"
        );
        Ok(mac.parse_body_with(|stream: ParseStream| self.syntax(stream))?)
    }

    fn operands(self, matcher: bool) -> String {
        let never = self.effect == Effect::Never;
        let mut text = match (never, matcher) {
            (true, true) => "\"syscall\", \"ud2\", in(\"rax\") $nr:expr, ",
            (true, false) => "\"syscall\", \"ud2\", in(\"rax\") number, ",
            (false, true) => "\"syscall\", inlateout(\"rax\") $nr:expr => $out:ident, ",
            (false, false) => "\"syscall\", inlateout(\"rax\") number => result, ",
        }
        .to_owned();
        for (i, reg) in INPUTS.iter().take(self.count).enumerate() {
            write!(text, "in(\"{reg}\") ").unwrap();
            if matcher { write!(text, "$v{i}:expr, ").unwrap() } else { write!(text, "a{i}, ").unwrap() }
        }
        if !never {
            text.push_str("lateout(\"rcx\") _, lateout(\"r11\") _, ");
        }
        text.push_str(match self.effect {
            Effect::Read => "options(nostack, preserves_flags, readonly)",
            Effect::ReadWrite => "options(nostack, preserves_flags)",
            Effect::Never => "options(nostack, noreturn)",
        });
        text
    }

    pub fn emit(self, host: &mut String, declarations: &mut String, arms: &mut String) {
        let name = self.symbol();
        let never = self.effect == Effect::Never;
        let ret = if never { "!" } else { "*mut u8" };
        let mut params = String::new();
        let mut values = "(($nr) as *mut u8, ".to_string();
        let mut names = "(number, ".to_string();
        let mut args = String::new();
        for i in 0..self.count {
            write!(params, "a{i}: *mut u8, ").unwrap();
            write!(values, "($v{i}) as *mut u8, ").unwrap();
            write!(names, "a{i}, ").unwrap();
            write!(args, "a{i}, ").unwrap();
        }
        params.push_str("number: *mut u8");
        values.push(')');
        names.push(')');
        args.push_str("number");
        writeln!(declarations, "    pub fn {name}({params}) -> {ret};").unwrap();
        writeln!(
            host,
            "#[inline(never)]\n#[unsafe(no_mangle)]\npub unsafe extern \"C\" fn {name}({params}) -> {ret} {{"
        )
        .unwrap();
        if !never {
            host.push_str("    let result;\n");
        }
        writeln!(host, "    unsafe {{ core::arch::asm!({}) }}{}", self.operands(false), if never { "" } else { ";" })
            .unwrap();
        if !never {
            host.push_str("    result\n");
        }
        host.push_str("}\n");
        // Passing the number last leaves the first three kernel arguments
        // in their incoming registers. The match keeps Rust operand order,
        // evaluation count and the lifetime of argument temporaries.
        let call = format!("$crate::{name}({args})");
        let action = if never { call } else { format!("$out = {call} as *mut _") };
        writeln!(arms, "    ({}) => {{ match {values} {{ {names} => {action} }} }};", self.operands(true)).unwrap();
    }
}
