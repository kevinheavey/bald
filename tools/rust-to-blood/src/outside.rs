//! Functions of other crates that Bald uses: `memchr`, `bstr` and `twox-hash`.
//! Where Blood's `std` has the same thing it is used.
//!
//! A `BString` is a `Vec<u8>` and a `&BStr` a slice, as in `bstr` itself. A `Finder`
//! is what it looks for, always as its own copy: its type doesn't say whether it is owned.
use crate::exprs::Cx;
use crate::iters::Src;
use crate::paths::Named;
use crate::tr::{R, Tr, no, unsuffixed};
use rustc_hir::def_id::DefId;
use rustc_middle::thir::{ExprId, ExprKind};
use rustc_middle::ty::{self, GenericArgsRef, Ty};
use rustc_span::Span;

/// The types that need no arguments.
pub fn outside_type(path: &str) -> Option<&'static str> {
    Some(match path {
        "memchr::memmem::Finder" => "Vec<u8>",
        "rustc_hash::FxBuildHasher" | "foldhash::fast::RandomState" => "()",
        "crc32fast::Hasher" => "u32",
        "getrandom::Error" => "rs.RandomError",
        // The digits of the last number.
        "itoa::Buffer" => "str",
        "twox_hash::XxHash3_64" | "twox_hash::XxHash3_128" => "rs.XxHash3",
        "twox_hash::xxhash3_64::RawHasher" | "twox_hash::xxhash3_128::RawHasher" => "rs.XxHash3",
        _ => {
            return crate::searchers::searcher_type(path)
                .or_else(|| crate::aho::aho_type(path))
                .or_else(|| crate::demangle::demangle_type(path));
        }
    })
}

impl<'tcx> Tr<'tcx> {
    /// `BStr` or `BString`.
    pub fn is_byte_text(&self, t: Ty<'tcx>) -> bool {
        matches!(self.named(t), Some(Named::BStr | Named::BString))
    }

    /// `[u8]` for the text of `bstr`, and any other type as it is.
    pub fn bytes_type(&self, t: Ty<'tcx>) -> Ty<'tcx> {
        if self.is_byte_text(t) { Ty::new_slice(self.tcx, self.tcx.types.u8) } else { t }
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// The bytes of an argument that is anything with `AsRef<[u8]>`.
    pub fn seen_bytes(&mut self, e: ExprId) -> R<String> {
        let of = self.et(e).peel_refs();
        if !of.is_str() && !self.tr.adt_is(of, "String") && self.tr.named(of).is_none() {
            return self.view(e);
        }
        let x = if of.is_str() { self.view(e)? } else { self.place(e)? };
        self.name_bytes(&x, of, self.span(e))
    }

    /// Calls of other crates.
    pub fn outside_call(
        &mut self,
        def: DefId,
        generic: GenericArgsRef<'tcx>,
        args: &[ExprId],
        t: Ty<'tcx>,
        span: Span,
    ) -> R<Option<String>> {
        let path = self.tr.path(def);
        let name = self.std_name(def);
        let of = args.first().map(|&e| self.et(e).peel_refs());
        if let Some(text) = self.libm_call(def, args)? {
            return Ok(Some(text));
        }
        if name == "mem::discriminant" {
            return self.kind_number(args[0], span).map(Some);
        }
        if let Some(text) = self.pod_call(&path, generic, args, t, span)? {
            return Ok(Some(text));
        }
        if path.starts_with("aho_corasick::") && !path.starts_with("aho_corasick::packed::") {
            return self.aho_call(&name, args, t, span);
        }
        if path.starts_with("crc32fast::") {
            return self.crc_call(&path, args, span).map(Some);
        }
        if path.starts_with("rustc_demangle::") {
            return self.demangle_call(&path, args, span).map(Some);
        }
        if path == "itoa::Buffer::new" {
            return Ok(Some("\"\"".into()));
        }
        if path == "itoa::Buffer::format" {
            let of = self.et(args[1]);
            if !matches!(of.kind(), ty::Uint(kind) if *kind != ty::UintTy::U128) {
                return no(span, format!("`itoa` for `{of}`"));
            }
            let buffer = self.mut_place(args[0])?;
            let value = self.val(args[1])?;
            let shown = self.tr.ty(of, span)?;
            let value = self.temp("value", &shown, &value);
            self.push(format!("std.text.clear(mut {buffer})"));
            self.push(format!(
                "std.text.push_u64(mut {buffer}, {})",
                if of.is_usize() || of == self.tr.tcx.types.u64 { value } else { format!("{value}.to_u64()") }
            ));
            return Ok(Some(buffer));
        }
        if path.starts_with("memchr::") {
            return self.memchr_call(&path, args, span).map(Some);
        }
        if path.starts_with("aho_corasick::") {
            let made = self.aho_call(&name, args, t, span)?;
            return made.map_or_else(|| self.searcher_call(&path, args, span), Ok).map(Some);
        }
        if path.starts_with("twox_hash::")
            || of.is_some_and(|t| matches!(self.tr.ty(t, span).as_deref(), Ok("rs.XxHash3")))
        {
            return self.xxh3_call(&path, &name, args, t, span);
        }
        let texts = of.is_some_and(|t| self.tr.is_byte_text(t)) || self.tr.is_byte_text(t.peel_refs());
        if texts || path.starts_with("bstr::") {
            return self.byte_text_call(&name, args, span);
        }
        Ok(None)
    }

    fn memchr_call(&mut self, path: &str, args: &[ExprId], span: Span) -> R<String> {
        let method = path.rsplit("::").next().unwrap();
        if let ("into_owned" | "as_ref", &[x]) = (method, args)
            && self.tr.adt_is(self.et(x).peel_refs(), "Finder")
        {
            return if method == "into_owned" { self.val(x) } else { self.place(x).map(|x| self.copy_of(&x)) };
        }
        // A `Finder` comes before the bytes and has what is looked for.
        let texts =
            self.operands(
                args,
                |cx, _, e| {
                    if cx.et(e) == cx.tr.tcx.types.u8 { cx.val(e) } else { cx.finder_or_bytes(e) }
                },
            )?;
        let all = || {
            let (bytes, wanted) = texts.split_last().unwrap();
            let wanted: Vec<_> = wanted.iter().map(|x| unsuffixed(x)).collect();
            format!("{bytes}, {}", wanted.join(", "))
        };
        Ok(match method {
            "memchr" => format!("std.bytes.find_byte_opt({})", all()),
            "memchr2" => format!("std.bytes.find_any2({})", all()),
            "memchr3" => format!("rs.find_byte3({})", all()),
            "memrchr" => format!("std.bytes.rfind_byte({})", all()),
            "memrchr2" => format!("rs.rfind_byte2({})", all()),
            "find" if path.contains("Finder") => format!("rs.find_bytes({}, {})", texts[1], texts[0]),
            "find" => format!("rs.find_bytes({}, {})", texts[0], texts[1]),
            "rfind" if !path.contains("Finder") => format!("std.bytes.rfind({}, {})", texts[0], texts[1]),
            "new" if path.contains("::Finder::") => format!("std.slice.to_vec({})", texts[0]),
            "needle" if path.contains("::Finder::") => format!("{}[..]", texts[0]),
            _ => return no(span, format!("`{path}`")),
        })
    }

    fn finder_or_bytes(&mut self, e: ExprId) -> R<String> {
        let of = self.et(e).peel_refs();
        if self.tr.adt_is(of, "Finder") { self.place(e) } else { self.seen_bytes(e) }
    }

    /// The iterators of `memchr`.
    pub fn outside_source(&mut self, name: &str, args: &[ExprId]) -> R<Option<Src<'tcx>>> {
        if name == "AhoCorasick::find_overlapping_iter" {
            return self.aho_source(args).map(Some);
        }
        let finder = name == "Finder::find_iter";
        if !finder
            && !matches!(
                name,
                "memchr::memchr_iter" | "memchr::memchr2_iter" | "memchr::memchr3_iter" | "memmem::find_iter"
            )
        {
            return Ok(None);
        }
        let texts =
            self.operands(
                args,
                |cx, _, e| {
                    if cx.et(e) == cx.tr.tcx.types.u8 { cx.val(e) } else { cx.finder_or_bytes(e) }
                },
            )?;
        let whole = finder || name == "memmem::find_iter";
        let (mut wanted, bytes) = match name {
            "memmem::find_iter" => (vec![texts[1].clone()], texts[0].clone()),
            _ => (texts[..texts.len() - 1].to_vec(), texts.last().unwrap().clone()),
        };
        let bytes = self.temp("bytes", "[u8]", &bytes);
        for (i, x) in wanted.iter_mut().enumerate() {
            let (hint, shown) = if whole { ("wanted", "[u8]") } else { (["a", "b", "c"][i], "u8") };
            *x = self.temp(hint, shown, x);
        }
        if wanted.len() == 1 && !whole {
            wanted.push(wanted[0].clone());
        }
        let at = self.temp("at", "u64", "0");
        let next = if whole { "next_bytes" } else { ["next_byte2", "next_byte3"][wanted.len() - 2] };
        Ok(Some(Src::Local { call: format!("rs.{next}(mut {at}, {bytes}, {})", wanted.join(", ")) }))
    }

    fn xxh3_call(&mut self, path: &str, name: &str, args: &[ExprId], t: Ty<'tcx>, span: Span) -> R<Option<String>> {
        let method = name.rsplit("::").next().unwrap();
        Ok(Some(match method {
            "oneshot" | "oneshot_with_seed" => {
                let width = match t.kind() {
                    ty::Uint(ty::UintTy::U128) => 128,
                    ty::Uint(ty::UintTy::U64) if path.contains("3_64") => 64,
                    _ => return no(span, format!("`{path}`")),
                };
                let given = self.operands(args, |cx, i, e| if i + 1 == args.len() { cx.view(e) } else { cx.val(e) })?;
                let (input, seed) = (given.last().unwrap(), if args.len() == 2 { &given[0] } else { "0" });
                format!("rs.xxh3_{width}({seed}, {input})")
            }
            "new" if args.is_empty() => "rs.XxHash3.new(0)".into(),
            "default" if args.is_empty() && !path.contains("SecretBuffer") => "rs.XxHash3.new(0)".into(),
            "with_seed" => format!("rs.XxHash3.new({})", self.val(args[0])?),
            // The secret and the seed that `SecretBuffer::default` has.
            "new"
                if self.lookup_call(self.peel(args[0])).is_some_and(|c| c.1.is_empty() && c.0.ends_with("default")) =>
            {
                "rs.XxHash3.new(0)".into()
            }
            "write" => {
                let input = self.view(args[1])?;
                let hasher = self.mut_place(args[0])?;
                self.push(format!("rs.XxHash3.write(mut {hasher}, {input})"));
                "()".into()
            }
            "write_u8" | "write_u16" | "write_u32" | "write_u64" | "write_usize" => {
                let x = self.val(args[1])?;
                let of = self.et(args[1]);
                let out = self.temp("bytes", "Vec<u8>", "[]");
                let line = self.write_pod(of, &x, &out, span)?;
                self.push(line);
                let hasher = self.mut_place(args[0])?;
                self.push(format!("rs.XxHash3.write(mut {hasher}, {out})"));
                "()".into()
            }
            "finish_128" => format!("rs.XxHash3.finish_128({})", self.place(args[0])?),
            "finish" => {
                let of = self.et(args[0]).peel_refs();
                let ty::Adt(def, _) = of.kind() else { return Ok(None) };
                if !self.tr.path(def.did()).contains("3_64") {
                    return no(span, format!("`{path}`"));
                }
                format!("rs.XxHash3.finish_64({})", self.place(args[0])?)
            }
            "clone" | "oneshot_with_seed_and_secret" => return Ok(None),
            _ => return no(span, format!("`{path}`")),
        }))
    }

    fn byte_text_call(&mut self, name: &str, args: &[ExprId], span: Span) -> R<Option<String>> {
        let method = name.rsplit("::").next().unwrap();
        Ok(Some(match (name, args) {
            ("BStr::new" | "ByteSlice::as_bstr" | "ByteSlice::as_bytes" | "BString::as_slice", &[x]) => {
                if self.is_no_bytes(x) {
                    return Ok(Some(self.no_bytes()));
                }
                self.seen_bytes(x)?
            }
            ("ByteSlice::find" | "ByteSlice::rfind" | "ByteSlice::contains_str", &[x, part])
                if self.et(part).is_ref() =>
            {
                let texts = self.operands(&[x, part], |cx, _, e| cx.seen_bytes(e))?;
                let (x, part) = (&texts[0], &texts[1]);
                match method {
                    "find" => format!("rs.find_bytes({x}, {part})"),
                    "rfind" => format!("std.bytes.rfind({x}, {part})"),
                    _ => format!("(rs.find_bytes({x}, {part}) is .Some(_))"),
                }
            }
            ("ByteSlice::find_byte" | "ByteSlice::rfind_byte", &[x, byte]) => {
                let texts = self.operands(&[x, byte], |cx, i, e| if i == 0 { cx.seen_bytes(e) } else { cx.val(e) })?;
                let of = if method == "find_byte" { "find_byte_opt" } else { "rfind_byte" };
                format!("std.bytes.{of}({}, {})", texts[0], unsuffixed(&texts[1]))
            }
            ("DerefMut::deref_mut", &[x]) => self.mut_place(x)?,
            (_, &[parts]) if method == "concat" => {
                let list = self.peel(parts);
                let ExprKind::Array { fields } = &self.thir.clone()[list].kind else {
                    return no(span, "`bstr::concat` of a list from elsewhere");
                };
                let texts = self.operands(fields, |cx, _, e| cx.seen_bytes(e))?;
                let out = self.temp("list", "Vec<u8>", "[]");
                for part in texts {
                    self.push(format!("{out}.push_bytes({part})"));
                }
                format!("move {out}")
            }
            _ => return Ok(None),
        }))
    }
}
