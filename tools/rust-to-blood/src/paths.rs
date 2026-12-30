//! Paths, files, the environment and `std::io::Error`.
//!
//! A `PathBuf` holds Blood's `OsPath`, and compares by component as Rust's does.
//! An `OsString` is a `Vec<u8>`. A `&Path` or `&OsStr` is a slice of bytes.
use crate::exprs::{Cx, atom};
use crate::iters::{Pipe, Src};
use crate::tr::{R, Tr, no};
use rustc_hir::def_id::DefId;
use rustc_middle::thir::ExprId;
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;

/// The kinds of type that are names of files.
#[derive(Clone, Copy, PartialEq)]
pub enum Named {
    Path,
    PathBuf,
    OsStr,
    OsString,
    /// Those of `bstr`: bytes too, with a `Debug` of their own.
    BStr,
    BString,
}

impl Named {
    /// Whether Blood has it as `[u8]`.
    pub fn is_bytes(self) -> bool {
        matches!(self, Named::OsStr | Named::BStr)
    }
}

impl<'tcx> Tr<'tcx> {
    pub fn named(&self, t: Ty<'tcx>) -> Option<Named> {
        let ty::Adt(def, args) = t.kind() else { return None };
        Some(match self.path(def.did()).as_str() {
            // An owned name, since shared ones never change.
            "std::boxed::Box" | "std::sync::Arc" | "std::rc::Rc" => match self.named(args.type_at(0))? {
                Named::Path => Named::PathBuf,
                Named::OsStr => Named::OsString,
                _ => return None,
            },
            "std::path::Path" => Named::Path,
            "std::path::PathBuf" => Named::PathBuf,
            "std::ffi::OsStr" => Named::OsStr,
            "std::ffi::OsString" => Named::OsString,
            "bstr::BStr" => Named::BStr,
            "bstr::BString" => Named::BString,
            _ => return None,
        })
    }

    pub fn is_unsized_name(&self, t: Ty<'tcx>) -> bool {
        matches!(self.named(t), Some(Named::Path | Named::OsStr | Named::BStr))
    }

    /// What a `Cow` may borrow.
    pub fn cow_of(&self, t: Ty<'tcx>) -> Option<Ty<'tcx>> {
        match t.kind() {
            ty::Adt(_, args) if self.adt_is(t, "Cow") => args.types().next(),
            _ => None,
        }
    }

    pub fn holds_cow(&self, t: Ty<'tcx>) -> bool {
        t.walk().any(|a| a.as_type().is_some_and(|t| self.cow_of(t).is_some()))
    }

    /// Whether this is a struct with a `Cow` in it, or in a struct in it.
    pub fn keeps_cow(&self, t: Ty<'tcx>) -> bool {
        matches!(t.kind(), ty::Adt(def, args) if def.is_struct() && def.did().is_local() && {
            def.all_fields().any(|f| {
                let of = self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args));
                self.cow_of(of).is_some() || self.keeps_cow(of)
            })
        })
    }

    pub fn is_io_error(&self, t: Ty<'tcx>) -> bool {
        matches!(t.kind(), ty::Adt(def, _) if self.path(def.did()) == "std::io::Error")
    }

    /// The types of this module other than `Cow`.
    pub fn file_type(&self, path: &str) -> Option<&'static str> {
        Some(match path {
            "std::path::PathBuf" => "rs.PathBuf",
            // A finder is what it looks for.
            "std::ffi::OsString" | "bstr::BString" | "memchr::memmem::Finder" => "Vec<u8>",
            "std::path::Component" => "rs.Component",
            "std::path::PrefixComponent" => "rs.PrefixComponent",
            "std::path::Prefix" => "rs.Prefix",
            "std::path::StripPrefixError" => "rs.StripPrefixError",
            "std::path::Display" | "std::ffi::os_str::Display" => "[u8]",
            "std::io::Error" => "rs.IoError",
            "std::io::ErrorKind" => "rs.ErrorKind",
            "std::env::VarError" => "rs.VarError",
            "std::fs::Metadata" => "rs.Metadata",
            "std::fs::FileType" => "std.sys.FileKind",
            "std::fs::DirEntry" => "rs.DirEntry",
            "std::fs::ReadDir" => "rs.IntoIter<Result<rs.DirEntry, rs.IoError>>",
            _ => return crate::outside::outside_type(path),
        })
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// The bytes of a file name, or of text that is used as one.
    pub fn name_bytes(&mut self, x: &str, t: Ty<'tcx>, span: Span) -> R<String> {
        let x = x.trim_start_matches("move ");
        let of = t.peel_refs();
        if of.is_str() || self.tr.adt_is(of, "String") {
            return Ok(format!("rs.bytes({x})"));
        }
        if let Some(inner) = self.tr.cow_of(of) {
            let x = self.named_value(x, of, span)?;
            let view = self.cow_view(inner, &x);
            return Ok(if inner.is_str() { format!("rs.bytes({view})") } else { view });
        }
        if self.tr.adt_is(of, "Component") {
            let x = self.named_value(x, of, span)?;
            return Ok(format!("rs.Component.view({x})"));
        }
        if ["TempDir", "TempPath", "NamedTempFile"].iter().any(|n| self.tr.adt_is(of, n)) {
            // It would be gone before its name is used.
            if !self.is_path(x) {
                return no(span, format!("the name of a `{of}` that is made here"));
            }
            return Ok(format!("rs.PathBuf.view({x}.path)"));
        }
        match self.tr.named(of) {
            Some(Named::Path | Named::OsStr | Named::BStr) => Ok(x.to_owned()),
            Some(Named::PathBuf) => {
                let x = self.named_value(x, of, span)?;
                Ok(format!("rs.PathBuf.view({x})"))
            }
            Some(Named::OsString | Named::BString) => {
                let x = self.named_value(x, of, span)?;
                Ok(format!("{x}[..]"))
            }
            // Compared with a `BString`, or put into one.
            None if self.tr.adt_is(of, "Vec") || of.is_slice() || of.is_array() => {
                let x = self.named_value(x, t, span)?;
                Ok(if of.is_slice() { x } else { format!("{x}[..]") })
            }
            None => no(span, format!("`{t}` as the name of a file")),
        }
    }

    /// A view needs a variable that stays.
    fn named_value(&mut self, x: &str, t: Ty<'tcx>, span: Span) -> R<String> {
        if self.is_path(x) { Ok(x.to_owned()) } else { self.hold(x, t, "name", span) }
    }

    fn name_arg(&mut self, e: ExprId) -> R<String> {
        let (span, t) = (self.span(e), self.et(e));
        let x = if t.peel_refs().is_str() { self.view(e)? } else { self.place(e)? };
        self.name_bytes(&x, t, span)
    }

    /// Texts of arguments that are all slices of bytes, evaluated in their order.
    pub fn name_args(&mut self, args: &[ExprId], f: impl Fn(&mut Self, usize, ExprId) -> R<String>) -> R<Vec<String>> {
        let mut texts: Vec<String> = Vec::new();
        for (i, &e) in args.iter().enumerate() {
            let (lines, text) = self.buffer(|cx| f(cx, i, e))?;
            if !lines.is_empty() {
                for earlier in &mut texts {
                    if !self.is_path(earlier) {
                        *earlier = self.temp("name", "[u8]", earlier);
                    }
                }
                self.out.extend(lines);
            }
            texts.push(text);
        }
        Ok(texts)
    }

    pub fn cow_view(&self, inner: Ty<'tcx>, x: &str) -> String {
        match self.tr.named(inner) {
            _ if inner.is_str() => format!("rs.CowStr.view({x})"),
            Some(Named::Path) => format!("rs.Cow.path({x})"),
            _ => format!("rs.Cow.items({x})"),
        }
    }

    /// `Cow::from`
    pub fn cow_from(&mut self, x: &str, from: Ty<'tcx>, to: Ty<'tcx>, span: Span) -> R<String> {
        let inner = self.tr.cow_of(to).unwrap();
        let shown = self.tr.ty(to, span)?;
        if from == to {
            return Ok(x.to_owned());
        }
        let of = from.peel_refs();
        let fits = |a: Ty<'tcx>| match self.tr.named(inner) {
            Some(Named::Path) => matches!(self.tr.named(a), Some(Named::Path | Named::PathBuf)),
            Some(_) => matches!(self.tr.named(a), Some(Named::OsStr | Named::OsString)),
            None if inner.is_str() => a.is_str() || self.tr.adt_is(a, "String"),
            None => matches!(a.kind(), ty::Slice(_) | ty::Array(..)) || self.tr.adt_is(a, "Vec"),
        };
        if !fits(of) {
            return no(span, format!("converting `{from}` to `{to}`"));
        }
        if !from.is_ref() {
            return Ok(format!("{shown}.Owned({x})"));
        }
        let x = if self.tr.named(of) == Some(Named::PathBuf) { self.name_bytes(x, of, span)? } else { x.to_owned() };
        Ok(format!("{shown}.Borrowed({})", self.tr.lent_copy(inner, &x)))
    }

    /// `PathBuf::from` and `OsString::from`
    pub fn name_from(&mut self, x: &str, from: Ty<'tcx>, to: Ty<'tcx>, span: Span) -> R<String> {
        if from == to {
            return Ok(x.to_owned());
        }
        if self.tr.named(to) == Some(Named::BString) && self.tr.adt_is(from, "Vec") {
            return Ok(x.to_owned());
        }
        let bytes = self.name_bytes(x, from, span)?;
        Ok(match self.tr.named(to) {
            Some(Named::PathBuf) => format!("rs.PathBuf.new({bytes})"),
            _ => format!("std.slice.to_vec({bytes})"),
        })
    }

    /// `==`, if one side is a file name or a `Cow`.
    pub fn equal_names(&mut self, ta: Ty<'tcx>, tb: Ty<'tcx>, a: &str, b: &str, span: Span) -> R<Option<String>> {
        let (ca, cb) = (self.tr.cow_of(ta), self.tr.cow_of(tb));
        if ca.is_some() || cb.is_some() {
            let mut side = |inner: Option<Ty<'tcx>>, t: Ty<'tcx>, x: &str| -> R<(Ty<'tcx>, String)> {
                let Some(inner) = inner else { return Ok((t, x.to_owned())) };
                let x = self.named_value(x, t, span)?;
                Ok((inner, self.cow_view(inner, &x)))
            };
            let ((ta, a), (tb, b)) = (side(ca, ta, a)?, side(cb, tb, b)?);
            return self.equal(ta, tb, &a, &b, span).map(Some);
        }
        if self.tr.adt_is(ta, "Component") && self.tr.adt_is(tb, "Component") {
            return Ok(Some(format!("rs.Component.cmp({a}, {b}) == .Equal")));
        }
        let (na, nb) = (self.tr.named(ta), self.tr.named(tb));
        if na.is_none() && nb.is_none() {
            return Ok(None);
        }
        let (a, b) = (self.name_bytes(a, ta, span)?, self.name_bytes(b, tb, span)?);
        let path = |n| matches!(n, Some(Named::Path | Named::PathBuf));
        Ok(Some(if path(na) || path(nb) { format!("rs.Path.eq({a}, {b})") } else { format!("{a} == {b}") }))
    }

    /// `components`, `ancestors` and `iter` of a path.
    pub fn path_parts(&mut self, name: &str, args: &[ExprId], item: Ty<'tcx>) -> R<Option<Pipe<'tcx>>> {
        let call = match name {
            "Path::components" => {
                let p = self.name_arg(args[0])?;
                let p = self.temp("path", "[u8]", &p);
                let at = self.temp("at", "u64", "0");
                format!("rs.Path.next(mut {at}, {p})")
            }
            "Path::ancestors" => {
                let p = self.name_arg(args[0])?;
                let p = self.temp("path", "[u8]", &p);
                let left = self.temp("left", "Option<u64>", &format!(".Some({p}.len())"));
                format!("rs.Path.next_ancestor(mut {left}, {p})")
            }
            _ => return Ok(None),
        };
        Ok(Some(Pipe { src: Src::Local { call }, stages: Vec::new(), item, from: item, live: true }))
    }

    pub fn shows_as_file(&self, t: Ty<'tcx>) -> bool {
        self.tr.cow_of(t).is_some()
            || self.tr.named(t).is_some()
            || self.tr.is_io_error(t)
            || self.tr.adt_is(t, "ErrorKind")
            || self.tr.adt_is(t, "StripPrefixError")
            || self.tr.adt_is(t, "Duration")
            || self.tr.adt_is(t, "SystemTime")
            || self.shows_as_host(t)
    }

    /// The line that appends `{:?}` of such a value.
    pub fn show_file(&mut self, x: &str, t: Ty<'tcx>, alternate: &str, out: &str, span: Span) -> R<String> {
        if let Some(inner) = self.tr.cow_of(t) {
            let x = self.named_value(x, t, span)?;
            let view = self.cow_view(inner, &x);
            return self.debug_line(&view, inner, alternate, out, span);
        }
        if self.tr.named(t).is_some() {
            let bytes = self.name_bytes(x, t, span)?;
            let what = if matches!(self.tr.named(t), Some(Named::BStr | Named::BString)) { "bytes" } else { "name" };
            return Ok(format!("rs.push_debug_{what}(mut {out}, {bytes})"));
        }
        Ok(if self.shows_as_host(t) {
            format!("{}.debug(mut {out}, {x})", self.tr.ty(t, span)?)
        } else if self.tr.adt_is(t, "SystemTime") {
            format!("rs.push_time(mut {out}, {x})")
        } else if self.tr.adt_is(t, "Duration") {
            format!("rs.push_duration(mut {out}, {x})")
        } else if self.tr.is_io_error(t) {
            format!("rs.IoError.debug(mut {out}, {x}, {alternate})")
        } else if self.tr.adt_is(t, "ErrorKind") {
            format!("std.text.push(mut {out}, rs.ErrorKind.name({x}))")
        } else {
            format!("std.text.push(mut {out}, \"StripPrefixError(())\")")
        })
    }

    /// The text that `{}` gives for a value of this module.
    pub fn file_text(&self, x: &str, t: Ty<'tcx>) -> Option<String> {
        let ty::Adt(def, _) = t.kind() else { return None };
        match self.tr.path(def.did()).as_str() {
            "std::path::Display" | "std::ffi::os_str::Display" => Some(format!("rs.lossy({x})")),
            "std::io::Error" => Some(format!("rs.IoError.text({x})")),
            "std::env::JoinPathsError" => Some("\"path segment contains separator `:`\"".into()),
            "std::process::ExitStatus" => Some(format!("rs.ExitStatus.text({x})")),
            "std::path::StripPrefixError" => Some("\"prefix not found\"".into()),
            "std::time::SystemTimeError" => Some("\"second time provided was later than self\"".into()),
            _ => None,
        }
    }

    /// `Option<str>` in a variable, seen as `Option<&str>`.
    fn text_if_valid(&mut self, bytes: &str) -> String {
        let text = self.checked_text("Option<str>", ".None", &format!("rs.valid_text({bytes})"));
        format!("rs.text_view({text})")
    }

    pub fn file_call(&mut self, def: DefId, args: &[ExprId], output: Ty<'tcx>, span: Span) -> R<Option<String>> {
        let name = self.std_name(def);
        let first = args.first().map(|&a| self.et(a));
        let of = first.map(|t| t.peel_refs());
        let named = of.and_then(|t| self.tr.named(t));
        let out = output.peel_refs();
        let (owner, method) = name.split_once("::").unwrap_or(("", &name));
        let path = self.tr.path(def);
        // The bytes of each argument that is a file name.
        macro_rules! names {
            () => {
                self.name_args(args, |cx, _, e| cx.name_arg(e))?
            };
        }
        macro_rules! fs {
            ($text:expr) => {{
                self.needs.insert("std.sys.Fs");
                $text
            }};
        }
        let bytes = matches!(named, Some(Named::BStr | Named::BString));
        Ok(Some(match (owner, method) {
            // To `Vec<u8>` and `[u8]`, which they are in Blood.
            ("Deref", "deref") if bytes => self.place(self.borrowed_arg(args[0]))?,
            ("AsRef" | "Borrow", _) if bytes && self.tr.named(out).is_none() => {
                if !out.is_slice() {
                    return no(span, format!("`{name}` to `{output}`"));
                }
                self.name_arg(args[0])?
            }
            ("BString", "new") | ("Default", "default") if self.tr.named(output) == Some(Named::BString) => "[]".into(),
            ("BString", "from") => {
                let x = self.val(args[0])?;
                self.name_from(&x, self.et(args[0]), output, span)?
            }
            ("Deref" | "AsRef" | "Borrow", "deref" | "as_ref" | "borrow")
                if named.is_some() || self.tr.is_unsized_name(out) =>
            {
                if self.tr.named(out).is_none() {
                    return no(span, format!("`{name}` to `{output}`"));
                }
                self.name_arg(args[0])?
            }
            ("Path" | "OsStr", "new") => self.name_arg(args[0])?,
            ("PathBuf", "new") => "rs.PathBuf.new([])".into(),
            ("OsString", "new") => "[]".into(),
            ("ToOwned" | "Clone", _) if self.tr.is_unsized_name(of.unwrap_or(output)) && !output.is_ref() => {
                let bytes = self.name_arg(args[0])?;
                match named {
                    Some(Named::Path) => format!("rs.PathBuf.new({bytes})"),
                    _ => format!("std.slice.to_vec({bytes})"),
                }
            }
            ("OsStrExt", "from_bytes") | ("OsStringExt", "from_vec") => self.val(args[0])?,
            ("OsStringExt", "into_vec") | ("OsString", "into_encoded_bytes") => self.val(args[0])?,
            ("OsString", "into_string") => {
                let x = self.val(args[0])?;
                format!("rs.into_text({x})")
            }
            ("PathBuf", "push") => {
                let place = self.mut_place(args[0])?;
                let x = self.name_arg(args[1])?;
                self.push(format!("rs.PathBuf.push(mut {place}, {x})"));
                "()".into()
            }
            ("OsString", "push") => {
                let place = self.mut_place(args[0])?;
                let x = self.name_arg(args[1])?;
                self.push(format!("{place}.push_bytes({x})"));
                "()".into()
            }
            ("PathBuf", "add_extension") => {
                let place = self.mut_place(args[0])?;
                let x = self.name_arg(args[1])?;
                format!("rs.PathBuf.add_extension(mut {place}, {x})")
            }
            ("PathBuf", "pop") => {
                let place = self.mut_place(args[0])?;
                format!("rs.PathBuf.pop(mut {place})")
            }
            ("PrefixComponent", "kind") => format!("{}.kind", atom(&self.place(args[0])?)),
            ("Metadata", "is_file" | "is_dir" | "len") | ("DirEntry", "file_type" | "file_name" | "path") => {
                format!("rs.{owner}.{method}({})", self.steady(args[0])?)
            }
            ("FileType", "is_file" | "is_dir" | "is_symlink") => {
                let kind = match method {
                    "is_file" => "File",
                    "is_dir" => "Dir",
                    _ => "Symlink",
                };
                format!("{} is .{kind}", atom(&self.val(args[0])?))
            }
            ("fs", "write") if path.starts_with("std::fs") => {
                let texts = self.name_args(args, |cx, i, e| {
                    if i == 0 {
                        return cx.name_arg(e);
                    }
                    let x = cx.steady(e)?;
                    let of = cx.et(e).peel_refs();
                    if of.is_str() || cx.tr.adt_is(of, "String") {
                        Ok(format!("rs.bytes({x})"))
                    } else if matches!(of.kind(), ty::Slice(_) | ty::Array(..)) || cx.tr.adt_is(of, "Vec") {
                        Ok(format!("{x}[..]"))
                    } else {
                        no(span, format!("writing `{of}` to a file"))
                    }
                })?;
                fs!(format!("rs.write({})", texts.join(", ")))
            }
            (
                "fs",
                "read" | "read_to_string" | "create_dir" | "create_dir_all" | "remove_dir_all" | "remove_file"
                | "metadata" | "symlink_metadata" | "read_dir",
            ) if path.starts_with("std::fs") => fs!(format!("rs.{method}({})", names!()[0])),
            ("env", "temp_dir") => {
                self.needs.insert("std.sys.Env");
                "rs.temp_dir()".into()
            }
            ("env", "current_dir") => fs!("rs.current_dir()".into()),
            ("env", "var_os") if of.is_some_and(|t| t.is_str()) => {
                self.needs.insert("std.sys.Env");
                format!("rs.var_os({})", self.view(args[0])?)
            }
            ("env", "var") if of.is_some_and(|t| t.is_str()) => {
                self.needs.insert("std.sys.Env");
                format!("rs.env_var({})", self.view(args[0])?)
            }
            ("Error", "raw_os_error") if of.is_some_and(|t| self.tr.is_io_error(t)) => {
                format!("rs.IoError.code({})", self.view(args[0])?)
            }
            ("Error", "from_raw_os_error") => format!("rs.IoError.Os({})", self.val(args[0])?),
            ("process", "id") => {
                self.needs.insert("std.sys.Process");
                "std.sys.Process.pid()".into()
            }
            ("Error", "kind") if of.is_some_and(|t| self.tr.is_io_error(t)) => {
                format!("rs.IoError.kind({})", self.steady(args[0])?)
            }
            _ if name_function(owner, method) => {
                let bytes = names!();
                self.name_call(owner, method, &bytes)
            }
            _ => return Ok(None),
        }))
    }

    /// A function of file names alone, on their bytes.
    fn name_call(&mut self, owner: &str, method: &str, x: &[String]) -> String {
        let all = x.join(", ");
        match (owner, method) {
            ("Path", "to_path_buf") => format!("rs.PathBuf.new({all})"),
            (_, "to_os_string" | "into_os_string") => format!("std.slice.to_vec({all})"),
            (_, "to_str") => self.text_if_valid(&all),
            (_, "to_string_lossy") => format!("rs.from_utf8_lossy({all})"),
            (_, "len") => format!("{}.len()", atom(&all)),
            (_, "is_empty") => format!("{}.len() == 0", atom(&all)),
            (_, "is_absolute") => format!("rs.Path.has_root({all})"),
            (_, "is_relative") => format!("!rs.Path.has_root({all})"),
            (_, "exists" | "is_file" | "is_dir" | "metadata" | "symlink_metadata" | "read_dir") => {
                self.needs.insert("std.sys.Fs");
                let place =
                    if matches!(method, "metadata" | "symlink_metadata" | "read_dir") { "rs" } else { "rs.Path" };
                format!("{place}.{method}({all})")
            }
            (_, "as_os_str" | "as_path" | "display" | "as_encoded_bytes" | "as_bytes") => all,
            _ => format!("rs.Path.{method}({all})"),
        }
    }

    /// The same for a function that is passed by its name.
    pub fn name_item(&mut self, name: &str, args: &[(String, Ty<'tcx>)], span: Span) -> R<Option<String>> {
        let (owner, method) = name.split_once("::").unwrap_or(("", name));
        if !name_function(owner, method) {
            return Ok(None);
        }
        let bytes = args.iter().map(|(x, t)| self.name_bytes(x, *t, span)).collect::<R<Vec<_>>>()?;
        Ok(Some(self.name_call(owner, method, &bytes)))
    }
}

fn name_function(owner: &str, method: &str) -> bool {
    match owner {
        "Path" => matches!(
            method,
            "to_path_buf"
                | "as_os_str"
                | "display"
                | "to_str"
                | "to_string_lossy"
                | "parent"
                | "file_name"
                | "extension"
                | "file_stem"
                | "has_root"
                | "is_absolute"
                | "is_relative"
                | "join"
                | "with_extension"
                | "with_file_name"
                | "starts_with"
                | "ends_with"
                | "strip_prefix"
                | "exists"
                | "is_file"
                | "is_dir"
                | "metadata"
                | "symlink_metadata"
                | "read_dir"
        ),
        "PathBuf" => matches!(method, "as_path" | "into_os_string"),
        "OsStr" => matches!(
            method,
            "to_os_string" | "display" | "to_str" | "to_string_lossy" | "as_encoded_bytes" | "len" | "is_empty"
        ),
        "OsString" | "Component" => method == "as_os_str",
        "OsStrExt" => method == "as_bytes",
        _ => false,
    }
}

impl<'tcx> Tr<'tcx> {
    /// A `Cow` owns what it borrows here.
    pub fn lent_copy(&self, inner: Ty<'tcx>, x: &str) -> String {
        match self.named(inner) {
            _ if inner.is_str() && x.starts_with('"') => x.to_owned(),
            _ if inner.is_str() => format!("rs.own_text({x})"),
            Some(Named::Path) => format!("rs.PathBuf.new({x})"),
            _ => format!("std.slice.to_vec({x})"),
        }
    }
}
