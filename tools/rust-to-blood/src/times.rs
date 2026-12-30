//! Times, and what programs ask of files beyond their contents: open options,
//! permissions, links and the numbers of `MetadataExt`.
//! A `Duration` and an `Instant` are nanoseconds in a `u64`, a `SystemTime`
//! those since 1970 in an `i64`, as Blood's own `Timestamp` has them.

use rustc_hir::def_id::DefId;
use rustc_middle::thir::{ExprId, ExprKind};
use rustc_middle::ty::consts::ConstExt;
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;

use crate::exprs::{Cx, atom};
use crate::tr::{R, Tr, no};

impl<'tcx> Tr<'tcx> {
    /// Whether this is one of the types that count nanoseconds.
    pub fn is_time(&self, t: Ty<'tcx>) -> bool {
        self.adt_is(t, "Duration") || self.adt_is(t, "Instant") || self.adt_is(t, "SystemTime")
    }

    /// A constant `Duration` or `SystemTime`.
    pub fn constant_time(&mut self, value: ty::Value<'tcx>, span: Span) -> R<Option<String>> {
        if !self.is_time(value.ty) {
            return Ok(None);
        }
        // Seconds and nanoseconds, below the types that hold them.
        let mut numbers = Vec::new();
        let mut left = vec![value];
        while let Some(value) = left.pop() {
            match value.ty.kind() {
                ty::Int(_) | ty::Uint(_) => numbers.push(value.valtree.to_leaf()),
                ty::Pat(inner, _) => left.push(ty::Value { ty: *inner, valtree: value.valtree }),
                _ => left.extend(value.to_branch().iter().rev().map(|c| c.to_value())),
            }
        }
        let [seconds, more] = numbers[..] else { return no(span, format!("a constant `{}`", value.ty)) };
        let seconds = seconds.to_bits_unchecked() as u64;
        let more = more.to_bits_unchecked() as u64;
        let far = || (span, "a constant time that nanoseconds in 64 bits can't hold".to_owned());
        Ok(Some(if self.adt_is(value.ty, "SystemTime") {
            let ns = (seconds as i64).checked_mul(1_000_000_000).and_then(|n| n.checked_add_unsigned(more));
            format!("{}i64", ns.ok_or_else(far)?)
        } else {
            let ns = seconds.checked_mul(1_000_000_000).and_then(|n| n.checked_add(more));
            format!("{}u64", ns.ok_or_else(far)?)
        }))
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// Arithmetic on times.
    pub fn time_sum(&mut self, name: &str, given: [(&str, Ty<'tcx>); 2], output: Ty<'tcx>, span: Span) -> R<String> {
        let [(a, l), (b, r)] = given;
        let is = |t: Ty<'tcx>, name: &str| self.tr.adt_is(t, name);
        let method = name.split_once("::").map_or(name, |n| n.1).trim_end_matches("_assign");
        Ok(match method {
            "add" if is(l, "SystemTime") => format!("rs.later({a}, {b})"),
            "sub" if is(l, "SystemTime") && is(r, "Duration") => format!("rs.earlier({a}, {b})"),
            // Rust gives zero for an earlier `Instant`.
            "sub" if is(l, "Instant") && is(r, "Instant") => format!("std.u64.saturating_sub({a}, {b})"),
            "add" => format!("rs.duration_sum({a}, {b})"),
            "sub" if is(l, "Duration") => format!("rs.duration_less({a}, {b})"),
            "mul" if is(l, "Duration") => format!("rs.duration_times({a}, {b})"),
            "mul" if is(output, "Duration") => format!("rs.duration_times({b}, {a})"),
            "div" if is(l, "Duration") => format!("rs.duration_part({a}, {b})"),
            _ => return no(span, format!("`{name}` on time")),
        })
    }

    /// A method of `OpenOptions` that returns the same `&mut OpenOptions`: its place.
    pub fn options_step(&mut self, name: &str, args: &[ExprId]) -> R<Option<String>> {
        let Some((_, option)) = name.split_once("::").filter(|n| matches!(n.0, "OpenOptions" | "OpenOptionsExt"))
        else {
            return Ok(None);
        };
        if !matches!(
            option,
            "read" | "write" | "append" | "truncate" | "create" | "create_new" | "mode" | "custom_flags"
        ) {
            return Ok(None);
        }
        let place = self.mut_place(args[0])?;
        let x = self.val(args[1])?;
        self.push(format!("{place}.{option} = {x}"));
        Ok(Some(place))
    }

    /// Methods of a `File` beside those that move its contents.
    pub fn more_of_a_file(&mut self, method: &str, args: &[ExprId]) -> R<Option<String>> {
        let x = self.owner(args[0])?;
        Ok(Some(match (method, args.len()) {
            ("set_modified", 2) => {
                let at = self.val(args[1])?;
                self.needs.insert("std.sys.Fs");
                format!("rs.File.set_modified({x}, {at})")
            }
            ("set_permissions", 2) => {
                let mode = self.val(args[1])?;
                let mode = mode.trim_start_matches("move ");
                self.needs.insert("std.os.Libc");
                format!("rs.File.set_permissions({x}, {mode})")
            }
            ("set_times", 2) => {
                let times = self.val(args[1])?;
                self.needs.insert("std.sys.Fs");
                format!("rs.File.set_times({x}, {times})")
            }
            ("read", 2) => {
                let into = self.mut_place(args[1])?;
                let into = if into.ends_with(']') { into } else { format!("{into}[..]") };
                self.needs.insert("std.sys.Fs");
                format!("rs.File.read({x}, mut {into})")
            }
            ("sync_all", 1) => {
                self.needs.insert("std.sys.Fs");
                format!("rs.File.sync_all({x})")
            }
            ("write_at", 3) => {
                let texts =
                    self.operands(&args[1..], |cx, _, e| if cx.et(e).is_ref() { cx.bytes_of(e) } else { cx.val(e) })?;
                self.needs.insert("std.sys.Fs");
                format!("rs.File.write_at({x}, {}, {})", texts[0], texts[1])
            }
            ("read_at", 3) => {
                let into = self.mut_place(args[1])?;
                let at = self.val(args[2])?;
                let into = if into.ends_with(']') { into } else { format!("{into}[..]") };
                self.needs.insert("std.sys.Fs");
                format!("rs.File.read_at({x}, mut {into}, {at})")
            }
            _ => return Ok(None),
        }))
    }

    /// Functions on files that are passed by their name.
    pub fn host_item(&mut self, def: DefId, name: &str, args: &[(String, Ty<'tcx>)], span: Span) -> R<Option<String>> {
        let [(x, t)] = args else { return Ok(None) };
        if self.tr.tcx.crate_name(def.krate) != rustc_span::sym::std {
            return Ok(None);
        }
        Ok(Some(match name {
            "File::open"
            | "File::create"
            | "File::create_new"
            | "fs::read"
            | "fs::read_to_string"
            | "fs::metadata"
            | "fs::symlink_metadata"
            | "fs::read_dir"
            | "fs::remove_file"
            | "fs::remove_dir_all"
            | "fs::create_dir"
            | "fs::create_dir_all" => {
                let bytes = self.name_bytes(x, *t, span)?;
                self.needs.insert("std.sys.Fs");
                format!("rs.{}({bytes})", name.trim_start_matches("fs::").replace("::", "."))
            }
            "Metadata::is_file" | "Metadata::is_dir" | "Metadata::len" => {
                format!("rs.{}({})", name.replace("::", "."), x.trim_start_matches("move "))
            }
            _ => return Ok(None),
        }))
    }

    pub fn time_call(&mut self, name: &str, args: &[ExprId], output: Ty<'tcx>, span: Span) -> R<Option<String>> {
        let of = args.first().map(|&a| self.et(a).peel_refs());
        let is = |cx: &Self, name: &str| of.is_some_and(|t| cx.tr.adt_is(t, name));
        let (owner, method) = name.split_once("::").unwrap_or(("", name));
        macro_rules! texts {
            () => {
                self.operands(args, |cx, _, e| if cx.et(e).is_ref() { cx.steady(e) } else { cx.val(e) })?
            };
        }
        Ok(Some(match (owner, method) {
            ("Duration", "from_nanos") => self.val(args[0])?,
            ("Duration", "new") => format!("rs.duration({})", texts!().join(", ")),
            ("Duration", "as_secs") => format!("{} / 1000000000", atom(&texts!()[0])),
            ("Duration", "as_millis") => format!("rs.U128.from({} / 1000000)", atom(&texts!()[0])),
            ("Duration", "as_micros") => format!("rs.U128.from({} / 1000)", atom(&texts!()[0])),
            ("Duration", "subsec_nanos") => format!("({} % 1000000000).to_u32()", atom(&texts!()[0])),
            ("Duration", "subsec_micros") => format!("({} % 1000000000 / 1000).to_u32()", atom(&texts!()[0])),
            ("Duration", "subsec_millis") => format!("({} % 1000000000 / 1000000).to_u32()", atom(&texts!()[0])),
            ("Duration", "is_zero") => format!("{} == 0", atom(&texts!()[0])),
            ("Duration", "saturating_sub") | ("Instant", "saturating_duration_since" | "duration_since") => {
                format!("std.u64.saturating_sub({})", texts!().join(", "))
            }
            ("Duration" | "Instant", "checked_sub") => {
                let texts = texts!();
                let shown = self.tr.ty(output, span)?;
                let (a, b) = (self.temp("time", "u64", &texts[0]), self.temp("by", "u64", &texts[1]));
                self.temp("less", &shown, &format!("if {a} >= {b} {{ .Some({a} - {b}) }} else {{ .None }}"))
            }
            ("SystemTime", "checked_add") => format!(".Some(rs.later({}))", texts!().join(", ")),
            ("SystemTime", "checked_sub") => format!(".Some(rs.earlier({}))", texts!().join(", ")),
            ("Duration" | "Instant", "checked_add") => {
                let texts = texts!();
                format!(".Some(rs.duration_sum({}, {}))", texts[0], texts[1])
            }
            ("SystemTime", "duration_since") => format!("rs.duration_since({})", texts!().join(", ")),
            ("SystemTime", "elapsed") => {
                self.needs.insert("std.sys.Clock");
                format!("rs.duration_since(std.sys.Clock.wall().ns, {})", texts!()[0])
            }
            ("SystemTimeError", "duration") => format!("{}.ahead", atom(&texts!()[0])),
            (_, "mtime" | "mtime_nsec" | "ctime" | "ctime_nsec") if is(self, "Metadata") => {
                let field = if method.starts_with('m') { "modified" } else { "changed" };
                let part = if method.ends_with("nsec") { "rem_floor" } else { "div_floor" };
                format!("std.i64.{part}({}.{field}, 1000000000)", atom(&texts!()[0]))
            }
            (_, "ino" | "dev" | "nlink" | "mode" | "size") if owner == "MetadataExt" && is(self, "Metadata") => {
                let field = match method {
                    "ino" => "inode",
                    "dev" => "device",
                    "nlink" => "links",
                    other => other,
                };
                format!("{}.{field}", atom(&texts!()[0]))
            }
            ("Metadata", "file_type") => format!("{}.kind", atom(&texts!()[0])),
            ("Metadata", "is_symlink") => format!("{}.kind is .Symlink", atom(&texts!()[0])),
            ("FileTimes", "new") => "rs.FileTimes {}".into(),
            ("FileTimes", "set_modified" | "set_accessed") => {
                let texts = texts!();
                let shown = self.tr.ty(output, span)?;
                let times = self.temp("times", &shown, &texts[0]);
                let field = method.trim_start_matches("set_");
                self.push(format!("{times}.{field} = .At {{ value: std.time.Timestamp {{ ns: {} }} }}", texts[1]));
                times
            }
            ("functions" | "thread", "sleep") => {
                let time = texts!().remove(0);
                self.needs.insert("std.sys.Clock");
                self.push(format!("std.time.sleep(std.time.nanos({time}))"));
                "()".into()
            }
            ("PermissionsExt", "from_mode") => self.val(args[0])?,
            ("PermissionsExt", "set_mode") if is(self, "Permissions") => {
                let place = self.mut_place(args[0])?;
                let mode = self.val(args[1])?;
                self.push(format!("{place} = {}", mode.trim_start_matches("move ")));
                "()".into()
            }
            ("Permissions", "readonly") => format!("{} & 146 == 0", atom(&texts!()[0])),
            ("fs", "set_permissions") => {
                let name = self.name_of(args[0])?;
                let name = if self.effects(args[1]) { self.temp("name", "[u8]", &name) } else { name };
                let mode = self.val(args[1])?;
                let mode = mode.trim_start_matches("move ");
                self.needs.insert("rs.Mode");
                format!("rs.set_permissions({name}, {mode})")
            }
            ("fs", "copy") => {
                let names = self.name_args(args, |cx, _, e| cx.name_of(e))?;
                self.needs.insert("std.sys.Fs");
                self.needs.insert("std.os.Libc");
                format!("rs.copy({})", names.join(", "))
            }
            ("fs", "remove_dir") => {
                let name = self.name_of(args[0])?;
                self.needs.insert("std.sys.Fs");
                format!("rs.remove_dir({name})")
            }
            (_, "is_fifo" | "is_socket" | "is_block_device" | "is_char_device") if owner == "FileTypeExt" => {
                // Blood's kind has one name for them all, so the mode is asked.
                let mut of = self.borrowed_arg(args[0]);
                while let ExprKind::Deref { arg } | ExprKind::Borrow { arg, .. } = &self.thir[of].kind {
                    of = self.peel(*arg);
                }
                let Some((_, whole)) = self.lookup_call(of).filter(|(name, _)| name == "Metadata::file_type") else {
                    return no(span, format!("`{name}` of what is not `file_type()`"));
                };
                let x = self.steady(whole[0])?;
                let kind = match method {
                    "is_fifo" => 0o010000,
                    "is_socket" => 0o140000,
                    "is_block_device" => 0o060000,
                    _ => 0o020000,
                };
                format!("{}.mode & {} == {kind}", atom(&x), 0o170000)
            }
            ("fs", "hard_link") => {
                let names = self.name_args(args, |cx, _, e| cx.name_of(e))?;
                self.needs.insert("std.sys.Fs");
                format!("rs.hard_link({})", names.join(", "))
            }
            ("path", "absolute") => {
                let name = self.name_of(args[0])?;
                self.needs.insert("std.sys.Fs");
                format!("rs.absolute({name})")
            }
            ("OpenOptions", "new") | ("File", "options") => "rs.OpenOptions {}".into(),
            ("OpenOptions", "open") => {
                let options = self.mut_place(args[0])?;
                let name = self.name_of(args[1])?;
                self.needs.insert("std.os.Libc");
                format!("rs.OpenOptions.open({options}, {name})")
            }
            ("functions" | "thread", "available_parallelism") => {
                self.needs.insert("std.os.Libc");
                let shown = self.tr.ty(self.tr.tcx.types.usize, span)?;
                let count = self.temp("count", &shown, "std.os.cpu_count()");
                format!(".Ok({count})")
            }
            ("Command", "get_program") => format!("{}.argv[0][..]", atom(&texts!()[0])),
            _ => return Ok(None),
        }))
    }
}
