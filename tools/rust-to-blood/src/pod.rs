//! `bytemuck`: values as their bytes in memory, and back.
//!
//! Blood shows no value's bytes, so functions written for each type read and
//! write its fields where rustc's layout has them, in little-endian order as on
//! every system that Bald is built for. The bytes are a copy. Whether bytes are
//! aligned for a type can't be known in Blood, so a cast that asks is refused,
//! unless the program has a copy ready for bytes that are not.
use crate::exprs::{Clo, Cx, atom, braces};
use crate::tr::{FnOut, R, Tr, no, unsuffixed};
use rustc_middle::thir::{ExprId, ExprKind, PatKind};
use rustc_middle::ty::consts::ConstExt;
use rustc_middle::ty::{self, GenericArgsRef, Ty};
use rustc_span::Span;

impl<'tcx> Tr<'tcx> {
    fn size_align(&self, t: Ty<'tcx>, span: Span) -> R<(u64, u64)> {
        match self.tcx.layout_of(self.env().as_query_input(t)) {
            Ok(layout) => Ok((layout.size.bytes(), layout.align.abi.bytes())),
            Err(_) => no(span, format!("the layout of `{t}`")),
        }
    }

    /// The fields of a struct in the order that they have in memory, with their places.
    /// `gaps` says that there may be padding.
    fn placed_fields(&self, t: Ty<'tcx>, gaps: bool, span: Span) -> R<Vec<(usize, Ty<'tcx>, u64)>> {
        let ty::Adt(def, args) = t.kind() else { return no(span, format!("the bytes of `{t}`")) };
        if !def.is_struct() || !def.did().is_local() {
            return no(span, format!("the bytes of `{t}`"));
        }
        let Ok(layout) = self.tcx.layout_of(self.env().as_query_input(t)) else {
            return no(span, format!("the layout of `{t}`"));
        };
        let mut fields = Vec::new();
        for (i, field) in def.non_enum_variant().fields.iter().enumerate() {
            let of = self.tcx.normalize_erasing_regions(self.env(), field.ty(self.tcx, args));
            fields.push((i, of, layout.fields.offset(i).bytes()));
        }
        fields.sort_by_key(|f| (f.2, f.0));
        let mut end = 0;
        for &(_, of, at) in &fields {
            if at != end && !gaps {
                return no(span, format!("the bytes of `{t}`, which has padding"));
            }
            end = at + self.size_align(of, span)?.0;
        }
        if end != layout.size.bytes() && !gaps {
            return no(span, format!("the bytes of `{t}`, which has padding"));
        }
        Ok(fields)
    }
}

/// How one kind of number is read or written.
fn unsigned(t: Ty<'_>) -> Option<(u64, bool)> {
    Some(match t.kind() {
        ty::Uint(ty::UintTy::Usize) => (64, false),
        ty::Int(ty::IntTy::Isize) => (64, true),
        ty::Uint(of) => (of.bit_width().filter(|&n| n <= 64)?, false),
        ty::Int(of) => (of.bit_width().filter(|&n| n <= 64)?, true),
        _ => return None,
    })
}

impl<'tcx> Cx<'_, 'tcx> {
    fn unsigned_type(&self, bits: u64) -> Ty<'tcx> {
        let types = &self.tr.tcx.types;
        match bits {
            8 => types.u8,
            16 => types.u16,
            32 => types.u32,
            _ => types.u64,
        }
    }

    /// The `t` in the bytes `b` from `at` on.
    fn read_pod(&mut self, t: Ty<'tcx>, b: &str, at: &str, span: Span) -> R<String> {
        if let Some((bits, _)) = unsigned(t) {
            let text = if bits == 8 { format!("{b}[{at}]") } else { format!("std.bytes.load_u{bits}_le({b}, {at})") };
            return self.cast(self.unsigned_type(bits), t, &text, span);
        }
        if t.is_unit() || self.tr.adt_is(t, "PhantomData") {
            return Ok("()".into());
        }
        if self.is_wide(t) {
            let at = atom(at);
            let halves = format!("std.bytes.load_u64_le({b}, {at} + 8), lo: std.bytes.load_u64_le({b}, {at})");
            return Ok(format!("{} {{ hi: {halves} }}", self.tr.ty(t, span)?));
        }
        let name = self.pod_reader(t, span)?;
        self.calls.insert(name.clone());
        Ok(format!("{name}({b}, {at})"))
    }

    fn pod_reader(&mut self, t: Ty<'tcx>, span: Span) -> R<String> {
        let shown = self.tr.ty(t, span)?;
        let thir = self.thir.clone();
        let args = self.args;
        let title = format!("read_{}", self.tr.short(t));
        self.tr.helper(format!("read_pod {t}"), title, |tr, name| {
            let mut cx = Cx::new(tr, thir, args);
            let mut lines = Vec::new();
            if let ty::Array(item, n) = t.kind() {
                let n = n.try_to_target_usize(cx.tr.tcx).ok_or((span, "an array length".to_owned()))?;
                let size = cx.tr.size_align(*item, span)?.0;
                if n <= 4 {
                    let parts =
                        (0..n).map(|i| cx.read_pod(*item, "b", &place(i * size), span)).collect::<R<Vec<_>>>()?;
                    lines.push(format!("[{}]", parts.join(", ")));
                } else {
                    let first = cx.read_pod(*item, "b", "at", span)?;
                    let each = if size == 1 { "at + i".to_owned() } else { format!("at + i * {size}") };
                    let each = cx.read_pod(*item, "b", &each, span)?;
                    lines.push(format!("let all: {shown} = [{first}; {n}]"));
                    lines.push(format!("for i in 1..{n} {{ all[i] = {each} }}"));
                    lines.push("all".into());
                }
            } else {
                let mut values = Vec::new();
                for (i, of, at) in cx.tr.placed_fields(t, true, span)? {
                    values.push((i, cx.read_pod(of, "b", &place(at), span)?));
                }
                let whole = cx.tr.construct(t, rustc_abi::VariantIdx::from_usize(0), values, span)?;
                lines.push(whole);
            }
            Ok(FnOut {
                name: name.to_owned(),
                head: format!("@overflow(wrap)\nfn {name}(b: [u8], at: u64)"),
                result: format!(" -> {shown}"),
                body: braces(&lines),
                calls: std::mem::take(&mut cx.calls),
                needs: Default::default(),
            })
        })
    }

    /// The statements that add the bytes of `x` to the list `out`.
    pub fn write_pod(&mut self, t: Ty<'tcx>, x: &str, out: &str, span: Span) -> R<String> {
        if let Some((bits, _)) = unsigned(t) {
            let x = unsuffixed(&self.cast(t, self.unsigned_type(bits), x, span)?);
            return Ok(if bits == 8 { format!("{out}.push({x})") } else { format!("{out}.push_u{bits}_le({x})") });
        }
        if t.is_unit() || self.tr.adt_is(t, "PhantomData") {
            return Ok(String::new());
        }
        if self.is_wide(t) {
            return Ok(format!("{out}.push_u64_le({x}.lo)\n{out}.push_u64_le({x}.hi)"));
        }
        let name = self.pod_writer(t, span)?;
        self.calls.insert(name.clone());
        Ok(format!("{name}(mut {out}, {x})"))
    }

    fn pod_writer(&mut self, t: Ty<'tcx>, span: Span) -> R<String> {
        let shown = self.tr.ty(t, span)?;
        let thir = self.thir.clone();
        let args = self.args;
        let title = format!("write_{}", self.tr.short(t));
        self.tr.helper(format!("write_pod {t}"), title, |tr, name| {
            let mut cx = Cx::new(tr, thir, args);
            let mut lines = Vec::new();
            if let ty::Array(item, _) = t.kind() {
                if *item == cx.tr.tcx.types.u8 {
                    lines.push("out.push_bytes(x[..])".into());
                } else {
                    lines.push(format!("for item in x {{ {} }}", cx.write_pod(*item, "item", "out", span)?));
                }
            } else {
                for (i, of, _) in cx.tr.placed_fields(t, false, span)? {
                    let (field, _) = cx.field(t, i, span)?;
                    let line = cx.write_pod(of, &format!("x.{field}"), "out", span)?;
                    if !line.is_empty() {
                        lines.push(line);
                    }
                }
            }
            Ok(FnOut {
                name: name.to_owned(),
                head: format!("@overflow(wrap)\nfn {name}(mut out: Vec<u8>, x: {shown})"),
                result: String::new(),
                body: braces(&lines),
                calls: std::mem::take(&mut cx.calls),
                needs: Default::default(),
            })
        })
    }

    /// The value of `t` whose bytes are all zero.
    fn zeroed(&mut self, t: Ty<'tcx>, span: Span) -> R<String> {
        if let ty::Array(item, n) = t.kind() {
            let n = n.try_to_target_usize(self.tr.tcx).ok_or((span, "an array length".to_owned()))?;
            return Ok(format!("[{}; {n}]", self.zeroed(*item, span)?));
        }
        if self.is_wide(t) {
            return Ok(format!("{} {{ hi: 0, lo: 0 }}", self.tr.ty(t, span)?));
        }
        if t.is_integral() || t.is_bool() || t.is_unit() {
            return if t.is_unit() { Ok("()".into()) } else { self.zero(t, span) };
        }
        if self.tr.adt_is(t, "PhantomData") {
            return Ok("()".into());
        }
        let mut values = Vec::new();
        if let ty::Adt(def, _) = t.kind()
            && def.is_enum()
            && let Some((first, _)) = def.discriminants(self.tr.tcx).find(|(_, d)| d.val == 0)
            && def.variant(first).fields.is_empty()
        {
            return self.tr.construct(t, first, values, span);
        }
        for (i, of, _) in self.tr.placed_fields(t, true, span)? {
            values.push((i, self.zeroed(of, span)?));
        }
        self.tr.construct(t, rustc_abi::VariantIdx::from_usize(0), values, span)
    }

    /// The bytes of the items of a list, in a variable.
    fn bytes_of_items(&mut self, items: &str, t: Ty<'tcx>, kept: bool, span: Span) -> R<String> {
        if t == self.tr.tcx.types.u8 {
            return Ok(items.to_owned());
        }
        let out = if kept {
            let out = self.fresh("bytes");
            self.holders.push(format!("let {out}: Vec<u8> = []"));
            self.push(format!("{out} = []"));
            out
        } else {
            self.temp("bytes", "Vec<u8>", "[]")
        };
        let line = self.write_pod(t, "item", &out, span)?;
        self.push(format!("for item in {items} {{ {line} }}"));
        Ok(format!("{out}[..]"))
    }

    /// The copy in `try_cast_slice(bytes).map_or_else(|_| copy, Cow::Borrowed)`. Where Rust puts bytes is
    /// not said, so the program is right with a copy too, and only `matches!(x, Cow::Borrowed(_))` tells.
    pub fn copied_unaligned(&mut self, args: &[ExprId]) -> R<Option<Clo<'tcx>>> {
        let thir = self.thir.clone();
        let ExprKind::Call { fun, args: given, .. } = &thir[self.peel(args[0])].kind else { return Ok(None) };
        let ty::FnDef(def, generic) = *self.et(*fun).kind() else { return Ok(None) };
        if !self.tr.path(def).starts_with("bytemuck::") || !self.tr.path(def).ends_with("::try_cast_slice") {
            return Ok(None);
        }
        let generic = generic.no_bound_vars().unwrap();
        let span = self.span(args[0]);
        let align = |cx: &Self, i: usize| cx.tr.size_align(generic.type_at(i), span).map(|s| s.1);
        let borrowed =
            matches!(self.et(args[2]).kind(), ty::FnDef(def, _) if self.tr.path(*def).ends_with("Cow::Borrowed"));
        let ignores = match &thir[self.peel(args[1])].kind {
            ExprKind::Closure(c) => {
                let (closure, _) = crate::exprs::thir_of(self.tr, c.closure_id)?;
                let last = closure.params.iter().last().and_then(|p| p.pat.as_ref());
                last.is_some_and(|p| matches!(p.kind, PatKind::Wild))
            }
            _ => false,
        };
        if align(self, 1)? <= align(self, 0)? || !borrowed || !ignores || !self.is_variable(given[0]) {
            return Ok(None);
        }
        self.closure_of(args[1]).map(Some)
    }

    pub fn unaligned_read(&mut self, to: Ty<'tcx>, bytes: &str, span: Span) -> R<String> {
        let bytes = if self.is_path(bytes) { bytes.to_owned() } else { self.temp("bytes", "[u8]", bytes) };
        let size = self.tr.size_align(to, span)?.0;
        let read = self.read_pod(to, &bytes, "0", span)?;
        self.push(format!("if {bytes}.len() != {size} {{ rs.panic<()>(\"pod_read_unaligned>SizeMismatch\") }}"));
        Ok(read)
    }

    fn is_variable(&self, e: ExprId) -> bool {
        matches!(self.thir[self.uncoerced(e)].kind, ExprKind::VarRef { .. } | ExprKind::UpvarRef { .. })
    }

    /// Calls of `bytemuck`.
    pub fn pod_call(
        &mut self,
        path: &str,
        generic: GenericArgsRef<'tcx>,
        args: &[ExprId],
        t: Ty<'tcx>,
        span: Span,
    ) -> R<Option<String>> {
        let Some(path) = path.strip_prefix("bytemuck::") else { return Ok(None) };
        let method = path.rsplit("::").next().unwrap();
        Ok(Some(match method {
            "zeroed" => self.zeroed(t, span)?,
            "zeroed_vec" => {
                let count = self.val(args[0])?;
                let item = generic.type_at(0);
                let shown = self.tr.ty(item, span)?;
                let zero = self.zeroed(item, span)?;
                let list = self.temp("zeroed", &format!("Vec<{shown}>"), "[]");
                self.push(format!("rs.resize(mut {list}, {}, {zero})", unsuffixed(&count)));
                format!("move {list}")
            }
            "pod_read_unaligned" | "try_pod_read_unaligned" => {
                let to = generic.type_at(0);
                let bytes = self.val(args[0])?;
                if method == "pod_read_unaligned" {
                    return self.unaligned_read(to, &bytes, span).map(Some);
                }
                let bytes = if self.is_path(&bytes) { bytes } else { self.temp("bytes", "[u8]", &bytes) };
                let size = self.tr.size_align(to, span)?.0;
                let read = self.read_pod(to, &bytes, "0", span)?;
                let shown = self.tr.ty(t, span)?;
                let text = format!("if {bytes}.len() == {size} {{ .Ok({read}) }} else {{ .Err(.SizeMismatch) }}");
                self.temp("read", &shown, &text)
            }
            "bytes_of" => {
                let from = generic.type_at(0);
                let x = self.place(args[0])?;
                if matches!(from.kind(), ty::Array(item, _) if *item == self.tr.tcx.types.u8) {
                    return Ok(Some(format!("{}[..]", atom(&x))));
                }
                let shown = self.tr.ty(from, span)?;
                let x = if self.is_path(&x) { x } else { self.temp("value", &shown, &x) };
                let out = self.temp("bytes", "Vec<u8>", "[]");
                let line = self.write_pod(from, &x, &out, span)?;
                self.push(line);
                format!("{out}[..]")
            }
            "cast" => {
                let (from, to) = (generic.type_at(0), generic.type_at(1));
                if self.tr.size_align(from, span)?.0 != self.tr.size_align(to, span)?.0 {
                    return no(span, "a `cast` between sizes that differ");
                }
                let x = self.val(args[0])?;
                if from == to {
                    return Ok(Some(x));
                }
                let shown = self.tr.ty(from, span)?;
                let x = if self.is_path(&x) { x } else { self.temp("value", &shown, &x) };
                let out = self.temp("bytes", "Vec<u8>", "[]");
                let line = self.write_pod(from, &x, &out, span)?;
                self.push(line);
                self.read_pod(to, &out, "0", span)?
            }
            "cast_slice" | "try_cast_slice" | "must_cast_slice" => {
                let (from, to) = (generic.type_at(0), generic.type_at(1));
                let ((from_size, from_align), (to_size, to_align)) =
                    (self.tr.size_align(from, span)?, self.tr.size_align(to, span)?);
                if to_align > from_align {
                    return no(span, format!("a cast of `[{from}]` to `[{to}]`, which must be aligned"));
                }
                if from_size == 0 || to_size == 0 {
                    return no(span, "a cast of a slice of nothing");
                }
                let items = self.val(args[0])?;
                let shown = self.tr.ty(from, span)?;
                let items =
                    if self.is_path(&items) { items } else { self.temp("items", &format!("[{shown}]"), &items) };
                let made = if from == to {
                    items.clone()
                } else {
                    // The bytes outlive the arm of an `if` or `match` that ends in them.
                    let kept = self.ends_an_arm(args[0]);
                    let bytes = self.bytes_of_items(&items, from, kept, span)?;
                    let bytes = bytes.trim_end_matches("[..]").to_owned();
                    if from_size % to_size != 0 && method != "try_cast_slice" {
                        self.push(format!(
                            "if {bytes}.len() % {to_size} != 0 {{ rs.panic<()>(\"{method}>OutputSliceWouldHaveSlop\") }}"
                        ));
                    }
                    if to == self.tr.tcx.types.u8 {
                        format!("{bytes}[..]")
                    } else {
                        let shown = self.tr.ty(to, span)?;
                        let list = self.temp("cast", &format!("Vec<{shown}>"), "[]");
                        let i = self.fresh("i");
                        let read = self.read_pod(to, &bytes, &format!("{i} * {to_size}"), span)?;
                        self.push(format!(
                            "for {i} in 0..{bytes}.len() / {to_size} {{ {list}.push({}) }}",
                            unsuffixed(&read)
                        ));
                        format!("{list}[..]")
                    }
                };
                if method == "try_cast_slice" {
                    let shown = self.tr.ty(t, span)?;
                    let made = if from_size % to_size != 0 {
                        let slop = "rs.PodCastError.OutputSliceWouldHaveSlop";
                        let size = if from == self.tr.tcx.types.u8 {
                            format!("{items}.len()")
                        } else {
                            format!("{items}.len() * {from_size}")
                        };
                        format!("if {} % {to_size} != 0 {{ .Err({slop}) }} else {{ .Ok({made}) }}", atom(&size))
                    } else {
                        format!(".Ok({made})")
                    };
                    self.temp("cast", &shown, &made)
                } else {
                    made
                }
            }
            _ => return no(span, format!("`bytemuck::{path}`")),
        }))
    }
}

fn place(at: u64) -> String {
    if at == 0 { "at".into() } else { format!("at + {at}") }
}
