//! Formatting: `format_args!`, `Display` and `Debug`.
//!
//! rustc has already parsed the format string. Each piece appends to a text.
use crate::exprs::{Cx, atom, is_literal};
use crate::tr::{FnOut, R, field_name, no, quote, unsuffixed};
use rustc_hir::def::CtorKind;
use rustc_middle::thir::{ExprId, ExprKind};
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;
use std::collections::BTreeSet;

#[derive(Clone, Default)]
pub struct Spec {
    flags: u32,
    width: Option<String>,
    precision: Option<String>,
}

const DEFAULT: u32 = 0x6000_0020;

impl Spec {
    pub fn plain_spec() -> Self {
        Spec { flags: DEFAULT, ..Spec::default() }
    }
    fn plain(&self) -> bool {
        self.flags == DEFAULT
    }
    fn alternate(&self) -> bool {
        self.flags >> 23 & 1 == 1
    }
    fn zero(&self) -> bool {
        self.flags >> 24 & 1 == 1
    }
    fn text(&self) -> String {
        let width = self.width.clone().unwrap_or("0".into());
        let precision = self.precision.as_ref().map_or(".None".to_owned(), |p| format!(".Some({p})"));
        format!(
            "rs.Spec {{ fill: {}, align: {}, plus: {}, alternate: {}, zero: {}, width: {width}, precision: {precision} }}",
            self.flags & 0x1f_ffff,
            self.flags >> 29 & 3,
            self.flags >> 21 & 1 == 1,
            self.alternate(),
            self.zero(),
        )
    }
}

enum Piece {
    Text(String),
    Value { spec: Spec, width_at: Option<usize>, precision_at: Option<usize>, arg: usize },
}

fn decode(bytes: &[u8]) -> Vec<Piece> {
    let (mut at, mut next, mut out) = (0, 0, Vec::new());
    let short = |at: &mut usize| {
        let v = u16::from_le_bytes([bytes[*at], bytes[*at + 1]]);
        *at += 2;
        usize::from(v)
    };
    while bytes[at] != 0 {
        let head = bytes[at];
        at += 1;
        if head <= 0x80 {
            let len = if head == 0x80 { short(&mut at) } else { usize::from(head) };
            out.push(Piece::Text(String::from_utf8(bytes[at..at + len].to_vec()).unwrap()));
            at += len;
            continue;
        }
        let mut spec = Spec { flags: DEFAULT, ..Spec::default() };
        let (mut width_at, mut precision_at) = (None, None);
        if head & 1 != 0 {
            spec.flags = u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap());
            at += 4;
        }
        if head & 2 != 0 {
            let v = short(&mut at);
            if head & 16 != 0 { width_at = Some(v) } else { spec.width = Some(v.to_string()) }
        }
        if head & 4 != 0 {
            let v = short(&mut at);
            if head & 32 != 0 { precision_at = Some(v) } else { spec.precision = Some(v.to_string()) }
        } else if spec.flags >> 28 & 1 == 1 {
            spec.precision = Some("0".into());
        }
        if head & 8 != 0 {
            next = short(&mut at);
        }
        out.push(Piece::Value { spec, width_at, precision_at, arg: next });
        next += 1;
    }
    out
}

impl<'tcx> Cx<'_, 'tcx> {
    /// The text of a `fmt::Arguments`.
    pub fn format_text(&mut self, e: ExprId) -> R<String> {
        let span = self.span(e);
        let (pieces, args) = self.format_parts(e)?;
        // One literal, or a string with simple names in it.
        let mut simple = String::from("\"");
        let mut whole = true;
        for piece in &pieces {
            match piece {
                Piece::Text(t) => simple.push_str(quote(t).trim_matches('"')),
                Piece::Value { spec, arg, .. } => {
                    let (kind, text, t) = &args[*arg];
                    let of = t.peel_refs();
                    let shown = matches!(of.kind(), ty::Int(_) | ty::Uint(_)) && !self.is_wide(of)
                        || kind == "display" && (of.is_str() || self.tr.adt_is(of, "String"));
                    let name = text.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') && !is_literal(text);
                    whole &= spec.plain() && shown && name && matches!(kind.as_str(), "display" | "debug");
                    simple.push_str(&format!("${{{text}}}"));
                }
            }
        }
        if whole {
            return Ok(format!("{simple}\""));
        }
        let text = self.temp("text", "str", "\"\"");
        self.append(&pieces, &args, &text, span)?;
        Ok(text)
    }

    fn append(&mut self, pieces: &[Piece], args: &[(String, String, Ty<'tcx>)], out: &str, span: Span) -> R<()> {
        for piece in pieces {
            match piece {
                Piece::Text(t) => self.push(format!("std.text.push(mut {out}, {})", quote(t))),
                Piece::Value { spec, width_at, precision_at, arg } => {
                    let mut spec = spec.clone();
                    if let Some(at) = width_at {
                        spec.width = Some(args[*at].1.clone());
                    }
                    if let Some(at) = precision_at {
                        spec.precision = Some(args[*at].1.clone());
                    }
                    let (kind, text, t) = &args[*arg];
                    self.show(kind, text, *t, &spec, out, span)?;
                }
            }
        }
        Ok(())
    }

    /// Append a `fmt::Arguments` to a text.
    pub fn format_onto(&mut self, e: ExprId, out: &str) -> R<()> {
        let span = self.span(e);
        let (pieces, args) = self.format_parts(e)?;
        self.append(&pieces, &args, out, span)
    }

    /// Pieces, and for each argument its trait, text and type.
    fn format_parts(&mut self, e: ExprId) -> R<(Vec<Piece>, Vec<(String, String, Ty<'tcx>)>)> {
        let span = self.span(e);
        let thir = self.thir.clone();
        let mut inner = self.peel(e);
        while let ExprKind::Borrow { arg, .. } | ExprKind::Deref { arg } = &thir[inner].kind {
            inner = self.peel(*arg);
        }
        let mut stmts = Vec::new();
        while let ExprKind::Block { block } = &thir[inner].kind {
            let b = &thir[*block];
            stmts.extend(b.stmts.iter().copied());
            let Some(tail) = b.expr else { return no(span, "format arguments") };
            inner = self.peel(tail);
        }
        let ExprKind::Call { fun, args, .. } = &thir[inner].kind else {
            return no(span, "format arguments in a variable");
        };
        let ty::FnDef(def, _) = self.et(*fun).kind() else { return no(span, "format arguments") };
        let name = self.tr.tcx.item_name(*def).to_string();
        if name.starts_with("from_str") {
            let ExprKind::Literal { lit, .. } = &thir[self.literal_of(args[0])].kind else {
                return no(span, "a format string");
            };
            let rustc_ast::LitKind::Str(s, _) = lit.node else { return no(span, "a format string") };
            return Ok((vec![Piece::Text(s.to_string())], Vec::new()));
        }
        let ExprKind::Literal { lit, .. } = &thir[self.literal_of(args[0])].kind else {
            return no(span, "a format string");
        };
        let rustc_ast::LitKind::ByteStr(bytes, _) = lit.node else { return no(span, "a format string") };
        let pieces = decode(bytes.as_byte_str());
        // let args = (&a, &b); let args = [Argument::new_display(args.0), ..];
        let mut inits = stmts.iter().filter_map(|s| match &thir[*s].kind {
            rustc_middle::thir::StmtKind::Let { initializer, .. } => *initializer,
            _ => None,
        });
        let (tuple, array) = (inits.next(), inits.next());
        let mut values: Vec<(String, Ty<'tcx>)> = Vec::new();
        if let Some(tuple) = tuple {
            let ExprKind::Tuple { fields } = &thir[self.peel(tuple)].kind else { return no(span, "format arguments") };
            let texts = self.operands(fields, |cx, _, e| cx.view(cx.borrowed(e)))?;
            for (e, text) in fields.iter().zip(texts) {
                let t = self.et(*e).builtin_deref(true).unwrap();
                values.push((text, t));
            }
        }
        let array = match array {
            Some(a) => a,
            None if values.is_empty() => return Ok((pieces, Vec::new())),
            None => return no(span, "format arguments"),
        };
        let ExprKind::Array { fields } = &thir[self.peel(array)].kind else { return no(span, "format arguments") };
        let mut list = Vec::new();
        for &field in fields {
            let ExprKind::Call { fun, args, .. } = &thir[self.peel(field)].kind else {
                return no(span, "a format argument");
            };
            let ty::FnDef(def, _) = self.et(*fun).kind() else { return no(span, "a format argument") };
            let method = self.tr.tcx.item_name(*def).to_string();
            let kind = method
                .strip_prefix("new_")
                .unwrap_or(if method == "from_usize" { "count" } else { &method })
                .to_owned();
            // `args.0`, perhaps under a borrow of its target.
            let mut at = self.peel(args[0]);
            let index = loop {
                match &thir[at].kind {
                    ExprKind::Borrow { arg, .. } | ExprKind::Deref { arg } => at = self.peel(*arg),
                    ExprKind::Field { name, .. } => break name.as_usize(),
                    _ => return no(span, "a format argument"),
                }
            };
            list.push((kind, index));
        }
        // One that is used twice or takes statements to show is evaluated once.
        for (i, (text, t)) in values.iter_mut().enumerate() {
            let uses = list.iter().filter(|l| l.1 == i).count();
            if !self.is_path(text) && !is_literal(text) && (uses > 1 || !self.simple_shown(*t)) || text.contains('{') {
                let of = if t.is_ref() || self.tr.by_value(*t) || t.is_str() || t.is_slice() {
                    Ty::new_imm_ref(self.tr.tcx, self.tr.tcx.lifetimes.re_erased, *t)
                } else {
                    *t
                };
                let shown = self.tr.ty(of, span)?;
                *text = self.temp("shown", &shown, text);
            }
        }
        Ok((pieces, list.into_iter().map(|(kind, i)| (kind, values[i].0.clone(), values[i].1)).collect()))
    }

    fn simple_shown(&self, t: Ty<'tcx>) -> bool {
        matches!(t.peel_refs().kind(), ty::Int(_) | ty::Uint(_) | ty::Char | ty::Bool | ty::Str)
    }

    fn borrowed(&self, e: ExprId) -> ExprId {
        match &self.thir[self.peel(e)].kind {
            ExprKind::Borrow { arg, .. } => *arg,
            _ => e,
        }
    }

    fn literal_of(&self, e: ExprId) -> ExprId {
        let mut e = self.peel(e);
        while let ExprKind::Borrow { arg, .. }
        | ExprKind::Deref { arg }
        | ExprKind::PointerCoercion { source: arg, .. } = &self.thir[e].kind
        {
            e = self.peel(*arg);
        }
        e
    }

    /// Append one value.
    pub fn show(&mut self, kind: &str, x: &str, t: Ty<'tcx>, spec: &Spec, out: &str, span: Span) -> R<()> {
        let t = t.peel_refs();
        let radix = match kind {
            "display" | "debug" => 10,
            "lower_hex" | "upper_hex" => 16,
            "octal" => 8,
            "binary" => 2,
            _ => return no(span, format!("formatting with `{kind}`")),
        };
        if kind == "debug" && (spec.flags >> 25 & 3) != 0 {
            return no(span, "`{:x?}`");
        }
        let t = if self.tr.adt_is(t, "NonZero") { t.walk().nth(1).unwrap().expect_ty() } else { t };
        if matches!(t.kind(), ty::Int(_) | ty::Uint(_)) {
            if self.is_wide(t) {
                if radix != 10 && radix != 16 {
                    return no(span, "`u128` in this base");
                }
                let digits = format!("rs.U128.digits({x}, {radix}, {})", kind == "upper_hex");
                let line = if spec.plain() {
                    format!("std.text.push(mut {out}, {digits})")
                } else {
                    format!(
                        "rs.push_number(mut {out}, false, {digits}, \"{}\", {})",
                        if radix == 16 { "0x" } else { "" },
                        spec.text()
                    )
                };
                self.push(line);
                return Ok(());
            }
            let signed = matches!(t.kind(), ty::Int(_));
            let name = self.int_name(t).unwrap();
            if radix == 10 && spec.plain() {
                let to = if signed { "i64" } else { "u64" };
                let value = if name == to { x.to_owned() } else { format!("{}.to_{to}()", atom(x)) };
                self.push(format!("std.text.push_{to}(mut {out}, {})", unsuffixed(&value)));
                return Ok(());
            }
            // Other bases show the bits.
            let (minus, value) = if radix == 10 && signed {
                let wide = if name == "i64" { x.to_owned() } else { format!("{}.to_i64()", atom(x)) };
                (format!("{} < 0", atom(x)), format!("rs.magnitude({wide})"))
            } else if signed {
                let unsigned = name.replace('i', "u");
                let value = format!("{}.to_{unsigned}()", atom(x));
                ("false".into(), if unsigned == "u64" { value } else { format!("{value}.to_u64()") })
            } else {
                ("false".into(), if name == "u64" { x.to_owned() } else { format!("{}.to_u64()", atom(x)) })
            };
            let prefix = match radix {
                16 => "0x",
                8 => "0o",
                2 => "0b",
                _ => "",
            };
            self.push(format!(
                "rs.push_number(mut {out}, {minus}, rs.digits({value}, {radix}, {}), \"{prefix}\", {})",
                kind == "upper_hex",
                spec.text()
            ));
            return Ok(());
        }
        if radix != 10 {
            return no(span, format!("`{t}` in base {radix}"));
        }
        if kind == "display" {
            let text = match t.kind() {
                ty::Str => Some(x.to_owned()),
                ty::Bool => Some(format!("rs.bool_text({x})")),
                ty::Char => Some(format!("std.text.from_scalar({x})")),
                ty::Adt(..)
                    if self.tr.adt_is(t, "String")
                        || self.tr.adt_is(t, "Box") && t.walk().nth(1).is_some_and(|a| a.expect_ty().is_str()) =>
                {
                    Some(x.to_owned())
                }
                ty::Adt(..) if self.tr.adt_is(t, "Cow") => Some(format!("rs.CowStr.view({x})")),
                ty::Adt(..) if self.tr.adt_is(t, "ParseIntError") => Some(format!("rs.ParseIntError.text({x})")),
                ty::Adt(..) if self.tr.adt_is(t, "TryFromIntError") => {
                    Some("\"out of range integral type conversion attempted\"".into())
                }
                _ => None,
            };
            if let Some(text) = text {
                let line = if spec.plain() {
                    format!("std.text.push(mut {out}, {text})")
                } else {
                    format!("rs.push_padded(mut {out}, {text}, {})", spec.text())
                };
                self.push(line);
                return Ok(());
            }
        }
        // An implementation in the crate.
        let id = if kind == "debug" { rustc_span::sym::Debug } else { rustc_span::sym::Display };
        let trait_id = self.tr.tcx.get_diagnostic_item(id);
        if let Some(found) = self.tr.trait_impl(t, trait_id, None).filter(|d| d.is_local()) {
            if !self.tr.tcx.is_automatically_derived(found) {
                let method = self
                    .tr
                    .tcx
                    .associated_items(trait_id.unwrap())
                    .in_definition_order()
                    .find(|i| i.is_fn())
                    .unwrap()
                    .def_id;
                let (def, args) = self.resolve(method, self.tr.tcx.mk_args(&[t.into()]), span)?;
                let name = self.tr.instance(def, args);
                self.calls.insert(name.clone());
                let f = self.temp("f", "rs.Formatter", &format!("rs.Formatter.new({})", spec.text()));
                self.push(format!("if {name}({x}, mut {f}) is .Err(_) {{ rs.panic<()>(\"a Display implementation returned an error unexpectedly: Error\") }}"));
                self.push(format!("std.text.push(mut {out}, {f}.out)"));
                return Ok(());
            }
        } else if kind == "display" {
            return no(span, format!("`Display` of `{t}`"));
        }
        if !spec.plain() && spec.flags != DEFAULT | 1 << 23 {
            // The width applies to each leaf.
            if !matches!(t.kind(), ty::Str | ty::Char | ty::Bool) {
                return no(span, "a width or precision for a structure");
            }
            let piece = self.temp("piece", "str", "\"\"");
            self.debug_onto(x, t, "false", &piece, span)?;
            self.push(format!("rs.push_padded(mut {out}, {piece}, {})", spec.text()));
            return Ok(());
        }
        self.debug_onto(x, t, if spec.alternate() { "true" } else { "false" }, out, span)
    }

    fn debug_onto(&mut self, x: &str, t: Ty<'tcx>, alternate: &str, out: &str, span: Span) -> R<()> {
        let line = self.debug_line(x, t, alternate, out, span)?;
        self.push(line);
        Ok(())
    }

    /// The call that appends the `Debug` form of a value.
    fn debug_line(&mut self, x: &str, t: Ty<'tcx>, alternate: &str, out: &str, span: Span) -> R<String> {
        let t = t.peel_refs();
        Ok(match t.kind() {
            ty::Bool => format!("std.text.push(mut {out}, rs.bool_text({x}))"),
            ty::Str => format!("rs.push_debug(mut {out}, {x})"),
            ty::Char => format!("rs.push_debug_char(mut {out}, {x})"),
            ty::Int(_) => format!(
                "std.text.push_i64(mut {out}, {})",
                if self.int_name(t).as_deref() == Some("i64") { x.to_owned() } else { format!("{}.to_i64()", atom(x)) }
            ),
            ty::Uint(_) if self.is_wide(t) => format!("std.text.push(mut {out}, rs.U128.digits({x}, 10, false))"),
            ty::Uint(_) => format!(
                "std.text.push_u64(mut {out}, {})",
                if self.int_name(t).as_deref() == Some("u64") { x.to_owned() } else { format!("{}.to_u64()", atom(x)) }
            ),
            ty::Tuple(ts) if ts.is_empty() => format!("std.text.push(mut {out}, \"()\")"),
            ty::Adt(..) if self.tr.adt_is(t, "String") => format!("rs.push_debug(mut {out}, {x})"),
            ty::Adt(_, args) if self.tr.adt_is(t, "NonZero") => {
                return self.debug_line(x, args.type_at(0), alternate, out, span);
            }
            ty::Adt(..) if self.tr.adt_is(t, "PhantomData") => format!("std.text.push(mut {out}, \"PhantomData\")"),
            ty::Adt(..) if self.tr.adt_is(t, "ParseIntError") => format!("rs.ParseIntError.debug(mut {out}, {x})"),
            ty::Adt(..) if self.tr.adt_is(t, "TryFromIntError") => {
                format!("std.text.push(mut {out}, \"TryFromIntError(())\")")
            }
            ty::Adt(..) if self.tr.adt_is(t, "Ordering") => format!("std.text.push(mut {out}, rs.ordering_text({x}))"),
            ty::Adt(..) if self.tr.adt_is(t, "Cow") => format!("rs.push_debug(mut {out}, rs.CowStr.view({x}))"),
            _ => {
                let name = self.debug_helper(t, span)?;
                self.calls.insert(name.clone());
                format!("{name}(mut {out}, {x}, {alternate})")
            }
        })
    }

    fn debug_helper(&mut self, t: Ty<'tcx>, span: Span) -> R<String> {
        let shown = self.tr.ty(t, span)?;
        let key = format!("debug {shown}");
        let short = self.tr.short(t);
        if let Some(known) = self.tr.known_helper(&key) {
            return Ok(known);
        }
        let name = self.tr.reserve_helper(key, format!("debug_{short}"));
        let saved = std::mem::take(&mut self.calls);
        let made = self.buffer(|cx| cx.debug_body(t, span));
        let calls = std::mem::replace(&mut self.calls, saved);
        let (lines, ()) = made?;
        self.tr.fns.push(FnOut {
            name: name.clone(),
            head: format!("pub fn {name}(mut out: str, x: {shown}, alternate: bool)"),
            result: String::new(),
            body: crate::exprs::braces(&lines),
            calls,
            needs: BTreeSet::new(),
        });
        Ok(name)
    }

    /// `Name(..)`, `Name { .. }`, `[..]`: the fields one by one.
    fn debug_fields(
        &mut self,
        open: &str,
        close: &str,
        fields: Vec<(String, String, Ty<'tcx>)>,
        span: Span,
    ) -> R<Vec<String>> {
        let (lines, ()) = self.buffer(|cx| {
            cx.push(format!("std.text.push(mut out, {})", quote(open)));
            let mut plain = Vec::new();
            let mut pretty = Vec::new();
            let count = fields.len();
            for (i, (label, x, t)) in fields.iter().enumerate() {
                let lead = if i > 0 {
                    ", "
                } else if open.ends_with('{') {
                    " "
                } else {
                    ""
                };
                let label = if label.is_empty() { String::new() } else { format!("{label}: ") };
                if !lead.is_empty() || !label.is_empty() {
                    plain.push(format!("std.text.push(mut out, {})", quote(&format!("{lead}{label}"))));
                }
                plain.push(cx.debug_line(x, *t, "false", "out", span)?);
                let part = cx.fresh("part");
                pretty.push(format!("let {part}: str = \"\""));
                pretty.push(cx.debug_line(x, *t, "true", &part, span)?);
                pretty.push(format!("rs.push_indented(mut out, {}, {part})", quote(&label)));
            }
            if count > 0 && open.ends_with('{') {
                plain.push("std.text.push(mut out, \" \")".into());
            }
            if count > 0 {
                pretty.insert(0, "std.text.push(mut out, \"\\n\")".into());
                cx.push(format!("if alternate {{\n{}\n}} else {{\n{}\n}}", pretty.join("\n"), plain.join("\n")));
            }
            cx.push(format!("std.text.push(mut out, {})", quote(close)));
            Ok(())
        })?;
        Ok(lines)
    }

    fn debug_body(&mut self, t: Ty<'tcx>, span: Span) -> R<()> {
        let tcx = self.tr.tcx;
        let item = match t.kind() {
            ty::Slice(item) | ty::Array(item, _) => Some(*item),
            ty::Adt(_, args) if self.tr.adt_is(t, "Vec") || self.tr.adt_is(t, "Box") && args.type_at(0).is_slice() => {
                Some(args.type_at(0).builtin_index().filter(|_| self.tr.adt_is(t, "Box")).unwrap_or(args.type_at(0)))
            }
            _ => None,
        };
        if let Some(item) = item {
            let plain = self.debug_line("x[i]", item, "false", "out", span)?;
            let pretty = self.debug_line("x[i]", item, "true", "part", span)?;
            self.push("std.text.push(mut out, \"[\")");
            self.push("if alternate && x.len() > 0 { std.text.push(mut out, \"\\n\") }");
            self.push(format!(
                "for i in 0..x.len() {{\nif alternate {{\nlet part: str = \"\"\n{pretty}\nrs.push_indented(mut out, \"\", part)\n}} else {{\nif i > 0 {{ std.text.push(mut out, \", \") }}\n{plain}\n}}\n}}"
            ));
            self.push("std.text.push(mut out, \"]\")");
            return Ok(());
        }
        match t.kind() {
            ty::Tuple(ts) => {
                let fields = ts.iter().enumerate().map(|(i, t)| (String::new(), format!("x.{i}"), t)).collect();
                let lines = self.debug_fields("(", ")", fields, span)?;
                self.out.extend(lines);
            }
            ty::Adt(def, args) if def.is_enum() => {
                let local = def.did().is_local();
                if !local && !self.tr.adt_is(t, "Option") && !self.tr.adt_is(t, "Result") {
                    return no(span, format!("`Debug` of `{t}`"));
                }
                self.derived_debug(t, span)?;
                let mut arms = Vec::new();
                for variant in def.variants() {
                    let name = crate::tr::variant_name(variant);
                    let mut fields = Vec::new();
                    let mut names = Vec::new();
                    for (i, f) in variant.fields.iter().enumerate() {
                        let ft = tcx.normalize_erasing_regions(self.tr.env(), f.ty(tcx, args));
                        let bound = format!("f{i}");
                        names.push(match variant.ctor_kind() {
                            None => format!("{}: {bound}", field_name(f)),
                            _ => bound.clone(),
                        });
                        let label = if variant.ctor_kind().is_none() { f.name.to_string() } else { String::new() };
                        fields.push((label, bound, ft));
                    }
                    let (pattern, open, close) = match variant.ctor_kind() {
                        Some(CtorKind::Const) => (format!(".{name}"), name.clone(), ""),
                        Some(CtorKind::Fn) => (format!(".{name}({})", names.join(", ")), format!("{name}("), ")"),
                        None => (format!(".{name} {{ {} }}", names.join(", ")), format!("{name} {{"), "}"),
                    };
                    let mut lines = self.debug_fields(&open, close, fields, span)?;
                    lines.retain(|l| l != "std.text.push(mut out, \"\")");
                    arms.push(format!("{pattern} => {}", crate::exprs::braces(&lines)));
                }
                self.push(format!("match x {{\n{}\n}}", arms.join("\n")));
            }
            ty::Adt(def, args) => {
                if !def.did().is_local() {
                    if self.tr.adt_is(t, "Range") {
                        let t = args.type_at(0);
                        let (a, b) = (
                            self.debug_line("x.start", t, "false", "out", span)?,
                            self.debug_line("x.end", t, "false", "out", span)?,
                        );
                        self.push(a);
                        self.push("std.text.push(mut out, \"..\")");
                        self.push(b);
                        return Ok(());
                    }
                    if self.tr.adt_is(t, "BTreeSet") || self.tr.adt_is(t, "BTreeMap") {
                        let key = self.debug_line("x.keys[i]", args.type_at(0), "false", "out", span)?;
                        let value = if self.tr.adt_is(t, "BTreeMap") {
                            format!(
                                "\nstd.text.push(mut out, \": \")\n{}",
                                self.debug_line("x.values[i]", args.type_at(1), "false", "out", span)?
                            )
                        } else {
                            String::new()
                        };
                        self.push("if alternate { rs.panic<()>(\"pretty maps are not translated\") }");
                        self.push("std.text.push(mut out, \"{\")");
                        self.push(format!("for i in 0..x.keys.len() {{\nif i > 0 {{ std.text.push(mut out, \", \") }}\n{key}{value}\n}}"));
                        self.push("std.text.push(mut out, \"}\")");
                        return Ok(());
                    }
                    return no(span, format!("`Debug` of `{t}`"));
                }
                self.derived_debug(t, span)?;
                let variant = def.non_enum_variant();
                let named = variant.ctor_kind().is_none();
                let fields: Vec<_> = variant
                    .fields
                    .iter()
                    .map(|f| {
                        let ft = tcx.normalize_erasing_regions(self.tr.env(), f.ty(tcx, args));
                        (if named { f.name.to_string() } else { String::new() }, format!("x.{}", field_name(f)), ft)
                    })
                    .collect();
                let (open, close) = match (named, fields.is_empty()) {
                    (_, true) => (variant.name.to_string(), ""),
                    (true, _) => (format!("{} {{", variant.name), "}"),
                    _ => (format!("{}(", variant.name), ")"),
                };
                let mut lines = self.debug_fields(&open, close, fields, span)?;
                lines.retain(|l| l != "std.text.push(mut out, \"\")");
                self.out.extend(lines);
            }
            _ => return no(span, format!("`Debug` of `{t}`")),
        }
        Ok(())
    }

    /// A `Debug` written by hand has its own function.
    fn derived_debug(&self, t: Ty<'tcx>, span: Span) -> R<()> {
        let ty::Adt(def, _) = t.kind() else { return Ok(()) };
        if !def.did().is_local() {
            return Ok(());
        }
        let trait_id = self.tr.tcx.get_diagnostic_item(rustc_span::sym::Debug);
        match self.tr.trait_impl(t, trait_id, None) {
            Some(found) if self.tr.tcx.is_automatically_derived(found) => Ok(()),
            _ => no(span, format!("a `Debug` written by hand inside another: `{t}`")),
        }
    }

    /// `f(x)?` on a formatter, and writes to it.
    pub fn formatter_place(&mut self, e: ExprId) -> R<String> {
        let place = self.mut_place(e)?;
        let t = self.et(e).peel_refs();
        Ok(if self.tr.adt_is(t, "Formatter") { format!("{place}.out") } else { place })
    }
}
