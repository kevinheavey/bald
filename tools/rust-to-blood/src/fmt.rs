//! Formatting: `format_args!`, `Display` and `Debug`.
//!
//! rustc has already parsed the format string. Each piece appends to a text.
use crate::exprs::{Cx, atom, is_literal};
use crate::tr::{FnOut, R, Tr, field_name, no, quote, unsuffixed};
use rustc_hir::attrs::LangItem;
use rustc_hir::def::{CtorKind, DefKind};
use rustc_hir::def_id::DefId;
use rustc_middle::thir::{ExprId, ExprKind};
use rustc_middle::ty::{self, Ty, TyCtxt, TypeFoldable, TypeFolder, TypeSuperFoldable};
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
    /// `{:#}`.
    pub fn only_alternate(&self) -> bool {
        self.flags == DEFAULT | 1 << 23 && self.width.is_none() && self.precision.is_none()
    }
    fn plain(&self) -> bool {
        self.flags == DEFAULT
    }
    /// The digits after the point, if that is all that is asked for. Blood has up to 18.
    fn digits(&self) -> Option<u8> {
        let only = self.flags & !(1 << 28) == DEFAULT && self.width.is_none();
        self.precision.as_ref().filter(|_| only)?.parse().ok().filter(|n| *n <= 18)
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

/// Puts `&str` in the place of `fmt::Arguments`, and `[u8]` in that of an `ImageMut`.
struct Messages<'a, 'tcx>(&'a Tr<'tcx>);

impl<'tcx> TypeFolder<TyCtxt<'tcx>> for Messages<'_, 'tcx> {
    fn cx(&self) -> TyCtxt<'tcx> {
        self.0.tcx
    }

    fn fold_ty(&mut self, t: Ty<'tcx>) -> Ty<'tcx> {
        match t.kind() {
            // Their traits are looked up by the types that Rust has.
            ty::FnDef(..) | ty::Closure(..) => t,
            _ if self.0.is_image(t) => Ty::new_slice(self.0.tcx, self.0.tcx.types.u8),
            _ if self.0.is_message(t) => {
                Ty::new_imm_ref(self.0.tcx, self.0.tcx.lifetimes.re_erased, self.0.tcx.types.str_)
            }
            _ => t.super_fold_with(self),
        }
    }
}

impl<'tcx> Tr<'tcx> {
    fn is_message(&self, t: Ty<'tcx>) -> bool {
        matches!(t.kind(), ty::Adt(def, _) if self.tcx.is_lang_item(def.did(), LangItem::FormatArguments))
    }

    /// The same types with a text for each `fmt::Arguments`, which is written where it is made.
    pub fn messages<T: TypeFoldable<TyCtxt<'tcx>>>(&self, value: T) -> T {
        value.fold_with(&mut Messages(self))
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// Whether this is a `format_args!` itself.
    pub fn makes_message(&self, e: ExprId) -> bool {
        if !self.tr.is_message(self.thir[e].ty) {
            return false;
        }
        let mut e = self.peel(e);
        while let ExprKind::Block { block } = &self.thir[e].kind {
            let Some(tail) = self.thir[*block].expr else { return false };
            e = self.peel(tail);
        }
        matches!(&self.thir[e].kind, ExprKind::Call { fun, .. }
        if matches!(self.et(*fun).kind(), ty::FnDef(def, _)
            if self.tr.tcx.opt_parent(*def).is_some_and(|p| {
                matches!(self.tr.tcx.def_kind(p), DefKind::Impl { .. })
                    && self.tr.is_message(self.tr.tcx.type_of(p).instantiate_identity().skip_norm_wip())
            })))
    }

    /// The text of a `fmt::Arguments`.
    pub fn format_text(&mut self, e: ExprId) -> R<String> {
        let span = self.span(e);
        let (pieces, args) = self.format_parts(e)?;
        // One literal, or a string with simple names in it.
        let mut simple = String::from("\"");
        let mut whole = true;
        for piece in &pieces {
            match piece {
                Piece::Text(t) => simple.push_str(unquoted(&quote(t))),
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
        if self.tr.is_message(thir[inner].ty) && !self.makes_message(inner) {
            let (text, t) = (self.val(inner)?, self.et(inner));
            let piece = Piece::Value { spec: Spec::plain_spec(), width_at: None, precision_at: None, arg: 0 };
            return Ok((vec![piece], vec![("display".into(), text, t)]));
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
        let mut acting = false;
        let mut messages = Vec::new();
        if let Some(tuple) = tuple {
            let ExprKind::Tuple { fields } = &thir[self.peel(tuple)].kind else { return no(span, "format arguments") };
            let texts = self.operands_in_order(fields, |cx, _, e| cx.view(cx.borrowed(e)))?;
            acting = fields.iter().zip(&texts).any(|(&e, text)| self.acts_in(e, text));
            for (i, (e, mut text)) in fields.iter().zip(texts.clone()).enumerate() {
                if self.lent_copy(*e).is_some() && (i + 1..texts.len()).any(|j| self.acts_in(fields[j], &texts[j])) {
                    self.settle_operand(*e, &mut text)?;
                }
                let t = self.et(*e).builtin_deref(true).unwrap();
                messages.push(self.tr.is_message(thir[*e].ty.peel_refs()));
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
        // Rust shows a message with `{:?}` as with `{}`, and ignores a width.
        for piece in &pieces {
            if let Piece::Value { spec, arg, .. } = piece
                && messages.get(list[*arg].1) == Some(&true)
            {
                if !spec.plain() || !matches!(list[*arg].0.as_str(), "display" | "debug") {
                    return no(span, "this format of a `fmt::Arguments`");
                }
                list[*arg].0 = "display".into();
            }
        }
        // One that is used twice or takes statements to show is evaluated once.
        let shown_at = pieces.iter().filter_map(|p| match p {
            Piece::Value { arg, width_at: None, precision_at: None, .. } => Some(list[*arg].1),
            Piece::Value { .. } => Some(usize::MAX),
            Piece::Text(_) => None,
        });
        let in_order = shown_at.eq(0..values.len());
        let named = |cx: &Self, i: usize, (text, t): &(String, Ty<'tcx>)| {
            let uses = list.iter().filter(|l| l.1 == i).count();
            !cx.is_path(text) && !is_literal(text) && (uses > 1 || !cx.simple_shown(*t)) || text.contains('{')
        };
        // Those before one that is evaluated here, too.
        let last = if acting {
            let last = (0..values.len()).rev().find(|&i| !in_order || named(self, i, &values[i]));
            last.map_or(0, |i| i + 1)
        } else {
            0
        };
        for (i, value) in values.iter_mut().enumerate() {
            let named = named(self, i, value);
            let (text, t) = value;
            if named || i < last && !self.is_path(text) && !is_literal(text) {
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

    /// Whether `format_args!` is one literal, which `anyhow` keeps as a `&str`.
    pub fn is_format_str(&self, e: ExprId) -> bool {
        let mut e = self.literal_of(e);
        while let ExprKind::Block { block } = &self.thir[e].kind {
            let Some(tail) = self.thir[*block].expr else { return false };
            e = self.literal_of(tail);
        }
        matches!(&self.thir[e].kind, ExprKind::Call { fun, .. }
            if matches!(self.et(*fun).kind(), ty::FnDef(def, _)
                if self.tr.tcx.item_name(*def).as_str().starts_with("from_str")))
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
        if let Some((x, t)) = self.shared_content(x, t) {
            return self.show(kind, &x, t, spec, out, span);
        }
        if self.tr.adt_is(t, "Location") {
            if kind != "display" {
                return no(span, "this format of a `Location`");
            }
            return self.show(kind, x, self.tr.tcx.types.str_, spec, out, span);
        }
        if self.tr.is_anyhow(t) {
            // It ignores a width.
            return self.show_error(kind, x, spec.alternate(), out, span);
        }
        if self.tr.is_dyn_error(t) {
            if kind != "display" || !spec.plain() {
                return no(span, "this format of a `dyn Error`");
            }
            self.push(format!("std.text.push(mut {out}, {}[0].text)", atom(x)));
            return Ok(());
        }
        let hex = spec.flags >> 25 & 3;
        if kind == "debug" && spec.flags & !(3 << 25) != DEFAULT && !spec.alternate() {
            let item = match t.kind() {
                ty::Adt(_, args) if self.tr.adt_is(t, "Vec") => Some(args.type_at(0)),
                _ => t.builtin_index(),
            };
            if let Some(item) = item.filter(|t| matches!(t.peel_refs().kind(), ty::Int(_) | ty::Uint(_))) {
                // The width applies to each number.
                let x = self.hold(x, Ty::new_imm_ref(self.tr.tcx, self.tr.tcx.lifetimes.re_erased, t), "list", span)?;
                let first = self.temp("first", "bool", "true");
                let each = self.fresh("x");
                let (lines, ()) = self.buffer(|cx| cx.show(kind, &each, item, spec, out, span))?;
                let comma = format!("if !{first} {{ std.text.push(mut {out}, \", \") }}\n{first} = false");
                self.push(format!("std.text.push(mut {out}, \"[\")"));
                self.push(format!("for {each} in {x} {{\n{comma}\n{}\n}}", lines.join("\n")));
                self.push(format!("std.text.push(mut {out}, \"]\")"));
                return Ok(());
            }
        }
        let kind = match hex {
            0 => kind,
            _ if kind != "debug" => kind,
            _ if !matches!(t.kind(), ty::Int(_) | ty::Uint(_)) => {
                let mut rest = spec.clone();
                rest.flags &= !(3 << 25);
                let saved = self.hex.replace(hex == 2);
                let done = self.show(kind, x, t, &rest, out, span);
                self.hex = saved;
                return done;
            }
            1 => "lower_hex",
            _ => "upper_hex",
        };
        let radix = match kind {
            "display" | "debug" => 10,
            "lower_hex" | "upper_hex" => 16,
            "octal" => 8,
            "binary" => 2,
            _ => return no(span, format!("formatting with `{kind}`")),
        };
        let t = if self.tr.adt_is(t, "NonZero") { t.walk().nth(1).unwrap().expect_ty() } else { t };
        if matches!(t.kind(), ty::Int(_) | ty::Uint(_)) {
            if self.is_wide(t) {
                if radix != 10 && radix != 16 {
                    return no(span, "`u128` in this base");
                }
                let signed = matches!(t.kind(), ty::Int(_));
                let (minus, bits) = match (signed, radix) {
                    (false, _) => ("false".to_owned(), x.to_owned()),
                    (true, 10) => (format!("{}.hi < 0", atom(x)), format!("rs.I128.magnitude({x})")),
                    (true, _) => {
                        let bits = format!("rs.U128 {{ hi: {0}.hi.to_u64(), lo: {0}.lo }}", atom(x));
                        ("false".to_owned(), bits)
                    }
                };
                let digits = format!("rs.U128.digits({bits}, {radix}, {})", kind == "upper_hex");
                let line = if spec.plain() && !signed {
                    format!("std.text.push(mut {out}, {digits})")
                } else {
                    format!(
                        "rs.push_number(mut {out}, {minus}, {digits}, \"{}\", {})",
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
            let id = match kind {
                "lower_hex" => "LowerHex",
                "upper_hex" => "UpperHex",
                _ => return no(span, format!("`{t}` in base {radix}")),
            };
            let tcx = self.tr.tcx;
            let found = tcx.all_local_trait_impls(()).keys().copied().find(|d| tcx.item_name(*d).as_str() == id);
            if self.tr.trait_impl(t, found, None).is_none_or(|d| !d.is_local()) {
                return no(span, format!("`{t}` in base {radix}"));
            }
            return self.show_by_hand(found.unwrap(), x, t, &spec.text(), out, span);
        }
        if kind == "display" {
            if let Some(text) = self.demangled_text(x, t, spec) {
                self.push(format!("std.text.push(mut {out}, {text})"));
                return Ok(());
            }
            let text = match t.kind() {
                ty::Str => Some(x.to_owned()),
                // Rust ignores a width here.
                ty::Adt(..) if spec.plain() && self.tr.adt_is(t, "EscapeAscii") => Some(x.to_owned()),
                ty::Bool => Some(format!("rs.bool_text({x})")),
                ty::Char => Some(format!("std.text.from_scalar({x})")),
                ty::Float(ty::FloatTy::F64) if spec.digits().is_some() => {
                    let text = format!("std.text.push_f64_ties_even(mut {out}, {x}, {})", spec.digits().unwrap());
                    self.push(text);
                    return Ok(());
                }
                ty::Adt(..)
                    if self.tr.adt_is(t, "String")
                        || self.tr.adt_is(t, "Box") && t.walk().nth(1).is_some_and(|a| a.expect_ty().is_str()) =>
                {
                    Some(x.to_owned())
                }
                // It ignores a width that has no alignment.
                ty::Adt(..) if self.tr.is_byte_text(t) && spec.plain() => {
                    Some(format!("rs.lossy({})", self.name_bytes(x, t, span)?))
                }
                ty::Adt(..) if self.file_text(x, t).is_some() => self.file_text(x, t),
                ty::Adt(..) if self.tr.cow_of(t).is_some_and(|t| t.is_str()) => Some(format!("rs.CowStr.view({x})")),
                ty::Adt(..) if self.tr.adt_is(t, "ParseIntError") => Some(format!("rs.ParseIntError.text({x})")),
                ty::Adt(..) if self.tr.adt_is(t, "Utf8Error") => Some(format!("rs.Utf8Error.text({x})")),
                ty::Adt(..) if self.tr.adt_is(t, "TryReserveError") => Some(format!("rs.TryReserveError.text({x})")),
                ty::Adt(..) if self.tr.adt_is(t, "TryFromSliceError") => {
                    Some("\"could not convert slice to array\"".into())
                }
                ty::Adt(..) if self.tr.adt_is(t, "FromUtf16Error") => {
                    Some("\"invalid utf-16: lone surrogate found\"".into())
                }
                // It ignores a width.
                ty::Adt(..) if self.tr.adt_is(t, "PodCastError") && spec.plain() => {
                    Some(format!("rs.PodCastError.text({x})"))
                }
                ty::Adt(..) if self.tr.is_random_error(t) && spec.plain() => {
                    Some(format!("\"OS Error: ${{{x}.code}}\""))
                }
                ty::Adt(..) if self.tr.adt_is(t, "TryFromIntError") => Some(format!("rs.TryFromIntError.text({x})")),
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
                return self.show_by_hand(trait_id.unwrap(), x, t, &spec.text(), out, span);
            }
        } else if kind == "display" {
            return no(span, format!("`Display` of `{t}`"));
        }
        if !spec.plain() && spec.flags != DEFAULT | 1 << 23 {
            // The width applies to each leaf.
            if !matches!(t.kind(), ty::Str | ty::Char | ty::Bool) {
                return no(span, "a width or precision for a structure");
            }
            // Rust pads no text or char in quotes.
            if !t.is_bool() {
                return self.debug_onto(x, t, "false", out, span);
            }
            let piece = self.temp("piece", "str", "\"\"");
            self.debug_onto(x, t, "false", &piece, span)?;
            self.push(format!("rs.push_padded(mut {out}, {piece}, {})", spec.text()));
            return Ok(());
        }
        self.debug_onto(x, t, if spec.alternate() { "true" } else { "false" }, out, span)
    }

    /// Append what an implementation in the crate writes.
    fn show_by_hand(&mut self, id: DefId, x: &str, t: Ty<'tcx>, spec: &str, out: &str, span: Span) -> R<()> {
        let tcx = self.tr.tcx;
        let method = tcx.associated_items(id).in_definition_order().find(|i| i.is_fn()).unwrap().def_id;
        let (def, args) = self.resolve(method, tcx.mk_args(&[t.into()]), span)?;
        let name = self.tr.lone_instance(def, args, span)?;
        self.calls.insert(name.clone());
        let f = self.temp("f", "rs.Formatter", &format!("rs.Formatter.new({spec})"));
        self.push(format!("if {name}({x}, mut {f}) is .Err(_) {{ rs.panic<()>(\"a Display implementation returned an error unexpectedly: Error\") }}"));
        self.push(format!("std.text.push(mut {out}, {f}.out)"));
        Ok(())
    }

    /// `f.debug_struct(name).field(..).finish()` and its relatives.
    pub fn debug_chain(&mut self, e: ExprId, span: Span) -> R<()> {
        let mut steps = Vec::new();
        let mut at = e;
        let (kind, place, title) = loop {
            let inner = self.borrowed_arg(at);
            let inner = match &self.thir[inner].kind {
                ExprKind::Deref { arg } => self.borrowed_arg(*arg),
                _ => inner,
            };
            let ExprKind::Call { fun, args, .. } = &self.thir.clone()[inner].kind else {
                return no(span, "a debug builder that is kept");
            };
            let ty::FnDef(def, _) = *self.et(*fun).kind() else { return no(span, "a debug builder") };
            let method = self.tr.tcx.item_name(def).to_string();
            match method.as_str() {
                "debug_list" | "debug_tuple" | "debug_struct" => {
                    let title = args.get(1).map(|&a| self.val(a)).transpose()?.unwrap_or_default();
                    break (method, self.mut_place(args[0])?, title);
                }
                "field" | "entries" | "entry" => {
                    steps.push((method, args.to_vec()));
                    at = args[0];
                }
                _ => return no(span, format!("`{method}` on a debug builder")),
            }
        };
        steps.reverse();
        let mut fields = Vec::new();
        for (method, args) in steps {
            match (kind.as_str(), method.as_str()) {
                ("debug_tuple", "field") => fields.push((String::new(), args[1])),
                ("debug_struct", "field") => fields.push((unquoted(&self.val(args[1])?).to_owned(), args[2])),
                ("debug_list", "entries") if fields.is_empty() => fields.push((String::new(), args[1])),
                _ => return no(span, format!("`{method}` on this debug builder")),
            }
        }
        if kind == "debug_list" {
            let [(_, items)] = &fields[..] else { return no(span, "a debug list of this form") };
            let pipe = self.into_pipe_any(*items)?;
            let item = pipe.item;
            let shown = self.tr.ty(item, span)?;
            let list = self.temp("entries", &format!("Vec<{shown}>"), "[]");
            self.each(pipe, Vec::new(), None, "x", span, &mut |cx, x| {
                let x = cx.passed(&x, item);
                cx.push(format!("{list}.push({x})"));
                Ok(())
            })?;
            let of = Ty::new_slice(self.tr.tcx, item);
            return self.debug_onto(&list, of, &format!("{place}.spec.alternate"), &format!("{place}.out"), span);
        }
        if !title.starts_with('"') {
            return no(span, "a debug builder with a computed name");
        }
        // The parts go to a function of their own, as a derived `Debug` does.
        let mut params = Vec::new();
        let mut given = Vec::new();
        let mut parts = Vec::new();
        for (i, (label, e)) in fields.iter().enumerate() {
            let t = self.et(*e);
            // `&dyn Debug` hides the type under a coercion.
            let mut from = self.peel(*e);
            while let ExprKind::PointerCoercion { source, .. } = &self.thir[from].kind {
                from = self.peel(*source);
            }
            let t = if t.peel_refs().is_trait() { self.et(from) } else { t };
            given.push(self.view(self.borrowed_arg(from))?);
            params.push(format!("x{i}: {}", self.tr.ty(t.peel_refs(), span)?));
            parts.push((label.clone(), format!("x{i}"), t));
        }
        let title = unquoted(&title);
        let (open, close) = match (kind.as_str(), parts.is_empty()) {
            (_, true) => (title.to_owned(), ""),
            ("debug_tuple", _) => (format!("{title}("), ")"),
            _ => (format!("{title} {{"), "}"),
        };
        let saved = std::mem::take(&mut self.calls);
        let lines = self.debug_fields(&open, close, parts, span);
        let calls = std::mem::replace(&mut self.calls, saved);
        let lines = lines?;
        let name = self.tr.unique(format!("debug_parts_{}", title.to_lowercase()));
        self.tr.fns.push(FnOut {
            name: name.clone(),
            head: format!("fn {name}(mut out: str, {}, alternate: bool)", params.join(", ")),
            result: String::new(),
            body: crate::exprs::braces(&lines),
            calls,
            needs: BTreeSet::new(),
        });
        self.calls.insert(name.clone());
        self.push(format!("{name}(mut {place}.out, {}, {place}.spec.alternate)", given.join(", ")));
        Ok(())
    }

    fn debug_onto(&mut self, x: &str, t: Ty<'tcx>, alternate: &str, out: &str, span: Span) -> R<()> {
        let line = self.debug_line(x, t, alternate, out, span)?;
        self.push(line);
        Ok(())
    }

    /// The call that appends the `Debug` form of a value.
    pub fn debug_line(&mut self, x: &str, t: Ty<'tcx>, alternate: &str, out: &str, span: Span) -> R<String> {
        let t = t.peel_refs();
        if let Some(line) = self.hex_line(x, t, alternate, out, span)? {
            return Ok(line);
        }
        if let Some((x, t)) = self.shared_content(x, t) {
            return self.debug_line(&x, t, alternate, out, span);
        }
        if let Some(inner) = t.boxed_ty().filter(|t| t.is_sized(self.tr.tcx, self.tr.env())) {
            return self.debug_line(&format!("{}.view()", atom(x)), inner, alternate, out, span);
        }
        Ok(match t.kind() {
            ty::Bool => format!("std.text.push(mut {out}, rs.bool_text({x}))"),
            ty::Str => format!("rs.push_debug(mut {out}, {x})"),
            ty::Char => format!("rs.push_debug_char(mut {out}, {x})"),
            ty::Int(_) if self.is_wide(t) => {
                let digits = format!("rs.U128.digits(rs.I128.magnitude({x}), 10, false)");
                let minus = format!("{}.hi < 0", atom(x));
                format!("if {minus} {{ std.text.push(mut {out}, \"-\") }}\nstd.text.push(mut {out}, {digits})")
            }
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
            ty::Adt(..) if self.tr.is_anyhow(t) => format!("rs.Error.debug(mut {out}, {x}, {alternate})"),
            ty::Adt(..) if self.tr.adt_is(t, "String") || t.boxed_ty().is_some_and(|t| t.is_str()) => {
                format!("rs.push_debug(mut {out}, {x})")
            }
            ty::Adt(_, args) if self.tr.adt_is(t, "NonZero") => {
                return self.debug_line(x, args.type_at(0), alternate, out, span);
            }
            _ if self.shows_as_file(t) => return self.show_file(x, t, alternate, out, span),
            ty::Adt(..) if self.tr.is_weak(t) => format!("std.text.push(mut {out}, \"(Weak)\")"),
            ty::Adt(..) if self.tr.adt_is(t, "PhantomData") => format!("std.text.push(mut {out}, \"PhantomData\")"),
            // There is no such error on Unix.
            ty::Adt(..) if self.tr.adt_is(t, "PathPersistError") => {
                format!("std.text.push(mut {out}, \"PathPersistError\")")
            }
            // No thread pool is refused.
            ty::Adt(..) if self.tr.adt_is(t, "ThreadPoolBuildError") => {
                format!("std.text.push(mut {out}, \"ThreadPoolBuildError\")")
            }
            ty::Adt(..) if self.tr.adt_is(t, "ParseIntError") => {
                format!("rs.ParseIntError.debug(mut {out}, {x}, {alternate})")
            }
            ty::Adt(..) if self.tr.adt_is(t, "PodCastError") => {
                format!("std.text.push(mut {out}, rs.PodCastError.text({x}))")
            }
            ty::Adt(..) if self.tr.adt_is(t, "TryFromIntError") => {
                format!("std.text.push(mut {out}, rs.TryFromIntError.debug({x}, {alternate}))")
            }
            ty::Adt(..) if self.tr.adt_is(t, "TryFromSliceError") => {
                let pretty = "TryFromSliceError(\\n    (),\\n)";
                format!(
                    "std.text.push(mut {out}, if {alternate} {{ \"{pretty}\" }} else {{ \"TryFromSliceError(())\" }})"
                )
            }
            ty::Adt(def, _) if self.tr.path(def.did()) == "std::fmt::Error" => {
                format!("std.text.push(mut {out}, \"Error\")")
            }
            ty::Adt(..) if self.tr.adt_is(t, "Utf8Error") => {
                format!("std.text.push(mut {out}, rs.Utf8Error.debug({x}, {alternate}))")
            }
            ty::Adt(..) if self.tr.adt_is(t, "FromUtf8Error") => {
                format!("rs.FromUtf8Error.debug(mut {out}, {x}, {alternate})")
            }
            ty::Adt(..) if self.tr.adt_is(t, "FromUtf16Error") => {
                format!("rs.FromUtf16Error.debug(mut {out}, {alternate})")
            }
            ty::Adt(..) if self.tr.adt_is(t, "DecodeUtf16Error") => {
                format!("rs.DecodeUtf16Error.debug(mut {out}, {x}, {alternate})")
            }
            ty::Adt(..) if self.tr.is_random_error(t) => format!("rs.RandomError.debug(mut {out}, {x}, {alternate})"),
            ty::Adt(..) if self.tr.adt_is(t, "RefCell") || self.tr.adt_is(t, "Discriminant") => {
                return no(span, format!("`Debug` of a `{t}`"));
            }
            ty::Adt(..) if self.tr.adt_is(t, "Ordering") => format!("std.text.push(mut {out}, rs.ordering_text({x}))"),
            _ => {
                let name = self.debug_helper(t, span)?;
                self.calls.insert(name.clone());
                format!("{name}(mut {out}, {x}, {alternate})")
            }
        })
    }

    fn debug_helper(&mut self, t: Ty<'tcx>, span: Span) -> R<String> {
        let shown = self.tr.ty(t, span)?;
        let failing = self.tr.failing && self.tr.has_table(t);
        let mark = format!("{}{}", self.hex_mark(), if failing { "_failing" } else { "" });
        let key = format!("debug{mark} {shown}{}", self.tr.marks(t));
        let short = self.tr.short(t);
        if let Some(known) = self.tr.known_helper(&key) {
            return Ok(known);
        }
        let name = self.tr.reserve_helper(key, format!("debug{mark}_{short}"));
        let saved = std::mem::take(&mut self.calls);
        let made = self.buffer(|cx| cx.debug_body(t, span));
        let calls = std::mem::replace(&mut self.calls, saved);
        // The next function that asks for it finds only its name.
        let (lines, ()) = made.inspect_err(|_| {
            self.tr.failed.insert(name.clone());
        })?;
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
        if self.by_hand(t) {
            let id = tcx.get_diagnostic_item(rustc_span::sym::Debug).unwrap();
            let spec = Spec::plain_spec().text().replace("alternate: false", "alternate: alternate");
            return self.show_by_hand(id, "x", t, &spec, "out", span);
        }
        if let Some(inner) = self.tr.lock_of(t) {
            return self.debug_lock(inner, span);
        }
        let item = match t.kind() {
            ty::Slice(item) | ty::Array(item, _) => Some(*item),
            ty::Adt(_, args) if self.tr.is_shared_list(t) => args.type_at(0).builtin_index(),
            ty::Adt(_, args) if self.tr.adt_is(t, "Vec") || self.tr.adt_is(t, "Box") && args.type_at(0).is_slice() => {
                Some(args.type_at(0).builtin_index().filter(|_| self.tr.adt_is(t, "Box")).unwrap_or(args.type_at(0)))
            }
            _ => None,
        };
        // A failed assertion may show a set with `RandomState` in any order, as Rust itself does.
        let table = matches!(t.kind(), ty::Adt(_, args) if self.tr.failing
            && self.tr.adt_is(t, "HashSet")
            && self.tr.adt_is(args.type_at(1), "RandomState")
            && self.tr.text_key(args.type_at(0)).is_none());
        let mut part = "[i]";
        if let (true, ty::Adt(_, args)) = (table, t.kind()) {
            let key = self.tr.table_key(args.type_at(0), span)?;
            part = if key.is_some() { "[i].key" } else { "[i]" };
            let shown = key.map_or_else(|| self.tr.ty(args.type_at(0), span), Ok)?;
            self.push(format!("let items: [{shown}] = std.Set.items_view(x)"));
        }
        let (item, x, open, close) = match t.kind() {
            ty::Adt(_, args) if table => (Some(args.type_at(0)), "items", "{", "}"),
            _ => (item, "x", "[", "]"),
        };
        if let Some(item) = item {
            let plain = self.debug_line(&format!("{x}{part}"), item, "false", "out", span)?;
            let pretty = self.debug_line(&format!("{x}{part}"), item, "true", "part", span)?;
            self.push(format!("std.text.push(mut out, \"{open}\")"));
            self.push(format!("if alternate && {x}.len() > 0 {{ std.text.push(mut out, \"\\n\") }}"));
            self.push(format!(
                "for i in 0..{x}.len() {{\nif alternate {{\nlet part: str = \"\"\n{pretty}\nrs.push_indented(mut out, \"\", part)\n}} else {{\nif i > 0 {{ std.text.push(mut out, \", \") }}\n{plain}\n}}\n}}"
            ));
            self.push(format!("std.text.push(mut out, \"{close}\")"));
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
                        self.no_array_key(t, "`Debug`", span)?;
                        let k = self.lent("k", args.type_at(0));
                        let key = self.debug_line(&k, args.type_at(0), "false", "out", span)?;
                        let value = if self.tr.adt_is(t, "BTreeMap") {
                            let v = self.lent("v", args.type_at(1));
                            format!(
                                "\nstd.text.push(mut out, \": \")\n{}",
                                self.debug_line(&v, args.type_at(1), "false", "out", span)?
                            )
                        } else {
                            String::new()
                        };
                        self.push("if alternate { rs.panic<()>(\"pretty maps are not translated\") }");
                        self.push("std.text.push(mut out, \"{\")");
                        let items = if value.is_empty() {
                            "k in std.BTreeSet.to_vec_cloned(x)"
                        } else {
                            "(k, v) in std.BTreeMap.entries_cloned(x)"
                        };
                        self.push("let first = true");
                        self.push(format!("for {items} {{\nif !first {{ std.text.push(mut out, \", \") }}\nfirst = false\n{key}{value}\n}}"));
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

    /// Whether `Debug` for this type is written by hand in the crate.
    pub fn by_hand(&self, t: Ty<'tcx>) -> bool {
        let ty::Adt(def, _) = t.kind() else { return false };
        let trait_id = self.tr.tcx.get_diagnostic_item(rustc_span::sym::Debug);
        def.did().is_local()
            && self.tr.trait_impl(t, trait_id, None).is_some_and(|found| !self.tr.tcx.is_automatically_derived(found))
    }

    /// Only a derived `Debug` follows from the fields.
    fn derived_debug(&self, t: Ty<'tcx>, span: Span) -> R<()> {
        if !self.tr.lent_fields(t).is_empty() {
            return no(span, "`Debug` of a struct with a `&mut` field");
        }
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

/// What is between the quotes of a literal, which can end with a quote itself.
fn unquoted(literal: &str) -> &str {
    literal.strip_prefix('"').and_then(|l| l.strip_suffix('"')).unwrap_or(literal)
}
