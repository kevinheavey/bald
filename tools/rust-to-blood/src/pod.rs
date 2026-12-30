//! The safe functions of `bytemuck`: records as the bytes that they are in Rust,
//! read and written field by field, with the offsets that rustc gives them.
use crate::exprs::{Cx, atom};
use crate::tr::{FnOut, R, no};
use rustc_middle::thir::ExprId;
use rustc_middle::ty::consts::ConstExt;
use rustc_middle::ty::{self, GenericArgsRef, Ty};
use rustc_span::Span;
use std::collections::BTreeSet;

/// A field: its name, type and offset.
type Part<'tcx> = (String, Ty<'tcx>, u64);

impl<'tcx> Cx<'_, 'tcx> {
    fn size_and_align(&self, t: Ty<'tcx>, span: Span) -> R<(u64, u64)> {
        let layout = self.tr.tcx.layout_of(self.tr.env().as_query_input(t));
        let layout = layout.map_err(|_| (span, "a size".to_owned()))?;
        Ok((layout.size.bytes(), layout.align.abi.bytes()))
    }

    /// The fields of a struct, in the order of their offsets.
    fn pod_parts(&mut self, t: Ty<'tcx>, span: Span) -> R<Vec<Part<'tcx>>> {
        let ty::Adt(def, _) = t.kind() else { return no(span, format!("the bytes of `{t}`")) };
        if !def.is_struct() || !def.did().is_local() {
            return no(span, format!("the bytes of `{t}`"));
        }
        let layout = self.tr.tcx.layout_of(self.tr.env().as_query_input(t));
        let layout = layout.map_err(|_| (span, "a size".to_owned()))?;
        let mut parts = Vec::new();
        for i in 0..def.non_enum_variant().fields.len() {
            let (name, of) = self.field(t, i, span)?;
            parts.push((name, of, layout.fields.offset(i).bytes()));
        }
        parts.sort_by_key(|p| p.2);
        Ok(parts)
    }

    fn array_of(&self, t: Ty<'tcx>, span: Span) -> R<Option<(Ty<'tcx>, u64)>> {
        let ty::Array(item, n) = t.kind() else { return Ok(None) };
        let Some(n) = n.try_to_target_usize(self.tr.tcx) else { return no(span, "array length") };
        Ok(Some((*item, n)))
    }

    /// The function that reads a `t` at an offset.
    fn pod_reader(&mut self, t: Ty<'tcx>, span: Span) -> R<String> {
        let shown = self.tr.ty(t, span)?;
        let mut calls = BTreeSet::new();
        let body = if let Some(name) = self.int_name(t).filter(|_| t.is_integral()) {
            let size = self.size_and_align(t, span)?.0;
            let bytes: Vec<_> = (0..size)
                .map(|i| match i {
                    0 => format!("b[at].to_{name}()"),
                    _ => format!("b[at + {i}].to_{name}() << {}", 8 * i),
                })
                .collect();
            if name == "u8" { "b[at]".to_owned() } else { bytes.join(" | ") }
        } else if let Some((item, n)) = self.array_of(t, span)? {
            let size = self.size_and_align(item, span)?.0;
            let read = self.pod_reader(item, span)?;
            if n > 64 {
                return no(span, "reading an array of more than 64 items");
            }
            calls.insert(read.clone());
            let items: Vec<_> = (0..n).map(|i| format!("{read}(b, at + {})", i * size)).collect();
            format!("[{}]", items.join(", "))
        } else {
            let mut fields = Vec::new();
            for (name, of, offset) in self.pod_parts(t, span)? {
                let read = self.pod_reader(of, span)?;
                let at = if offset == 0 { "at".to_owned() } else { format!("at + {offset}") };
                fields.push(format!("{name}: {read}(b, {at})"));
                calls.insert(read);
            }
            format!("{shown} {{\n{}\n}}", fields.join("\n"))
        };
        let name = format!("read_{}", self.tr.short(t));
        self.tr.helper(format!("read {shown}"), name, |_, name| {
            Ok(FnOut {
                name: name.to_owned(),
                head: format!("@overflow(wrap)\npub fn {name}(b: [u8], at: u64)"),
                result: format!(" -> {shown}"),
                body: format!("{{\n{body}\n}}"),
                calls,
                needs: BTreeSet::new(),
            })
        })
    }

    /// The function that adds the bytes of a `t` to a list.
    fn pod_writer(&mut self, t: Ty<'tcx>, span: Span) -> R<String> {
        let shown = self.tr.ty(t, span)?;
        let mut calls = BTreeSet::new();
        let body = if let Some(name) = self.int_name(t).filter(|_| t.is_integral()) {
            let size = self.size_and_align(t, span)?.0;
            let bytes: Vec<_> = (0..size)
                .map(|i| match i {
                    _ if name == "u8" => "out.push(x)".to_owned(),
                    0 => "out.push(x.to_u8())".to_owned(),
                    _ => format!("out.push((x >> {}).to_u8())", 8 * i),
                })
                .collect();
            bytes.join("\n")
        } else if let Some((item, _)) = self.array_of(t, span)? {
            let write = self.pod_writer(item, span)?;
            calls.insert(write.clone());
            format!("for item in x {{ {write}(mut out, item) }}")
        } else {
            let mut lines = Vec::new();
            let mut end = 0;
            for (name, of, offset) in self.pod_parts(t, span)? {
                if offset != end {
                    return no(span, format!("the bytes of `{t}`, which has gaps"));
                }
                end += self.size_and_align(of, span)?.0;
                let write = self.pod_writer(of, span)?;
                lines.push(format!("{write}(mut out, x.{name})"));
                calls.insert(write);
            }
            lines.join("\n")
        };
        let name = format!("write_{}", self.tr.short(t));
        self.tr.helper(format!("write {shown}"), name, |_, name| {
            Ok(FnOut {
                name: name.to_owned(),
                head: format!("@overflow(wrap)\npub fn {name}(mut out: Vec<u8>, x: {shown})"),
                result: String::new(),
                body: format!("{{\n{body}\n}}"),
                calls,
                needs: BTreeSet::new(),
            })
        })
    }

    pub fn pod_call(
        &mut self,
        name: &str,
        generic: GenericArgsRef<'tcx>,
        args: &[ExprId],
        span: Span,
    ) -> R<Option<String>> {
        let wrong = |cx: &mut Self, test: String, message: &str| {
            cx.push(format!("if {test} {{ rs.panic<()>(\"{name}>{message}\") }}"));
        };
        Ok(Some(match name {
            "pod_read_unaligned" => {
                let t = generic.types().next().unwrap();
                let size = self.size_and_align(t, span)?.0;
                let read = self.pod_reader(t, span)?;
                let x = self.view(args[0])?;
                let x = self.hold(&x, self.et(args[0]), "bytes", span)?;
                wrong(self, format!("{x}.len() != {size}"), "SizeMismatch");
                self.calls.insert(read.clone());
                format!("{read}({x}, 0)")
            }
            "bytes_of" => {
                let t = generic.types().next().unwrap();
                let write = self.pod_writer(t, span)?;
                let x = self.steady(args[0])?;
                let list = self.temp("bytes", "Vec<u8>", "[]");
                self.calls.insert(write.clone());
                self.push(format!("{write}(mut {list}, {x})"));
                format!("{list}[..]")
            }
            "cast_slice" => {
                let mut types = generic.types();
                let (from, to) = (types.next().unwrap(), types.next().unwrap());
                let ((a, _), (b, align)) = (self.size_and_align(from, span)?, self.size_and_align(to, span)?);
                if align != 1 || a == 0 || b == 0 {
                    // Rust panics if the address does not fit.
                    return no(span, format!("`cast_slice` to `{to}`"));
                }
                let x = self.view(args[0])?;
                let x = self.hold(&x, self.et(args[0]), "items", span)?;
                if from == to {
                    return Ok(Some(x));
                }
                let bytes = if self.is_byte(from) {
                    x
                } else {
                    let write = self.pod_writer(from, span)?;
                    let list = self.temp("bytes", "Vec<u8>", &format!("Vec.with_capacity({}.len() * {a})", atom(&x)));
                    self.calls.insert(write.clone());
                    self.push(format!("for item in {x} {{ {write}(mut {list}, item) }}"));
                    list
                };
                if self.is_byte(to) {
                    return Ok(Some(if bytes.ends_with(']') { bytes } else { format!("{bytes}[..]") }));
                }
                if a % b != 0 {
                    wrong(self, format!("{bytes}.len() % {b} != 0"), "OutputSliceWouldHaveSlop");
                }
                let read = self.pod_reader(to, span)?;
                let shown = self.tr.ty(to, span)?;
                let list =
                    self.temp("items", &format!("Vec<{shown}>"), &format!("Vec.with_capacity({bytes}.len() / {b})"));
                let i = self.fresh("i");
                self.calls.insert(read.clone());
                self.push(format!("for {i} in 0..{bytes}.len() / {b} {{ {list}.push({read}({bytes}, {i} * {b})) }}"));
                format!("{list}[..]")
            }
            _ => return Ok(None),
        }))
    }

    fn is_byte(&self, t: Ty<'tcx>) -> bool {
        matches!(t.kind(), ty::Uint(ty::UintTy::U8))
    }
}
