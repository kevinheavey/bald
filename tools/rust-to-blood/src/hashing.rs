//! `FxHasher` and XXH3, whose results Bald keeps and compares.
use crate::exprs::Cx;
use crate::tr::{R, Tr, no};
use rustc_middle::thir::ExprId;
use rustc_middle::ty::consts::ConstExt;
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;

impl<'tcx> Tr<'tcx> {
    fn is_xxh3(&self, t: Ty<'tcx>) -> bool {
        matches!(t.kind(), ty::Adt(def, _) if self.path(def.did()).starts_with("twox_hash::XxHash3_"))
    }
}

impl<'a, 'tcx> Cx<'a, 'tcx> {
    pub fn hash_call(&mut self, name: &str, args: &[ExprId], output: Ty<'tcx>, span: Span) -> R<Option<String>> {
        // Without a secret, only a short input has a hash.
        if name == "Hasher::oneshot_with_seed_and_secret" && self.tr.ty(output, span)? == "Result<rs.U128, ()>" {
            let given = self.operands(args, |cx, i, e| if i == 0 { cx.val(e) } else { cx.view(e) })?;
            if !matches!(self.et(self.uncoerced(args[1])).peel_refs().kind(), ty::Array(_, n) if n.try_to_target_usize(self.tr.tcx) == Some(0))
            {
                return no(span, "a hash with a secret");
            }
            let input = self.hold(&given[2], self.et(args[2]), "input", span)?;
            let hash = format!("rs.xxh3_128({}, {input})", given[0]);
            return Ok(Some(self.temp(
                "hash",
                "Result<rs.U128, ()>",
                &format!("if {input}.len() <= 240 {{ .Ok({hash}) }} else {{ .Err(()) }}"),
            )));
        }
        // An inherent function, which has the name of the trait that has none like it.
        if name == "Hasher::oneshot" || name == "Hasher::oneshot_with_seed" {
            let short = output == self.tr.tcx.types.u64;
            if !short && output != self.tr.tcx.types.u128 {
                return Ok(None);
            }
            let given = self.operands(args, |cx, i, e| if i + 1 == args.len() { cx.view(e) } else { cx.val(e) })?;
            let (input, seed) = (given.last().unwrap(), if args.len() == 2 { &given[0] } else { "0" });
            return Ok(Some(format!("rs.xxh3_{}({seed}, {input})", if short { 64 } else { 128 })));
        }
        if let Some(done) = self.xxh3_call(name, args, output)? {
            return Ok(Some(done));
        }
        if matches!(name, "BuildHasher::hash_one" | "BuildHasher::build_hasher")
            && self.tr.adt_is(self.et(args[0]).peel_refs(), "FxBuildHasher")
        {
            let hasher = self.temp("hasher", "rs.FxHasher", "rs.FxHasher.new()");
            if name == "BuildHasher::build_hasher" {
                return Ok(Some(format!("move {hasher}")));
            }
            let value = self.val(args[1])?;
            let value = self.hold(&value, self.et(args[1]), "hashed", span)?;
            self.hash_value(&hasher, &value, self.et(args[1]).peel_refs(), span)?;
            return Ok(Some(format!("rs.FxHasher.finish({hasher})")));
        }
        let hasher = match name {
            "FxHasher::default" | "Default::default" => output,
            "Hash::hash" => self.et(args[1]).peel_refs(),
            _ if name.starts_with("Hasher::") && !args.is_empty() => self.et(args[0]).peel_refs(),
            _ => return Ok(None),
        };
        if !self.tr.adt_is(hasher, "FxHasher") {
            return Ok(None);
        }
        let method = name.split_once("::").unwrap().1;
        match method {
            "default" => return Ok(Some("rs.FxHasher.new()".into())),
            "finish" => {
                let hasher = self.place(args[0])?;
                return Ok(Some(format!("rs.FxHasher.finish({hasher})")));
            }
            "hash" => {
                let value = self.view(args[0])?;
                let t = self.et(args[0]).peel_refs();
                let value = self.hold(&value, self.et(args[0]), "hashed", span)?;
                let hasher = self.mut_place(args[1])?;
                self.hash_value(&hasher, &value, t, span)?;
            }
            "write" => {
                let bytes = self.view(args[1])?;
                let hasher = self.mut_place(args[0])?;
                self.push(format!("rs.FxHasher.write(mut {hasher}, {bytes})"));
            }
            "write_u8" | "write_u16" | "write_u32" | "write_u64" | "write_usize" => {
                let x = self.val(args[1])?;
                let x = self.cast(self.et(args[1]), self.tr.tcx.types.u64, &x, span)?;
                let hasher = self.mut_place(args[0])?;
                self.push(format!("rs.FxHasher.write_u64(mut {hasher}, {x})"));
            }
            _ => return Ok(None),
        }
        Ok(Some("()".into()))
    }

    /// A hasher of `twox_hash`, which keeps what it is given.
    fn xxh3_call(&mut self, name: &str, args: &[ExprId], output: Ty<'tcx>) -> R<Option<String>> {
        let Some(method) = name.strip_prefix("Hasher::").or(name.strip_prefix("Default::")) else { return Ok(None) };
        if matches!(method, "new" | "default" | "with_seed") && self.tr.is_xxh3(output) {
            let seed = args.first().map_or(Ok("0".to_owned()), |&a| self.val(a))?;
            return Ok(Some(format!("rs.Xxh3 {{ seed: {seed}, data: [] }}")));
        }
        let Some(&hasher) = args.first().filter(|&&a| self.tr.is_xxh3(self.et(a).peel_refs())) else {
            return Ok(None);
        };
        Ok(Some(match method {
            "write" => {
                let bytes = self.view(args[1])?;
                let hasher = self.mut_place(hasher)?;
                self.push(format!("{hasher}.data.push_bytes({bytes})"));
                "()".into()
            }
            "finish" | "finish_128" => {
                let hasher = self.place(hasher)?;
                let bits = if output == self.tr.tcx.types.u64 { 64 } else { 128 };
                format!("rs.xxh3_{bits}({hasher}.seed, {hasher}.data)")
            }
            _ => return Ok(None),
        }))
    }

    fn hash_value(&mut self, hasher: &str, x: &str, t: Ty<'tcx>, span: Span) -> R<()> {
        let tcx = self.tr.tcx;
        let text = match t.kind() {
            ty::Str => format!("rs.FxHasher.write_str(mut {hasher}, {x})"),
            ty::Adt(..) if self.tr.adt_is(t, "String") => format!("rs.FxHasher.write_str(mut {hasher}, {x})"),
            ty::Slice(item) if *item == tcx.types.u8 => format!("rs.FxHasher.write_slice(mut {hasher}, {x})"),
            ty::Adt(_, args) if self.tr.adt_is(t, "Vec") && args.type_at(0) == tcx.types.u8 => {
                format!("rs.FxHasher.write_slice(mut {hasher}, {x})")
            }
            ty::Uint(kind) if *kind != ty::UintTy::U128 => {
                let x = self.cast(t, tcx.types.u64, x, span)?;
                format!("rs.FxHasher.write_u64(mut {hasher}, {x})")
            }
            ty::Tuple(ts) => {
                for (i, t) in ts.iter().enumerate() {
                    self.hash_value(hasher, &format!("{x}.{i}"), t.peel_refs(), span)?;
                }
                return Ok(());
            }
            _ => return no(span, format!("hashing a `{t}`")),
        };
        self.push(text);
        Ok(())
    }
}
