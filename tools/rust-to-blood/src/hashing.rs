//! `FxHasher` and XXH3, whose results Bald keeps and compares.
use crate::exprs::Cx;
use crate::tr::{R, Tr, no};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_middle::thir::ExprId;
use rustc_middle::ty::consts::ConstExt;
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;

impl<'tcx> Tr<'tcx> {
    /// The hasher that `hashbrown` has by default.
    pub fn is_foldhash(&self, t: Ty<'tcx>) -> bool {
        matches!(t.kind(), ty::Adt(def, _) if self.path(def.did()) == "foldhash::fast::RandomState")
    }
}

impl<'a, 'tcx> Cx<'a, 'tcx> {
    /// The body of `bald_name_table::keyed::Keys::get`. Rust draws the keys once in each process and
    /// keeps them in a static, which Blood doesn't have. Here they are always the same: the first bits
    /// of the fractions of the square roots of 2, 3 and 5. So the hash gives no protection against names
    /// that were made to have the same one.
    pub fn fixed_keys(&mut self, def: LocalDefId, keys: Ty<'tcx>, span: Span) -> R<Option<String>> {
        let tcx = self.tr.tcx;
        // In another crate the path starts with the module that this crate is there.
        let named = |def: DefId, name: &str| self.tr.path(def) == name || self.tr.full_path(def) == name;
        // It asks the C library through pointers, or else `memchr`.
        if named(def.to_def_id(), "bald_byte_search::find") {
            return Ok(Some(format!("std.bytes.find_byte_opt({}, {})", self.given[1].0, self.given[0].0)));
        }
        let ty::Adt(of, _) = keys.kind() else { return Ok(None) };
        if tcx.item_name(def).as_str() != "get" || !named(of.did(), "bald_name_table::keyed::Keys") {
            return Ok(None);
        }
        // Nothing else calls it.
        let drawn = tcx
            .hir_crate_items(())
            .definitions()
            .find(|&d| tcx.def_kind(d) == DefKind::Fn && named(d.to_def_id(), "bald_name_table::keyed::draw"));
        self.tr.translated.extend(drawn);
        let shown = self.tr.ty(keys, span)?;
        Ok(Some(format!("{shown} {{ f0: [0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b] }}")))
    }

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
        // `foldhash` has other numbers in each run, so these are as good.
        if matches!(name, "BuildHasher::hash_one" | "BuildHasher::build_hasher")
            && (self.tr.adt_is(self.et(args[0]).peel_refs(), "FxBuildHasher")
                || name.ends_with("hash_one") && self.tr.is_foldhash(self.et(args[0]).peel_refs()))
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

    pub fn hash_value(&mut self, hasher: &str, x: &str, t: Ty<'tcx>, span: Span) -> R<()> {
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
