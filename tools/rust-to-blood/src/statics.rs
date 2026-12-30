//! Statics whose value a `const fn` computes or that hold references. rustc has
//! such a value only as bytes, which are read here by the layout of their type.
use crate::tr::{R, Tr, no, unsuffixed};
use rustc_hir::def_id::DefId;
use rustc_middle::mir::interpret::ConstAllocation;
use rustc_middle::mir::interpret::{AllocRange, GlobalAlloc};
use rustc_middle::ty::consts::ConstExt;
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;

impl<'tcx> Tr<'tcx> {
    /// The text of a static that never changes, as a constant's.
    pub fn static_value(&mut self, def: DefId, t: Ty<'tcx>, span: Span) -> R<String> {
        let at = self.tcx.def_span(def);
        let refused = || no(at, "a static whose value is computed or holds references");
        let Ok(bytes) = self.tcx.eval_static_initializer(def) else { return refused() };
        let Some(mut value) = self.stored(t, bytes, 0) else {
            let Some(text) = self.plain_static(bytes, t, span)? else { return refused() };
            let (shown, name) = (self.ty(t, span)?, self.unique(self.tcx.item_name(def).to_string()));
            self.constants.insert(name.clone(), format!("pub const {name}: {shown} = {}\n", unsuffixed(&text)));
            self.constant_types.insert(name.clone(), shown);
            self.constant_names.insert(def, Some(name.clone()));
            return Ok(name);
        };
        if let ty::Ref(_, of, _) = *t.kind()
            && let ty::Slice(item) | ty::Array(item, _) = *of.kind()
        {
            // A list that the static itself refers to can be the constant.
            let count = value.to_branch().len() as u64;
            value.ty = Ty::new_array(self.tcx, item, count);
        }
        let t = value.ty;
        if !self.can_leave(value) {
            return refused();
        }
        let text = self.valtree(value, span)?;
        let shown = self.ty(t, span)?;
        let views = t.is_ref() || self.holds_view(t);
        let name = self.tcx.item_name(def).to_string();
        let made = if views {
            // Blood has no constant with views inside.
            let name = self.unique(format!("{}_const", name.to_lowercase()));
            self.constants.insert(name.clone(), format!("\nfn {name}() -> {shown} {{\n{}\n}}\n", unsuffixed(&text)));
            format!("{name}()")
        } else {
            let name = self.unique(name);
            self.constants.insert(name.clone(), format!("pub const {name}: {shown} = {}\n", unsuffixed(&text)));
            name
        };
        self.constant_types.insert(made.clone(), shown);
        self.constant_names.insert(def, Some(made.clone()));
        Ok(made)
    }

    /// Bytes that a constant refers to, as a literal: a list would end with the function that makes it.
    pub fn lent_bytes(&self, t: Ty<'tcx>, valtree: ty::ValTree<'tcx>) -> Option<String> {
        if !matches!(t.kind(), ty::Slice(item) if *item == self.tcx.types.u8) {
            return None;
        }
        let bytes: Vec<u8> = ty::Value { ty: t, valtree }.to_branch().iter().map(|b| b.to_leaf().to_u8()).collect();
        // Blood makes a list of what is not UTF-8.
        std::str::from_utf8(&bytes).is_ok().then(|| crate::exprs::bytes_text(&bytes))
    }

    /// Whether Blood lets a function give this away: no lists in it but bytes.
    fn can_leave(&self, value: ty::Value<'tcx>) -> bool {
        let t = value.ty;
        match t.kind() {
            ty::Ref(_, of, _) if of.is_str() => true,
            ty::Ref(_, of, _) => self.lent_bytes(*of, value.valtree).is_some(),
            _ if !t.walk().any(|a| a.as_type().is_some_and(|t| t.is_ref())) && !self.holds_view(t) => true,
            _ => value.to_branch().iter().all(|part| self.can_leave(part.to_value())),
        }
    }

    /// The value of type `t` at `at`. `None` if that is not only numbers, structs, lists and references to them.
    fn stored(&self, t: Ty<'tcx>, bytes: ConstAllocation<'tcx>, at: u64) -> Option<ty::Value<'tcx>> {
        let tcx = self.tcx;
        let layout = tcx.layout_of(self.env().as_query_input(t)).ok()?;
        let read = |at: u64, size: u64, pointer: bool| {
            let range = AllocRange { start: rustc_abi::Size::from_bytes(at), size: rustc_abi::Size::from_bytes(size) };
            bytes.inner().read_scalar(&tcx, range, pointer).ok()
        };
        let list = |item: Ty<'tcx>, count: u64, from: ConstAllocation<'tcx>, at: u64| {
            let size = tcx.layout_of(self.env().as_query_input(item)).ok()?.size.bytes();
            if count > 50_000 {
                return None;
            }
            let items = (0..count).map(|i| self.stored(item, from, at + i * size)).collect::<Option<Vec<_>>>()?;
            Some(ty::ValTree::from_branches(tcx, items.into_iter().map(|v| ty::Const::new_value(tcx, v.valtree, v.ty))))
        };
        let valtree = match t.kind() {
            ty::Int(_) | ty::Uint(_) | ty::Bool | ty::Char => {
                ty::ValTree::from_scalar_int(tcx, read(at, layout.size.bytes(), false)?.try_to_scalar_int().ok()?)
            }
            ty::Array(item, count) => list(*item, count.try_to_target_usize(tcx)?, bytes, at)?,
            ty::Tuple(ts) => {
                let parts =
                    ts.iter().enumerate().map(|(i, t)| self.stored(t, bytes, at + layout.fields.offset(i).bytes()));
                let parts = parts.collect::<Option<Vec<_>>>()?;
                ty::ValTree::from_branches(tcx, parts.into_iter().map(|v| ty::Const::new_value(tcx, v.valtree, v.ty)))
            }
            ty::Adt(def, args) if def.is_struct() && def.did().is_local() => {
                let parts = def.non_enum_variant().fields.iter().enumerate().map(|(i, f)| {
                    let t = tcx.normalize_erasing_regions(self.env(), f.ty(tcx, args));
                    self.stored(t, bytes, at + layout.fields.offset(i).bytes())
                });
                let parts = parts.collect::<Option<Vec<_>>>()?;
                ty::ValTree::from_branches(tcx, parts.into_iter().map(|v| ty::Const::new_value(tcx, v.valtree, v.ty)))
            }
            ty::Ref(_, of, ty::Mutability::Not) => {
                let (place, offset) =
                    read(at, 8, true)?.to_pointer(&tcx).into_pointer_or_addr().ok()?.prov_and_relative_offset();
                let from = match tcx.global_alloc(place.alloc_id()) {
                    GlobalAlloc::Memory(from) => from,
                    // Another static, which must never change.
                    GlobalAlloc::Static(def) => {
                        let of = tcx.type_of(def).instantiate_identity();
                        if tcx.is_mutable_static(def) || !of.skip_norm_wip().is_freeze(tcx, self.env()) {
                            return None;
                        }
                        tcx.eval_static_initializer(def).ok()?
                    }
                    _ => return None,
                };
                match of.kind() {
                    ty::Slice(item) => {
                        let count = read(at + 8, 8, false)?.to_target_usize(&tcx).report_err().ok()?;
                        list(*item, count, from, offset.bytes())?
                    }
                    ty::Str => {
                        let count = read(at + 8, 8, false)?.to_target_usize(&tcx).report_err().ok()?;
                        list(tcx.types.u8, count, from, offset.bytes())?
                    }
                    ty::Array(..) => self.stored(*of, from, offset.bytes())?.valtree,
                    _ => return None,
                }
            }
            _ => return None,
        };
        Some(ty::Value { ty: t, valtree })
    }
}
