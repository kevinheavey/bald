//! `pow` and `log2` as the C library computes them, which Bald's `bald-libm` finds in libm.so.6, and which
//! Rust's `powf` and `log2` call too.
use crate::exprs::Cx;
use crate::tr::R;
use rustc_middle::thir::ExprId;
use rustc_span::def_id::DefId;

pub const LIBM: &str = "rs.Libm";

impl Cx<'_, '_> {
    pub fn libm_call(&mut self, def: DefId, args: &[ExprId]) -> R<Option<String>> {
        let tcx = self.tr.tcx;
        let path = self.tr.path(def);
        let own = path.strip_prefix("bald_libm::").unwrap_or(&path);
        let bald = own != path || tcx.crate_name(def.krate).as_str() == "bald_libm";
        let name = match own {
            "pow" | "log2" if bald => own,
            "f64::powf" | "std::f64::<impl f64>::powf" => "pow",
            "f64::log2" | "std::f64::<impl f64>::log2" => "log2",
            _ => return Ok(None),
        };
        let texts = self.operands(args, |cx, _, e| cx.val(e))?;
        self.needs.insert(LIBM);
        Ok(Some(format!("{LIBM}.{name}({})", texts.join(", "))))
    }
}
