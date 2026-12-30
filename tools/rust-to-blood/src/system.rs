//! What a program asks the system: whether a stream is a terminal, and for random bytes.
use crate::exprs::Cx;
use crate::tr::{R, Tr, no};
use rustc_middle::thir::ExprId;
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;

impl<'tcx> Tr<'tcx> {
    pub fn is_random_error(&self, t: Ty<'tcx>) -> bool {
        matches!(t.kind(), ty::Adt(def, _) if self.path(def.did()) == "getrandom::Error")
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    pub fn system_call(&mut self, path: &str, name: &str, args: &[ExprId], span: Span) -> R<Option<String>> {
        Ok(Some(match name {
            "IsTerminal::is_terminal" => {
                let of = self.et(args[0]).peel_refs();
                let x = self.view(args[0])?;
                let number = match self.tr.ty(of, span)?.as_str() {
                    "rs.Stdout" => "1".into(),
                    "rs.Stderr" => "2".into(),
                    "rs.File" => format!("{x}.fd"),
                    _ => return no(span, format!("`{name}` of `{of}`")),
                };
                self.needs.insert("std.os.Libc");
                self.temp("terminal", "bool", &format!("rs.is_terminal({number})"))
            }
            _ if path == "getrandom::fill" => {
                let into = self.mut_place(args[0])?;
                self.needs.insert("std.sys.Random");
                self.temp("filled", "Result<(), rs.RandomError>", &format!("rs.fill_random(mut {into})"))
            }
            "Error::raw_os_error" if self.tr.is_random_error(self.et(args[0]).peel_refs()) => {
                format!("rs.RandomError.code({})", self.place(args[0])?)
            }
            _ => return Ok(None),
        }))
    }
}
