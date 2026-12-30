//! `BufWriter` of a file or of an output stream.
use crate::exprs::Cx;
use crate::tr::{R, Tr, no};
use rustc_middle::thir::ExprId;
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;

/// The mark, among a function's calls, of one that makes such a writer.
pub const BUFFER: &str = "a `BufWriter`";

impl<'tcx> Tr<'tcx> {
    /// What a `BufWriter` writes to, or no answer for another type.
    pub fn buffered(&self, t: Ty<'tcx>) -> Option<Ty<'tcx>> {
        match t.kind() {
            ty::Adt(def, args) if self.path(def.did()) == "std::io::BufWriter" => Some(args.type_at(0)),
            _ => None,
        }
    }

    pub fn writer_type(&self, t: Ty<'tcx>, span: Span) -> R<Option<String>> {
        let Some(of) = self.buffered(t) else { return Ok(None) };
        let known = ["File", "Stdout", "StdoutLock", "Stderr", "StderrLock"];
        if !known.iter().any(|name| self.adt_is(of.peel_refs(), name)) {
            return no(span, format!("type `{t}`"));
        }
        Ok(Some("rs.BufWriter".into()))
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    pub fn writer_call(&mut self, name: &str, args: &[ExprId], output: Ty<'tcx>, span: Span) -> R<Option<String>> {
        if let Some(of) = self.tr.buffered(output)
            && let "BufWriter::new" | "BufWriter::with_capacity" = name
        {
            self.tr.writer_type(output, span)?;
            let (room, to) = if let [room, to] = args { (self.val(*room)?, *to) } else { ("8192".into(), args[0]) };
            let room = if args.len() == 2 { self.temp("room", "u64", &room) } else { room };
            self.calls.insert(BUFFER.into());
            let on = of.peel_refs();
            let (to, lent) = if !self.tr.adt_is(on, "File") {
                self.view(to)?;
                (format!("rs.File {{ fd: {} }}", if self.tr.ty(on, span)? == "rs.Stdout" { 1 } else { 2 }), true)
            } else if of.is_ref() {
                (format!("rs.File {{ fd: {}.fd }}", self.owner(to)?), true)
            } else {
                (self.val(to)?, false)
            };
            return Ok(Some(format!("rs.BufWriter.new({to}, {lent}, {room})")));
        }
        let Some(&first) = args.first() else { return Ok(None) };
        let of = self.et(first).peel_refs();
        if self.tr.buffered(of).is_none() {
            return Ok(None);
        }
        let text = match name {
            "Write::write_all" => {
                let x = self.mut_place(first)?;
                let bytes = self.bytes_of(args[1])?;
                format!("rs.BufWriter.write_all(mut {x}, {bytes})")
            }
            "Write::write_fmt" => {
                let x = self.mut_place(first)?;
                let text = self.format_text(args[1])?;
                format!("rs.BufWriter.write_all(mut {x}, rs.bytes({text}))")
            }
            "Write::flush" => format!("rs.BufWriter.flush(mut {})", self.mut_place(first)?),
            _ => return no(span, format!("`{name}` of `{of}`")),
        };
        self.needs.extend(["std.sys.Fs", "std.os.Libc"]);
        Ok(Some(text))
    }
}
