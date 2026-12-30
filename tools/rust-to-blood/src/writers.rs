//! `BufWriter` of a file or of an output stream, and a box of either as a `dyn Write`.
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

    /// Whether this is a `BufWriter`, a box of one, or a `dyn Write` in a box. These have one type
    /// here: a stream in a box is a `BufWriter` that holds nothing back.
    pub fn is_writer(&self, t: Ty<'tcx>) -> bool {
        self.buffered(t.boxed_ty().unwrap_or(t)).is_some() || t.boxed_ty().is_some_and(|t| self.is_dyn_write(t))
    }

    fn is_dyn_write(&self, t: Ty<'tcx>) -> bool {
        matches!(t.kind(), ty::Dynamic(bounds, _) if bounds.principal_def_id().is_some_and(|d| self.path(d) == "std::io::Write"))
    }

    pub fn writer_type(&self, t: Ty<'tcx>, span: Span) -> R<Option<String>> {
        let Some(of) = self.buffered(t.boxed_ty().unwrap_or(t)) else {
            return Ok(self.is_writer(t).then(|| "rs.BufWriter".into()));
        };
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
            let (to, lent) = if !self.tr.adt_is(of.peel_refs(), "File") {
                (self.stream(to, span)?, true)
            } else if of.is_ref() {
                (format!("rs.File {{ fd: {}.fd }}", self.owner(to)?), true)
            } else {
                (self.val(to)?, false)
            };
            return Ok(Some(format!("rs.BufWriter.new({to}, {lent}, {room})")));
        }
        let Some(&first) = args.first() else { return Ok(None) };
        let of = self.et(first).peel_refs();
        if name == "Box::new" && self.tr.buffered(self.et(first)).is_some() {
            return self.val(first).map(Some);
        }
        if !self.tr.is_writer(of) && !self.tr.is_dyn_write(of) {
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

    /// The file that an output stream is.
    fn stream(&mut self, e: ExprId, span: Span) -> R<String> {
        self.view(e)?;
        let number = match self.tr.ty(self.et(e).peel_refs(), span)?.as_str() {
            "rs.Stdout" => 1,
            "rs.Stderr" => 2,
            _ => return no(span, format!("a `dyn Write` of `{}`", self.et(e))),
        };
        Ok(format!("rs.File {{ fd: {number} }}"))
    }

    /// The box `e`, as a box of a `dyn Write`.
    pub fn as_dyn_write(&mut self, e: ExprId, t: Ty<'tcx>, span: Span) -> R<Option<String>> {
        if !t.boxed_ty().is_some_and(|t| self.tr.is_dyn_write(t)) {
            return Ok(None);
        }
        if self.tr.is_writer(self.et(e)) {
            return self.val(e).map(Some);
        }
        let Some((name, args)) = self.lookup_call(e) else { return no(span, "a box as a `dyn Write`") };
        let (true, Some(&of)) = (name == "Box::new", args.first()) else { return no(span, "a box as a `dyn Write`") };
        let to = self.stream(of, span)?;
        Ok(Some(format!("rs.BufWriter.new({to}, true, 0)")))
    }
}
