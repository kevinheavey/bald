//! `std::sync::mpsc::Receiver`, of which nothing here makes one.
//!
//! Options that most crates of a linker pass on have one in a lock. Only one crate makes the channel,
//! which is refused. So a receiver, and a lock around one, has a type without a value, and what
//! looks into one is a panic that nothing reaches.
use crate::exprs::{Cx, Var};
use crate::tr::{R, Tr, no};
use rustc_middle::thir::{self, ExprId, PatKind, StmtKind};
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;

const PANIC: &str = "\"nothing makes this receiver\"";

impl<'tcx> Tr<'tcx> {
    fn is_receiver(&self, t: Ty<'tcx>) -> bool {
        matches!(t.kind(), ty::Adt(def, _) if self.path(def.did()) == "std::sync::mpsc::Receiver")
    }

    pub fn is_receiver_lock(&self, t: Ty<'tcx>) -> bool {
        matches!(t.kind(), ty::Adt(def, args)
            if self.path(def.did()) == "std::sync::Mutex" && self.is_receiver(args.type_at(0)))
    }

    /// The type of a receiver and of a lock around one.
    pub fn receiver_type(&mut self) -> String {
        if let Some(name) = self.known_helper("receiver") {
            return name;
        }
        let name = self.reserve_helper("receiver".into(), "Receiver".into());
        let text = format!(
            "/// The end of a channel. Nothing here makes one, so there is no value of this type.\npub enum {name} {{\nUnmade\n}}\n"
        );
        self.type_text.insert(name.clone(), text);
        name
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// `let guard = lock.lock()..` of a lock around a receiver.
    pub fn locked_receiver(&mut self, stmt: thir::StmtId) -> R<bool> {
        let thir = self.thir.clone();
        let StmtKind::Let { pattern, initializer: Some(init), else_block: None, .. } = &thir[stmt].kind else {
            return Ok(false);
        };
        let Some((_, args)) = self.without_poison(*init).filter(|(name, _)| name == "Mutex::lock") else {
            return Ok(false);
        };
        if !self.tr.is_receiver_lock(self.et(args[0]).peel_refs()) {
            return Ok(false);
        }
        let PatKind::Binding { var, subpattern: None, .. } = &pattern.kind else {
            return no(self.span(*init), "a pattern for the guard of a lock");
        };
        self.val(args[0])?;
        let shown = self.tr.receiver_type();
        let name = self.temp("receiver", &shown, &format!("rs.panic<{shown}>({PANIC})"));
        self.vars.insert(var.0, Var::Text(name));
        Ok(true)
    }

    pub fn receiver_call(&mut self, e: ExprId, name: &str, args: &[ExprId], span: Span) -> R<Option<String>> {
        if name != "Receiver::recv" {
            return Ok(None);
        }
        self.val(args[0])?;
        let shown = self.tr.ty(self.et(e), span)?;
        Ok(Some(format!("rs.panic<{shown}>({PANIC})")))
    }
}
