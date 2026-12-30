//! `catch_unwind` where a caught panic can only go on: `match catch_unwind(f) { Ok(x) => .., Err(p) => resume_unwind(p) }`.
//!
//! In Blood a panic ends the process there, so what is left is `f`'s value.
use crate::exprs::Cx;
use crate::tr::R;
use rustc_hir::HirId;
use rustc_middle::thir::{Arm, Block, ExprId, ExprKind, Pat, PatKind, StmtId, StmtKind};
use rustc_middle::ty::{self, Ty};

impl<'tcx> Cx<'_, 'tcx> {
    fn calls_path(&self, e: ExprId, path: &str) -> Option<Vec<ExprId>> {
        let mut e = self.peel(e);
        while let ExprKind::NeverToAny { source } = &self.thir[e].kind {
            e = self.peel(*source);
        }
        let ExprKind::Call { fun, args, .. } = &self.thir[e].kind else { return None };
        matches!(self.et(*fun).kind(), ty::FnDef(def, _) if self.tr.path(*def) == path).then(|| args.to_vec())
    }

    /// The closure in `catch_unwind(closure)` or `catch_unwind(AssertUnwindSafe(closure))`.
    fn caught(&self, e: ExprId) -> Option<ExprId> {
        let given = self.peel(self.calls_path(e, "std::panic::catch_unwind")?[0]);
        if !self.et(given).is_adt() {
            return Some(given);
        }
        match &self.thir[given].kind {
            ExprKind::Adt(made) if made.fields.len() == 1 => Some(made.fields[0].expr),
            ExprKind::Call { args, .. } if args.len() == 1 => Some(args[0]),
            _ => None,
        }
    }

    /// Whether an arm is for a panic, and only resumes it. Other work before that is caught too.
    fn resumes_caught(&self, arm: &Arm<'tcx>) -> bool {
        let mut bound = Vec::new();
        arm.pattern.walk_always(|p| {
            if let PatKind::Binding { var, .. } = &p.kind {
                bound.push(var.0);
            }
        });
        let mut body = self.peel(arm.body);
        while let ExprKind::NeverToAny { source } = &self.thir[body].kind {
            body = self.peel(*source);
        }
        if let ExprKind::Block { block } = &self.thir[body].kind {
            let block = &self.thir[*block];
            let caught = block.stmts.iter().all(|&s| match &self.thir[s].kind {
                StmtKind::Let { pattern, initializer: Some(init), .. } => {
                    matches!(pattern.kind, PatKind::Wild) && self.caught(*init).is_some()
                }
                _ => false,
            });
            let Some(tail) = block.expr.filter(|_| caught) else { return false };
            body = tail;
        }
        let Some(args) = self.calls_path(body, "std::panic::resume_unwind") else { return false };
        let mut panic = self.peel(args[0]);
        while let ExprKind::PointerCoercion { source, .. } = &self.thir[panic].kind {
            panic = self.peel(*source);
        }
        matches!(self.thir[panic].kind, ExprKind::VarRef { id } if bound.contains(&id.0))
    }

    /// The arm of a `match` for no panic, if all others resume one.
    fn no_panic(&self, arms: &[rustc_middle::thir::ArmId]) -> Option<(Pat<'tcx>, ExprId)> {
        let mut left = arms.iter().map(|&a| &self.thir[a]).filter(|arm| !self.resumes_caught(arm));
        let arm = left.next().filter(|arm| arm.guard.is_none())?;
        left.next().is_none().then(|| ((*arm.pattern).clone(), arm.body))
    }

    /// `p` in `Ok(p)`.
    fn ok_part(&self, pat: &Pat<'tcx>) -> Option<Pat<'tcx>> {
        match &pat.kind {
            PatKind::Variant { variant_index, subpatterns, .. } if variant_index.as_usize() == 0 => {
                Some(subpatterns.first()?.pattern.clone())
            }
            _ => None,
        }
    }

    fn caught_type(&self, e: ExprId) -> Option<Ty<'tcx>> {
        let t = self.et(e);
        let ty::Adt(_, args) = t.kind() else { return None };
        self.tr.adt_is(t, "Result").then(|| args.type_at(0))
    }

    /// The variables of `(a, b)` in a `match`, all of which hold what was caught.
    fn caught_parts(&self, scrutinee: ExprId, arms: &[rustc_middle::thir::ArmId]) -> Option<Vec<HirId>> {
        let of = self.peel(scrutinee);
        let parts = match &self.thir[of].kind {
            ExprKind::Tuple { fields } => fields.to_vec(),
            _ => vec![of],
        };
        self.no_panic(arms)?;
        parts
            .into_iter()
            .map(|e| match self.thir[self.peel(e)].kind {
                ExprKind::VarRef { id } => Some(id.0),
                _ => None,
            })
            .collect()
    }

    /// `let x = catch_unwind(f)`, where all that is done with `x` is such a `match`: `x` is the value.
    pub fn bind_caught(&mut self, pat: &Pat<'tcx>, init: ExprId) -> R<bool> {
        let PatKind::Binding { var, subpattern: None, .. } = &pat.kind else { return Ok(false) };
        let (Some(clo), Some(t)) = (self.caught(init), self.caught_type(init)) else { return Ok(false) };
        // Until the `match`, which ends the block, more is only caught.
        let ends = |block: &Block| {
            let is =
                |s: &StmtId| matches!(&self.thir[*s].kind, StmtKind::Let { initializer: Some(i), .. } if *i == init);
            let at = block.stmts.iter().position(is)?;
            let only = block.stmts[at + 1..].iter().all(|&s| {
                matches!(&self.thir[s].kind, StmtKind::Let { initializer: Some(i), .. } if self.caught(*i).is_some())
            });
            let ExprKind::Match { scrutinee, arms, .. } = &self.thir[self.peel(block.expr.filter(|_| only)?)].kind
            else {
                return None;
            };
            self.caught_parts(*scrutinee, arms).filter(|parts| parts.contains(&var.0))
        };
        let uses = |e: &rustc_middle::thir::Expr<'_>| matches!(e.kind, ExprKind::VarRef { id } if id.0 == var.0);
        if !self.thir.blocks.iter().any(|b| ends(b).is_some())
            || self.thir.exprs.iter().filter(|e| uses(e)).count() != 1
        {
            return Ok(false);
        }
        let span = self.span(init);
        let clo = self.closure_of(clo)?;
        let text = self.apply(&clo, Vec::new(), span)?;
        self.bind(pat, &text, t)?;
        self.caught.insert(var.0);
        Ok(true)
    }

    /// Such a `match`.
    pub fn match_caught(&mut self, e: ExprId, discard: bool) -> R<Option<String>> {
        let thir = self.thir.clone();
        let ExprKind::Match { scrutinee, arms, .. } = &thir[self.peel(e)].kind else { return Ok(None) };
        let mut values = Vec::new();
        let Some((pat, body)) = self.no_panic(arms) else { return Ok(None) };
        if let (Some(clo), Some(t), Some(part)) =
            (self.caught(*scrutinee), self.caught_type(*scrutinee), self.ok_part(&pat))
        {
            let clo = self.closure_of(clo)?;
            let text = self.apply(&clo, Vec::new(), self.span(*scrutinee))?;
            values.push((part, text, t));
        } else {
            let Some(parts) = self.caught_parts(*scrutinee, arms) else { return Ok(None) };
            if parts.is_empty() || !parts.iter().all(|var| self.caught.contains(var)) {
                return Ok(None);
            }
            let pats: Vec<Option<Pat<'tcx>>> = match (&pat.kind, &thir[self.peel(*scrutinee)].kind) {
                (PatKind::Leaf { subpatterns }, ExprKind::Tuple { fields }) if subpatterns.len() == fields.len() => {
                    subpatterns.iter().map(|sub| self.ok_part(&sub.pattern)).collect()
                }
                _ => vec![self.ok_part(&pat)],
            };
            let given: Vec<ExprId> = match &thir[self.peel(*scrutinee)].kind {
                ExprKind::Tuple { fields } => fields.to_vec(),
                _ => vec![*scrutinee],
            };
            for (part, e) in pats.into_iter().zip(given) {
                let (Some(part), Some(t)) = (part, self.caught_type(e)) else { return Ok(None) };
                let text = self.val(e)?;
                values.push((part, text, t));
            }
        }
        for (part, text, t) in values {
            self.bind(&part, &text, t)?;
        }
        if discard || self.et(e).is_unit() {
            self.discard(body)?;
            return Ok(Some(if discard { String::new() } else { "()".into() }));
        }
        self.val(body).map(Some)
    }
}
