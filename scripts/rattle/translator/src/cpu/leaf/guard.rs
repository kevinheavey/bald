//! Require a resolved standard detector on the path to each direct
//! call. Handle a positive if branch or a preceding negative early return.
use super::*;
use crate::cpu::{Action, prepare, select};
use syn::{BinOp, Block, Expr, ExprIf, Stmt, UnOp, visit};

struct Guard {
    call: usize,
    tests: BTreeSet<(usize, usize)>,
    found: bool,
}

impl Guard {
    fn detector(&self, expr: &Expr) -> bool {
        let r = expr.span().byte_range();
        self.tests.contains(&(r.start, r.end))
    }
    fn positive(&self, expr: &Expr) -> bool {
        self.detector(expr)
            || matches!(expr, Expr::Binary(e) if matches!(e.op, BinOp::And(_))
            && (self.positive(&e.left) || self.positive(&e.right)))
    }
    fn early_return(&self, stmt: &Stmt) -> bool {
        let Stmt::Expr(Expr::If(branch), _) = stmt else { return false };
        branch.else_branch.is_none()
            && matches!(&*branch.cond,Expr::Unary(u) if matches!(u.op, UnOp::Not(_)) && self.detector(&u.expr))
            && matches!(branch.then_branch.stmts.as_slice(),[Stmt::Expr(Expr::Return(r),_)]
                if r.attrs.is_empty() && r.expr.is_none())
    }
}

impl<'a> Visit<'a> for Guard {
    fn visit_expr_if(&mut self, branch: &'a ExprIf) {
        if branch.then_branch.span().byte_range().contains(&self.call) && self.positive(&branch.cond) {
            self.found = true;
        }
        visit::visit_expr_if(self, branch);
    }
    fn visit_block(&mut self, block: &'a Block) {
        if block.span().byte_range().contains(&self.call)
            && block.stmts.iter().any(|s| s.span().byte_range().end <= self.call && self.early_return(s))
        {
            self.found = true;
        }
        visit::visit_block(self, block);
    }
    // A nested item can be invoked independently of the branch that
    // encloses its definition. This includes impl and trait methods.
    fn visit_item(&mut self, item: &'a syn::Item) {
        if item.span().byte_range().contains(&self.call) {
            self.found = false;
            visit::visit_item(self, item);
        }
    }
}

pub(super) fn check(src: &Path, kernel: &Kernel, inventory: &str, evidence: &Evidence) -> Result<()> {
    let rows = inventory.lines().filter(|l| l.starts_with("cpu_detect\t")).collect::<Vec<_>>().join("\n");
    let edits = prepare(src, select(src, &rows)?)?;
    for (file, call, owner) in &evidence.calls {
        let path = src.join(file);
        let tests = edits
            .iter()
            .filter(|e| {
                e.path == path
                    && matches!(
                        (&e.action, kernel.feature.as_str()),
                        (Action::Avx2, "avx2") | (Action::Avx512f, "avx512f") | (Action::Ssse3, "ssse3")
                    )
            })
            .map(|e| (e.byte, e.byte + e.source.len()))
            .collect();
        let mut guard = Guard { call: *call, tests, found: false };
        guard.visit_file(&syn::parse_file(&fs::read_to_string(path)?)?);
        ensure!(
            guard.found,
            "direct call in {owner} needs an enclosing {} check or negative early return",
            kernel.feature
        );
    }
    Ok(())
}
