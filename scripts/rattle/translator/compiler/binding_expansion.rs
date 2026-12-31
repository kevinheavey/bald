//! Check pass-through call syntax *after* macro expansion. This permits
//! an item inside a conditional macro, without assuming what the macro
//! does from its name. No compiler tree used for compilation is edited.
use super::{Callbacks, Compilation, Compiler, TyCtxt, location};
use super::{Config, FileLoader, RealFileLoader};
use rustc_ast::{
    self as ast,
    mut_visit::{self, MutVisitor},
};
use rustc_ast_pretty::pprust;
use rustc_span::{Ident, Symbol};
use std::{
    collections::BTreeMap,
    io,
    path::{Path, PathBuf},
    sync::Arc,
};

// Temporary control files have different absolute paths. Give rustc
// the original source filenames so both file!() and #[test] locations
// remain observable with no rewriting of diagnostics or MIR literals.
pub(super) struct Control {
    root: PathBuf,
    copy: PathBuf,
}
impl Control {
    pub(super) fn take(args: &mut Vec<String>) -> Option<Self> {
        let pos = args.iter().position(|s| s == "--bald-control-source")?;
        args.remove(pos);
        let root = PathBuf::from(args.remove(pos)).canonicalize().unwrap();
        let copy = PathBuf::from(args.remove(pos)).canonicalize().unwrap();
        assert!(root.is_dir() && copy.is_dir() && root != copy);
        Some(Self { root, copy })
    }
    fn file(&self, p: &Path) -> io::Result<PathBuf> {
        let real = p.canonicalize()?;
        if let Ok(rel) = real.strip_prefix(&self.root) {
            let tmp = self.copy.join(rel).canonicalize()?;
            if !tmp.starts_with(&self.copy) {
                return Err(io::Error::other("control escaped source tree"));
            }
            return Ok(tmp);
        }
        Ok(real)
    }
}
impl FileLoader for Control {
    fn file_exists(&self, p: &Path) -> bool {
        RealFileLoader.file_exists(p)
    }
    fn current_directory(&self) -> io::Result<PathBuf> {
        RealFileLoader.current_directory()
    }
    fn read_file(&self, p: &Path) -> io::Result<String> {
        RealFileLoader.read_file(&self.file(p)?)
    }
    fn read_binary_file(&self, p: &Path) -> io::Result<Arc<[u8]>> {
        RealFileLoader.read_binary_file(&self.file(p)?)
    }
}

const MARKER: &str = "__bald_checked_variadic_operand_";
#[derive(Clone, Copy, PartialEq, Eq)]
enum Operand {
    Function,
    Argument,
    Method,
}
pub(super) struct Inspect {
    control: Option<Control>,
    operand: Operand,
    ids: BTreeMap<(String, String), usize>,
}

impl Inspect {
    pub(super) fn new(args: &mut Vec<String>) -> Self {
        let operand = match args.remove(1).as_str() {
            "callee" => Operand::Function,
            "argument" => Operand::Argument,
            "method" => Operand::Method,
            _ => panic!("invalid call mask"),
        };
        let count = args.remove(1).parse::<usize>().unwrap();
        let mut ids = BTreeMap::new();
        for index in 0..count {
            let key = (args.remove(1), args.remove(1));
            assert!(ids.insert(key, index).is_none(), "repeated operand");
        }
        Self { operand, ids, control: Control::take(args) }
    }
}
struct Mask<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    input: &'a Inspect,
    seen: Vec<usize>,
}
impl Mask<'_, '_> {
    fn replace(&mut self, e: &mut ast::Expr) {
        if e.span.from_expansion() || !e.attrs.is_empty() {
            return;
        }
        let loc = (location(self.tcx, e.span), location(self.tcx, e.span.shrink_to_hi()));
        if let Some(&index) = self.input.ids.get(&loc) {
            self.seen[index] += 1;
            let id = Ident::new(Symbol::intern(&format!("{MARKER}{index}")), e.span);
            e.kind = ast::ExprKind::Path(None, ast::Path::from_ident(id));
        }
    }
}
impl MutVisitor for Mask<'_, '_> {
    fn visit_expr(&mut self, expr: &mut ast::Expr) {
        if self.input.operand == Operand::Method {
            // A method token is smaller than a call. Leave its receiver
            // and arguments visible, including any nested calls.
            if let ast::ExprKind::MethodCall(call) = &mut expr.kind
                && !expr.span.from_expansion()
                && expr.attrs.is_empty()
                && call.seg.args.is_none()
                && !call.seg.ident.span.from_expansion()
            {
                let token = call.seg.ident.span;
                let loc = (location(self.tcx, token), location(self.tcx, token.shrink_to_hi()));
                if let Some(&index) = self.input.ids.get(&loc) {
                    self.seen[index] += 1;
                    call.seg.ident.name = Symbol::intern(&format!("{MARKER}{index}"));
                }
            }
        } else if let ast::ExprKind::Call(f, args) = &mut expr.kind
            && !expr.span.from_expansion()
            && !f.span.from_expansion()
            && f.attrs.is_empty()
            && matches!(&f.kind,ast::ExprKind::Path(None,path) if path.segments.iter().all(|s|s.args.is_none()))
        {
            if self.input.operand == Operand::Function {
                self.replace(f)
            } else {
                for arg in args.iter_mut() {
                    self.replace(arg);
                }
            }
        }
        mut_visit::walk_expr(self, expr);
    }
}

impl Callbacks for Inspect {
    fn config(&mut self, c: &mut Config) {
        if let Some(v) = self.control.take() {
            c.file_loader = Some(Box::new(v));
        }
    }
    fn after_expansion<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        let mut krate = (*tcx.resolver_for_lowering().1.borrow()).clone();
        if !pprust::crate_to_string_for_macros(&krate).contains(MARKER) {
            let mut mask = Mask { tcx, input: self, seen: vec![0; self.ids.len()] };
            mask.visit_crate(&mut krate);
            if mask.seen.iter().all(|&n| n == 1) {
                println!("checked-call-expansion");
                println!("{}", pprust::crate_to_string_for_macros(&krate));
            } else {
                for ((lo, hi), i) in &self.ids {
                    if mask.seen[*i] != 1 {
                        println!("operand {lo}..{hi} occurs {} times", mask.seen[*i]);
                    }
                }
            }
        }
        Compilation::Stop
    }
}
