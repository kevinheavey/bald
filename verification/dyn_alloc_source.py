"""Translate glibc's allocate_dtv_entry control flow into a Lean observation."""
import re
import subprocess

from pycparser import c_ast as c, c_parser


def expr(x):
    if isinstance(x, c.ID):
        return "0" if x.name == "NULL" else x.name
    if isinstance(x, c.Constant) and x.value == "0":
        return "0"
    if isinstance(x, c.Cast):
        return expr(x.expr)
    if isinstance(x, c.FuncCall):
        args = list(map(expr, x.args.exprs))
        if x.name.name == "powerof2":
            a, = args
            return f"({a} &&& ({a}-1)) = 0"
        if x.name.name == "roundup":
            p, a = args
            return f"roundup {p} {a}"
    if isinstance(x, c.UnaryOp) and x.op == "_Alignof" and x.expr.type.type.names == ["max_align_t"]:
        return "16"
    if isinstance(x, c.BinaryOp):
        l, r = expr(x.left), expr(x.right)
        if x.op == "+":
            return f"({l}+{r}) % limit"
        op = {"&&": "∧", "<": "<", "==": "=", "<=": "≤"}[x.op]
        return f"({l} {op} {r})"
    raise ValueError(f"unexpected allocation expression {x}")


def translate(xs, depth=2, request="none"):
    lines = []
    for i, x in enumerate(xs):
        pad = " " * depth
        if isinstance(x, c.FuncCall) and x.name.name in ("_dl_tls_allocate_begin", "_dl_tls_allocate_end"):
            continue
        if isinstance(x, c.Decl):
            if isinstance(x.init, c.FuncCall) and x.init.name.name == "malloc":
                arg, = x.init.args.exprs
                if request != "none":
                    raise ValueError("multiple allocations")
                request = "some " + expr(arg)
                value = "raw"
            else:
                value = expr(x.init)
            lines.append(f"{pad}let {x.name} := {value}")
        elif isinstance(x, c.If) and x.iffalse is None:
            body = x.iftrue.block_items if isinstance(x.iftrue, c.Compound) else [x.iftrue]
            lines.extend([f"{pad}if {expr(x.cond)} then", translate(body, depth+2, request),
                          pad+"else", translate(xs[i+1:], depth+2, request)])
            return "\n".join(lines)
        elif isinstance(x, c.Return) and i == len(xs)-1:
            first, second = x.expr.init.exprs
            if isinstance(first, c.NamedInitializer):
                fields = {v.name[0].name: v.expr for v in (first, second)}
                first, second = fields["val"], fields["to_free"]
            lines.append(f"{pad}({request},{expr(first)},{expr(second)})")
            return "\n".join(lines)
        else:
            raise ValueError(f"unexpected allocation statement {x}")
    raise ValueError("allocation path has no return")


PRE = """import Lean
import DynAlloc
namespace Relr.Dynamic.Alloc
def source (alignment size raw : Nat) : Option Nat × Nat × Nat :=
"""
POST = """
theorem source_eq (a n p : Nat) (k : Key) :
    source a n p =
      (request a n, ((entry k a n p).map Chunk.value).getD 0,
        ((entry k a n p).map Chunk.raw).getD 0) := by
  have eq : (a &&& (a-1) = 0 ∧ a ≤ 16) ↔ direct a = true := by
    simp [direct,and_comm]
  unfold source
  simp only [eq]
  by_cases d : direct a <;> by_cases hp : p = 0 <;>
    by_cases lt : (n+a) % limit < n <;> simp [entry,request,d,hp,lt]
end Relr.Dynamic.Alloc

run_cmd do
  for ax in ← Lean.collectAxioms ``Relr.Dynamic.Alloc.source_eq do
    unless [``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in source_eq"
"""


def verify(work, snippet):
    raw = re.sub(r"/\*.*?\*/", "", snippet, flags=re.S).replace("{}", "{0,0}")
    ast = c_parser.CParser().parse("typedef unsigned long size_t, max_align_t, uintptr_t;" + raw)
    out = work / "AllocSource.lean"
    out.write_text(PRE + translate(ast.ext[-1].body.block_items) + POST)
    subprocess.run(["lean", "-DwarningAsError=true", out], check=True)
    print("Proved return and malloc request equality for translated glibc allocate_dtv_entry")
