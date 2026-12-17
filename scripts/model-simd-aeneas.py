"""Resolve specific missing stdlib declarations in the generated x86-64 Lean."""
from pathlib import Path


def replace(src, decl, model):
    if src.count(decl) != 1:
        raise ValueError(f"Review the SIMD model for {decl}")
    return src.replace(decl, model)


path = Path("Hash.lean")
path.write_text(replace(
    path.read_text(),
    "axiom core.num.U8.to_ascii_lowercase : Std.U8 → Result Std.U8",
    """def core.num.U8.to_ascii_lowercase (c : Std.U8) : Result Std.U8 :=
  ok ⟨if c.bv > 64#8 && c.bv < 91#8 then c.bv ||| 32#8 else c.bv⟩""",
))

path = Path("Callers.lean")
src = replace(path.read_text(), "public import Aeneas", "public import SimdStd")
for n in (32, 64):
    src = replace(
        src,
        f"axiom core.num.U{n}.from_ne_bytes : Array Std.U8 {n // 8}#usize → Result Std.U{n}",
        f"""def core.num.U{n}.from_ne_bytes (a : Array Std.U8 {n // 8}#usize) : Result Std.U{n} :=
  ok (core.num.U{n}.from_le_bytes a)""",
    )

# Use the default iterator algorithm for the slice specialization, too.
position = "core.iter.traits.iterator.Iterator.position.default"
src = replace(src, f"axiom {position}", f"def {position}")
result = "  Self → P → Result ((Option Std.Usize) × Self)"
src = replace(src, result, result + """ :=
  fun it pred =>
    loop (Simd.positionStep IteratorInst opsfunctionFnMutPTupleClause0_ItemBoolInst) (it, pred, 0#usize)""")
slice_position = "core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position"
src = replace(src, f"axiom\n  {slice_position}", f"def {slice_position}")
result = "    (core.slice.iter.Iter T))"
src = replace(src, result + "\n", result + """ :=
  core.iter.traits.iterator.Iterator.position.default
    (core.iter.traits.iterator.IteratorSliceIter T) opsfunctionFnMutPTupleSharedATBoolInst
""")

for which, expr in [("first", "s.val.take N.val"), ("last", "s.val.drop (s.val.length - N.val)")]:
    src = replace(
        src,
        f"""axiom core.slice.Slice.{which}_chunk
  {{T : Type _}} (N : Std.Usize) : Slice T → Result (Option (Array T N))""",
        f"""def core.slice.Slice.{which}_chunk
  {{T : Type _}} (N : Std.Usize) (s : Slice T) : Result (Option (Array T N)) :=
  if h : N.val ≤ s.val.length then
    ok (some (Array.from ({expr}) (by simp; omega)))
  else ok none""",
    )

src = replace(
    src,
    """axiom core.slice.Slice.split_first_chunk
  {T : Type _} (N : Std.Usize) :
  Slice T → Result (Option ((Array T N) × (Slice T)))""",
    """def core.slice.Slice.split_first_chunk
  {T : Type _} (N : Std.Usize) (s : Slice T) :
  Result (Option ((Array T N) × (Slice T))) :=
  if h : N.val ≤ s.val.length then
    ok (some (Array.from (s.val.take N.val) (by simp; omega), s.drop N))
  else ok none""",
)

# Lean's usize literal must fit even on 32-bit hosts. Keep the exact
# multiplier as a u64 and cast it. The equivalence theorem requires 64 bits.
src = replace(src, "17380933483125451205#usize", "UScalar.cast .Usize 17380933483125451205#u64")
path.write_text(src)
