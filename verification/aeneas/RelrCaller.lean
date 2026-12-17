import RelrChanges
import RelrSparseWrite

/-! The extracted caller sees the entire queue even on refusal. The
adapter appends the probe's tentative writes to the prior queue. Rust
must keep that prefix and discard exactly the attempted suffix. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Changes
open decode Reader Edit alloc.vec

def present (b : Bool) : Option Unit := if b then some () else none

abbrev Batch := Vec (Nat × List Nat)

def batch (q : Queue) : Result Batch :=
  if h : q.length ≤ Std.Usize.max then ok (Vec.from q h) else fail .panic

def routeRows (exports template : Bool) (prior : Queue) (probe : Unit → Result InPlace.Staged) :
    Result InPlace.Staged := do
  let w ← batch prior
  let (result, writes) ← choose (BuiltinFnOnce _ _) (present exports) ⟨present template⟩ ⟨w⟩ fun _ => do
    let (out, tentative) ← probe ()
    let v ← batch (prior ++ tentative)
    ok (out, v)
  ok (result, writes.bytes.val)

theorem bypass (exports template : Bool) (prior : Queue) (probe : Unit → Result InPlace.Staged)
    (fits : prior.length ≤ Std.Usize.max) (skip : exports || template) :
    routeRows exports template prior probe = ok (none, prior) := by
  cases exports <;> cases template <;>
    simp [routeRows, choose, batch, fits, present, core.option.Option.is_none,
      Vec.truncate] at *

theorem checkpoint (prior : Queue) (probe : Unit → Result InPlace.Staged) (out : Option (Area × Std.U64))
    (tentative : Queue) (run : probe () = ok (out, tentative))
    (fits : prior.length + tentative.length ≤ Std.Usize.max) :
    routeRows false false prior probe = ok (out, if out.isSome then prior ++ tentative else prior) := by
  have room : prior.length ≤ Std.Usize.max := by omega
  cases out <;> simp [routeRows, choose, batch, fits, room, present, core.option.Option.is_none,
    BuiltinFnOnce, run, Vec.truncate]

theorem keepSymbolEq (index : Option (Slice Std.U32)) (r : Rela) :
    keep_symbol index r = ok (match index with
      | none => true
      | some i => decide (i.val[r.sym.val]? ≠ some 4294967295#u32)) := by
  cases index with
  | none =>
    simp [keep_symbol, keep_symbol.closure.Insts.CoreOpsFunctionFnTupleU32Bool.call,
      core.option.Option.and_then, core.option.PartialEqOption.eq]
  | some index =>
    simp [keep_symbol, keep_symbol.closure.Insts.CoreOpsFunctionFnTupleU32Bool.call,
      core.option.Option.and_then,
      keep_symbol.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared4SliceU32OptionU32.call_once,
      core.slice.Slice.get, core.option.Option.copied, lift, core.option.PartialEqOption.eq, GONE]
    cases index.val[r.sym.val]? <;> simp [show core.num.U32.MAX = 4294967295#u32 from rfl]

#print axioms checkpoint
#print axioms bypass
#print axioms keepSymbolEq
end Relr.Extracted.Changes
