import RelrChanges
import RelrSparseWrite

/-! The extracted caller passes a vector of real pending writes through
the checkpoint. A refused probe loses exactly its tentative suffix. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Changes
open decode Reader Edit alloc.vec

def present (b : Bool) : Option Unit := if b then some () else none

abbrev TrialResult := Option (Area × Std.U64) × Writes

def routeRows (exports template : Bool) (prior : Writes) (probe : Unit → Result TrialResult) :
    Result TrialResult := do
  let (result, writes) ← choose (BuiltinFnOnce _ _) (present exports) ⟨present template⟩
    ⟨prior.bytes⟩ fun _ => do
      let (out, staged) ← probe ()
      ok (out, staged.bytes)
  ok (result, ⟨writes.bytes⟩)

theorem bypass (exports template : Bool) (prior : Writes) (probe : Unit → Result TrialResult)
    (skip : exports || template) :
    routeRows exports template prior probe = ok (none, prior) := by
  cases exports <;> cases template <;>
    simp [routeRows, choose, present, core.option.Option.is_none, Vec.truncate] at *

theorem checkpoint (prior : Writes) (probe : Unit → Result TrialResult) (out : Option (Area × Std.U64))
    (staged : Writes) (delta : Queue) (run : probe () = ok (out, staged))
    (eq : queue staged = queue prior ++ delta) :
    ∃ w, routeRows false false prior probe = ok (out, w) ∧
      queue w = if out.isSome then queue prior ++ delta else queue prior := by
  cases out with
  | none =>
    have restored : (queue staged).take prior.bytes.val.length = queue prior := by
      rw [eq, ← queueLength]
      simp
    simp [routeRows, choose, present, core.option.Option.is_none, BuiltinFnOnce, run, Vec.truncate]
    simpa [queue, List.map_take] using restored
  | some r =>
    exact ⟨staged, by simp [routeRows, choose, present, core.option.Option.is_none, BuiltinFnOnce, run], eq⟩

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
