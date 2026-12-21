import VariantWrite
import VariantRequest
import VariantExact

/-! One concrete add, through signature search, the edit, mutable
vector writeback and the production undefined-symbol check. -/
open Aeneas Aeneas.Std Result alloc.vec variants Binding
namespace Wasm.Signature

structure Symbol where
  signature : Std.U32
  called : Bool
  isDefinition : Bool
  weak : Bool

def Symbol.entry (a : Symbol) : Entry :=
  (a.signature, if a.isDefinition then Defined a.weak else Undefined a.weak a.called)

def add (v : Variants) (a : Symbol) :=
  submit v a.signature a.called a.isDefinition a.weak

abbrev identify :=
  Variants.add.closure.Insts.CoreOpsFunctionFnOnceTuplePairU32BindingPairUsizePairU32Binding

theorem current (i : Slot) (x : Option Entry) :
    core.option.Option.map identify x i = ok (x.map (i,·)) := by
  cases x <;> simp [core.option.Option.map,
    Variants.add.closure.Insts.CoreOpsFunctionFnOnceTuplePairU32BindingPairUsizePairU32Binding.call_once]

theorem decision (v : Variants) (valid : Valid (rows v) v.primary) (a : Symbol) :
    ∃ u, add v a = publish v.variants a.entry u ∧ Meets (rows v) (main v) a.entry u := by
  obtain ⟨hit,run,loc⟩ := locate v.variants a.signature
  have choose := transition_eq callback (v.variants,a.signature) v.primary v.variants.len hit
    (main v) a.entry run (valid.agrees loc)
  refine ⟨_,?_,permitted valid (n := v.variants.len) (by simp [rows]) a.entry loc⟩
  have initial :
      (if a.isDefinition then ok (Defined a.weak) else ok (Undefined a.weak a.called)) =
        ok a.entry.2 := by simp [Symbol.entry]; split <;> rfl
  rw [add,submit,Variants.add,initial,bind_ok]
  dsimp only
  rw [read,bind_ok,core.option.Option.copied,bind_ok,
    current,bind_ok,show (a.signature,a.entry.2) = a.entry from rfl,choose,bind_ok]
  unfold main publish
  cases (policy v.primary v.variants.len (head (rows v) v.primary) a.entry hit).rewrite with
  | none => rfl
  | some item => cases item; rfl

def revised (xs : Rows) (old : Option Entry) (a : Symbol) :=
  let seen := prior xs a.signature
  revise (if grows old seen a.entry then xs ++ [a.entry] else xs)
    (selected old seen a.entry)

structure Step (v : Variants) (a : Symbol) (w : Variants) : Prop where
  valid : Valid (rows w) w.primary
  entries : rows w = revised (rows v) (main v) a
  leader : main w = some (selected (main v) (prior (rows v) a.signature) a.entry)
  demand : variants.demand w =
    ok (demandAfter (main v) (prior (rows v) a.signature) a.entry)
  length : (rows w).length = (rows v).length +
    if grows (main v) (prior (rows v) a.signature) a.entry then 1 else 0
  appended : (rows w)[(rows v).length]? =
    if grows (main v) (prior (rows v) a.signature) a.entry then some a.entry else none
  preserved : ∀ j < (rows v).length, j ≠ w.primary.val → (rows w)[j]? = (rows v)[j]?

theorem step (v : Variants) (valid : Valid (rows v) v.primary) (a : Symbol)
    (room : (rows v).length < Std.Usize.max) :
    ∃ w, add v a = ok w ∧ Step v a w := by
  obtain ⟨u,run,safe,more⟩ := decision v valid a
  obtain ⟨w,pub,entries,idx⟩ := writeback (v := v.variants) room safe
  have top : main w = some (selected (main v) (prior (rows v) a.signature) a.entry) := by
    unfold main
    rw [entries,idx]
    exact safe.leader
  refine ⟨w,run.trans pub,?_,?_,top,?_,?_,?_,?_⟩
  · rw [entries,idx]
    exact safe.valid valid
  · rw [entries,safe.exact valid,extended,more]
    rfl
  · rw [observe,top,Option.any_some,demand_rule]
  · rw [entries,after_len,count,more]
    rfl
  · rw [entries,safe.new_slot,more]
    rfl
  · intro j bound ne
    rw [idx] at ne
    rw [entries,safe.other ne,old_slot _ _ bound]

#print axioms decision
#print axioms step

end Wasm.Signature
