import VariantPolicy

/-! The callback searches the actual vector. It returns no index exactly
when the incoming class is absent. Uniqueness then identifies the slot
whenever that class is already primary. -/
open Aeneas Aeneas.Std Result variants Binding
namespace Wasm.Signature

def head (xs : Rows) (i : Slot) := xs[i.val]?

structure Valid (xs : Rows) (i : Slot) : Prop where
  current : xs = [] ∨ i.val < xs.length
  unique : ∀ {j k : Nat} {a b : Entry}, xs[j]? = some a → xs[k]? = some b → a.1 = b.1 → j = k
  kept : ∀ a ∈ xs, xs.length = 1 ∨ retained a.2 = true

def Missing (xs : Rows) (c : Std.U32) := ∀ a ∈ xs, c ≠ a.1

def Located (xs : Rows) (c : Std.U32) : Option Slot → Prop
  | none => Missing xs c
  | some j => ∃ b, xs[j.val]? = some (c,b)

theorem Valid.agrees {xs : Rows} {i : Slot} (v : Valid xs i) {c : Std.U32} {hit : Option Slot}
    (loc : Located xs c hit) : agrees i (head xs i) c hit := by
  intro p mem eq
  have read : xs[i.val]? = some p := mem
  cases hit with
  | none => exact False.elim (loc p (List.mem_of_getElem? read) eq)
  | some j =>
    obtain ⟨b,found⟩ := loc
    have same : j.val = i.val := v.unique found read eq
    rw [UScalar.eq_of_val_eq same]

def prior (xs : Rows) (c : Std.U32) := xs.find? fun r => decide (r.1 = c)

theorem Valid.prior {xs : Rows} {i : Slot} (v : Valid xs i) {c : Std.U32} {hit : Option Slot}
    (loc : Located xs c hit) :
    prior xs c = hit.bind fun j => xs[j.val]? := by
  cases hit with
  | none =>
    apply List.find?_eq_none.mpr
    intro e mem yes
    exact loc e mem (of_decide_eq_true yes).symm
  | some j =>
    obtain ⟨b,found⟩ := loc
    rw [Option.bind_some,found]
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp found
    refine List.find?_eq_some_iff_getElem.mpr ⟨decide_eq_true rfl,j.val,lt,eq,?_⟩
    intro k before
    have present := List.getElem?_eq_getElem (l := xs) (Nat.lt_trans before lt)
    have ne : xs[k].1 ≠ c := fun same => Nat.ne_of_lt before (v.unique present found same)
    simp [ne]

abbrev callback := Variants.add.closure_1.Insts.CoreOpsFunctionFnOnceTupleOptionUsize
abbrev matchesClass := Variants.add.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleShared3PairU32BindingBool

theorem locate (v : alloc.vec.Vec Entry) (c : Std.U32) :
    ∃ hit, callback.call_once (v,c) () = ok hit ∧ Located v.val c hit := by
  let test := fun x : Entry => decide (x.1 = c)
  have pure (x : Entry) : matchesClass.call_mut c x = ok (test x,c) := by cases x; rfl
  have run := core.slice.iter.IteratorSliceIter.position_eq matchesClass c test pure v.deref
  have rows : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
  dsimp [Variants.add.closure_1.Insts.CoreOpsFunctionFnOnceTupleOptionUsize.call_once]
  simp only [core.slice.Slice.iter,bind_ok]
  change ∃ hit, (do let (o,_) ← core.slice.iter.IteratorSliceIter.position matchesClass ⟨v.deref,0⟩ c
                    ok o) = ok hit ∧ Located v.val c hit
  rw [run]
  split
  · rename_i lt
    rw [bind_ok]
    refine ⟨_,rfl,?_⟩
    unfold Located
    simp only [Std.Usize.ofNatCore,UScalar.ofNatCore_val_eq,← rows,List.getElem?_eq_getElem lt]
    have key : v.deref.val[v.deref.val.findIdx test].1 = c :=
      of_decide_eq_true (List.findIdx_getElem (w := lt))
    exact ⟨_,by rw [← key]⟩
  · rename_i absent
    rw [bind_ok]
    refine ⟨none,rfl,?_⟩
    intro x mem same
    exact absent (List.findIdx_lt_length.mpr ⟨x,rows.symm ▸ mem,decide_eq_true same.symm⟩)

#print axioms locate

end Wasm.Signature
