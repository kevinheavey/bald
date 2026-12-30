import Coff
import PartialLoop
import LoopRounds

/-! A loop over `(0..).zip(symbols)`. -/
open Aeneas Aeneas.Std Result ControlFlow bald_coff bald_coff_index
open PartialLoop (Gives)
namespace CoffEach

abbrev numbers := core.ops.range.RangeFrom.Insts.CoreIterTraitsIteratorIterator core.iter.range.StepU32
abbrev Numbered (I : Type) := core.iter.adapters.zip.Zip (core.ops.range.RangeFrom Std.U32) I

private theorem forward (k : Std.U32) (lt : k.val+1 < 2^32) : ∃ n : Std.U32, n.val = k.val+1 ∧
    core.ops.range.RangeFrom.Insts.CoreIterTraitsIteratorIterator.next core.iter.range.StepU32 ⟨k⟩ = ok (some k,⟨n⟩) := by
  refine ⟨UScalar.ofNatCore (k.val+1) (by simpa using lt),by simp,?_⟩
  unfold core.ops.range.RangeFrom.Insts.CoreIterTraitsIteratorIterator.next
  have : k.val+(1#usize).val ≤ UScalar.max .U32 := by
    have : UScalar.max .U32 = 2^32-1 := by simp [Std.U32.max,Std.U32.numBits]
    rw [this]; show k.val+1 ≤ _; omega
  simp only [core.iter.range.StepU32,core.iter.range.UScalarStep,core.iter.range.UScalarStep.forward_checked]
  rw [dite_eq_left this,bind_ok]; rfl

/-- **`step` keeps `inv` for each symbol, so it holds after all.** `inv k` is about what the loop carries before symbol `k`. -/
theorem each_symbol {I V : Type} {inst : core.iter.traits.iterator.Iterator I bald_coff_types.Symbol} (step : Std.U32 → bald_coff_types.Symbol → V → Result V)
    {body : Numbered I × V → Result (ControlFlow (Numbered I × V) V)}
    (is : ∀ z v, body (z,v) = (do
      let r ← core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next numbers inst z
      match r.1 with
      | none => ok (.done v)
      | some p => do let w ← step p.1 p.2 v; ok (.cont (r.2,w))))
    {all : List bald_coff_types.Symbol} (few : all.length+1 < 2^32) (inv : Nat → V → Prop)
    (keeps : ∀ (k : Std.U32) t v w, all[k.val]? = some t → inv k.val v → step k t v = ok w → inv (k.val+1) w) {it : I} (yields : inst.Yields it all) {v : V} (start : inv 0 v) :
    Gives (loop body (⟨⟨0#u32⟩,it⟩,v)) (inv all.length) := by
  suffices rest : ∀ {i : I} {ts : List bald_coff_types.Symbol}, inst.Yields i ts → ∀ (k : Std.U32) (x : V), all.drop k.val = ts → k.val ≤ all.length → inv k.val x →
      Gives (loop body (⟨⟨k⟩,i⟩,x)) (inv all.length) from rest yields 0#u32 v rfl (Nat.zero_le _) start
  intro i ts yields
  induction yields with
  | @nil i j stop =>
    intro k x left le here y run
    obtain ⟨n,_,forth⟩ := forward k (by omega)
    have done_ : k.val = all.length := by
      by_contra no
      rw [List.drop_eq_getElem_cons (by omega)] at left; cases left
    rw [LoopRounds.last (y := x) (by
      rw [is]; simp only [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,forth,stop,bind_ok,uncurry_apply_pair])] at run
    simp only [Result.ok.injEq] at run
    rw [← run,← done_]; exact here
  | @cons i j t ts next _ ih =>
    intro k x left le here y run
    have at_ : all[k.val]? = some t := by
      have := congrArg (·[0]?) left
      simpa using this
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨n,nv,forth⟩ := forward k (by omega)
    rw [loop.eq_1] at run
    obtain ⟨r,once_,run⟩ := PartialLoop.bound run
    rw [is] at once_
    simp only [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,forth,next,bind_ok,uncurry_apply_pair] at once_
    obtain ⟨w,one,once_⟩ := PartialLoop.bound once_
    simp only [Result.ok.injEq] at once_
    subst once_
    refine ih n w ?_ (by omega) (nv ▸ keeps k t x w at_ here one) y run
    rw [nv,← List.drop_drop,left]; rfl

/-- **A loop over an iterator adds up what it does for each item.** `rel` says what the loop carries, and `g` what item `r` adds to it. -/
theorem each_item {I T V W R : Type} {inst : core.iter.traits.iterator.Iterator I T} {rel : V → W → Prop} {g : W → R → W} (step : T → V → Result V)
    {body : I × V → Result (ControlFlow (I × V) V)}
    (is : ∀ i v, body (i,v) = (do
      let r ← inst.next i
      match r.1 with
      | none => ok (.done v)
      | some t => do let w ← step t v; ok (.cont (r.2,w)))) {it : I} {ts : List T} (yields : inst.Yields it ts) : ∀ {rs : List R},
    List.Forall₂ (fun t r => ∀ v w, rel v w → ∃ v', step t v = ok v' ∧ rel v' (g w r)) ts rs → ∀ {v w}, rel v w →
      ∃ v', loop body (it,v) = ok v' ∧ rel v' (rs.foldl g w) := by
  induction yields with
  | nil stop =>
    intro rs same v w start
    cases same
    exact ⟨v,LoopRounds.last (by rw [is,stop,bind_ok]),start⟩
  | cons next _ ih =>
    intro rs same v w start
    cases same with
    | cons one rest =>
      obtain ⟨u,run,fine⟩ := one v w start
      obtain ⟨v',ran,all⟩ := ih rest fine
      exact ⟨v',(LoopRounds.more (by rw [is,next]; simp only [bind_ok,run])).trans ran,all⟩

#print axioms each_symbol
#print axioms each_item
end CoffEach
