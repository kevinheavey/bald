import TraceKeep

/-! Bald finds the next table for stack traces where the claim's reader does. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_sframe TraceRead TraceSteps TraceTable
open SystemLink (Machine)
namespace TraceNext
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSimpArgs false

/-- The first byte that isn't zero. -/
structure First (b : ByteArray) (p s : Nat) : Prop where
  from_ : p ≤ s
  zero : ∀ q, p ≤ q → q < s → Relr.Elf.bytes b q = 0

theorem skip_first (b : ByteArray) : ∀ n p, First b p (SystemLink.Traces.skip b n p) ∧ SystemLink.Traces.skip b n p ≤ p+n ∧
    (SystemLink.Traces.skip b n p < p+n → Relr.Elf.bytes b (SystemLink.Traces.skip b n p) ≠ 0) := by
  intro n
  induction n with
  | zero => intro p; exact ⟨⟨Nat.le_refl _,fun q a b => by simp only [SystemLink.Traces.skip] at b; omega⟩,Nat.le_refl _,fun h => by simp [SystemLink.Traces.skip] at h⟩
  | succ n ih =>
    intro p
    by_cases zero : Relr.Elf.bytes b p = 0
    · obtain ⟨⟨a,z⟩,c,d⟩ := ih (p+1)
      have next : SystemLink.Traces.skip b (n+1) p = SystemLink.Traces.skip b n (p+1) := by simp [SystemLink.Traces.skip,zero]
      rw [next]
      refine ⟨⟨by omega,fun q lo hi => ?_⟩,by omega,fun h => d (by omega)⟩
      by_cases e : q = p
      · rw [e]; exact zero
      · exact z q (by omega) hi
    · have next : SystemLink.Traces.skip b (n+1) p = p := by simp [SystemLink.Traces.skip,zero]
      rw [next]
      exact ⟨⟨Nat.le_refl _,fun q lo hi => by omega⟩,by omega,fun _ => zero⟩

theorem skip_to {b : ByteArray} {p s : Nat} (first : First b p s) (inside : s < b.size) (some_ : Relr.Elf.bytes b s ≠ 0) :
    SystemLink.Traces.skip b (b.size-p) p = s := by
  obtain ⟨⟨a,z⟩,c,d⟩ := skip_first b (b.size-p) p
  have := first.from_
  rcases Nat.lt_trichotomy (SystemLink.Traces.skip b (b.size-p) p) s with h | h | h
  · exact absurd (first.zero _ a h) (d (by omega))
  · exact h
  · exact absurd (z s first.from_ h) some_

theorem skip_end {b : ByteArray} {p : Nat} (le : p ≤ b.size) (first : First b p b.size) : SystemLink.Traces.skip b (b.size-p) p = b.size := by
  obtain ⟨⟨a,z⟩,c,d⟩ := skip_first b (b.size-p) p
  by_cases h : SystemLink.Traces.skip b (b.size-p) p < b.size
  · exact absurd (first.zero _ a h) (d (by omega))
  · omega

theorem next_ok {r : Reader} {stop : Std.Usize} {o : Option Std.Usize} (room : (file r).size+2^40 ≤ Std.Usize.max) (ran : next_table r.bytes stop = ok (.Ok o)) :
    stop.val ≤ (file r).size ∧ SystemLink.Traces.skip (file r) ((file r).size-stop.val) stop.val = (o.map (·.val)).getD (file r).size ∧
      ∀ s, o = some s → stop.val ≤ s.val ∧ s.val < (file r).size ∧ s.val%8 = 0 := by
  unfold next_table at ran
  obtain ⟨s,cut,ran⟩ := bound ran
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index] at cut
  split at cut
  case isFalse => simp at cut
  rename_i le
  have le : stop.val ≤ (file r).size := by rw [file_size]; simpa using le
  cases ok_inj cut
  obtain ⟨i,is,ran⟩ := bound ran
  cases ok_inj is
  rw [core.slice.iter.IteratorSliceIter.position_eq next_table.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool () (fun b => b != 0#u8) (fun _ => rfl)] at ran
  have dropped : (r.bytes.drop stop).val = r.bytes.val.drop stop.val := by simp
  have long : (r.bytes.drop stop).val.length = (file r).size-stop.val := by rw [dropped,List.length_drop,file_size]
  -- Bytes in front of the search's find are zero.
  have zeros : ∀ q, stop.val ≤ q → q < stop.val+(r.bytes.drop stop).val.findIdx (fun b => b != 0#u8) → Relr.Elf.bytes (file r) q = 0 := by
    intro q lo hi
    have few : (r.bytes.drop stop).val.findIdx (fun b => b != 0#u8) ≤ _ := List.findIdx_le_length
    rw [long] at few
    have inside : q < r.bytes.val.length := by rw [← file_size]; omega
    have miss := List.not_of_lt_findIdx (p := fun b => b != 0#u8) (xs := (r.bytes.drop stop).val) (i := q-stop.val) (by omega)
    rw [file,byte_at _ _ inside]
    have same : r.bytes.val[q] = (r.bytes.drop stop).val[q-stop.val]'(by omega) := by
      simp only [dropped,List.getElem_drop]; congr 1; omega
    have miss : (r.bytes.drop stop).val[q-stop.val]'(by omega) = 0#u8 := by simpa using miss
    rw [same,miss]; rfl
  refine ⟨le,?_⟩
  split at ran
  · rename_i found
    have found' : (r.bytes.drop stop).val.findIdx (fun b => b != 0#u8) < (file r).size-stop.val := by rw [← long]; exact found
    have hit := List.findIdx_getElem (w := found)
    have place : stop.val+(r.bytes.drop stop).val.findIdx (fun b => b != 0#u8) < r.bytes.val.length := by rw [← file_size]; omega
    obtain ⟨s,s1,w1,v1⟩ := Straight.plusSize stop (Std.Usize.ofNatCore ((r.bytes.drop stop).val.findIdx (fun b => b != 0#u8)) (by have := (r.bytes.drop stop).property; scalar_tac))
      (by rw [file_size] at room; show stop.val+List.findIdx _ _ ≤ _; omega)
    have v1 : s.val = stop.val+(r.bytes.drop stop).val.findIdx (fun b => b != 0#u8) := v1
    replace ran := peel rfl ran
    take ran as s1 w1
    obtain ⟨b,test,ran⟩ := bound ran
    have test : (s.val%8 == 0) = b := ok_inj test
    split at ran
    · rename_i yes
      cases core.result.Result.Ok.inj (ok_inj ran)
      have even : s.val%8 = 0 := by rw [yes] at test; simpa using test
      have inside : s.val < (file r).size := by rw [file_size]; omega
      have full : Relr.Elf.bytes (file r) s.val ≠ 0 := by
        rw [file,byte_at _ _ (by omega)]
        intro no
        have same : r.bytes.val[s.val]'(by omega) = (r.bytes.drop stop).val[(r.bytes.drop stop).val.findIdx (fun b => b != 0#u8)]'found := by
          rw [List.getElem_of_eq dropped,List.getElem_drop]; congr 1
        rw [← same] at hit
        have hit : r.bytes.val[s.val]'(by omega) ≠ 0#u8 := by simpa using hit
        exact hit (UScalar.eq_of_val_eq no)
      refine ⟨by simpa using skip_to ⟨by omega,fun q lo hi => zeros q lo (by omega)⟩ inside full,?_⟩
      intro t is; cases is; exact ⟨by omega,inside,even⟩
    · cases ok_inj ran
  · rename_i none_
    have all_ : (r.bytes.drop stop).val.findIdx (fun b => b != 0#u8) = _ := Nat.le_antisymm List.findIdx_le_length (Nat.le_of_not_lt none_)
    rw [long] at all_
    replace ran := peel rfl ran
    cases core.result.Result.Ok.inj (ok_inj ran)
    exact ⟨by simpa using skip_end le ⟨le,fun q lo hi => zeros q lo (by omega)⟩,by simp⟩

#print axioms next_ok
end TraceNext
