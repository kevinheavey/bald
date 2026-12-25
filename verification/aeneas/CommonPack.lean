import LayoutCommonStorage
import AlignUp
import Straight
import LoopRounds

/-! COMMON symbols in one block: `pack_checked` gives them the offsets of
`RunPacking.pack`, in the order of the list, and the strictest alignment. A
block that does not fit in 64 bits is refused. -/
open Aeneas Aeneas.Std Result
namespace CommonPack
open bald_layout_common_storage
open RunPacking (up Item Fits)
open AlignUp
-- Subtraction is checked or wraps, depending on the build.
set_option linter.unusedSimpArgs false

/-- A symbol, its size and its alignment. -/
abbrev Row := bald_input_types.GlobalId × Std.U64 × Std.U64

def item (x : Row) : Item := ⟨x.2.2.val,x.2.1.val⟩

private theorem aligned (a x : Std.U64) :
    ∃ r, bald_arithmetic.checked_align_up_pow2 x a = ok r ∧
      r.map UScalar.val = if a.val.isPowerOfTwo ∧ x.val + (a.val - 1) < 2^64 then some (up a.val x.val) else none := by
  unfold bald_arithmetic.checked_align_up_pow2 bald_arithmetic.Pow2Alignment.new
  simp only [core.num.U64.is_power_of_two,UScalar.is_power_of_two,bind_ok,decide_eq_true_eq]
  by_cases pow : a.val.isPowerOfTwo
  · have h := (power_iff a).mp pow
    obtain ⟨m,sub,wrap,mv⟩ := Straight.minus64 a 1#u64 (by have := h.pos; scalar_tac)
    replace mv : m.val = a.val - 1 := by scalar_tac
    have value := checked (x := x) h mv
    unfold bald_arithmetic.Pow2Alignment.checked_align_up bald_arithmetic.Pow2Alignment.align_down
    simp only [pow,ite_true,bind_ok,sub,wrap,lift,true_and]
    rw [← value]
    cases Std.U64.checked_add x m <;> exact ⟨_,rfl,rfl⟩
  · simp only [pow,ite_false,bind_ok,false_and]
    exact ⟨none,rfl,rfl⟩

/-- What the loop adds, or that it stops. -/
structure Packed (start : Nat) (top : Std.U64) (xs : List Row) (r : Option (Std.U64 × Std.U64))
    (new : List (bald_input_types.GlobalId × Std.U64)) : Prop where
  fits : (∀ x ∈ xs, Power x.2.2) → Fits start (xs.map item) → ∃ stop max, r = some (stop,max) ∧
    (new.map (·.2.val),stop.val) = RunPacking.pack start (xs.map item) ∧ new.map (·.1) = xs.map (·.1) ∧
      max.val = (xs.map (·.2.2.val)).foldl Nat.max top.val
  fails : ¬((∀ x ∈ xs, Power x.2.2) ∧ Fits start (xs.map item)) → r = none

private theorem walk (s : Slice Row) : ∀ (xs : List Row) (i : Nat) (out : alloc.vec.Vec (bald_input_types.GlobalId × Std.U64))
    (n top : Std.U64), s.val.drop i = xs → out.val.length + xs.length ≤ Std.Usize.max →
    ∃ r out' new, pack_checked_loop ⟨s,i⟩ out n top = ok (r,out') ∧ (r ≠ none → out'.val = out.val ++ new) ∧
      Packed n.val top xs r new := by
  intro xs
  induction xs with
  | nil =>
    intro i out n top start _
    refine ⟨some (n,top),out,[],LoopRounds.last ?_,by simp,?_⟩
    · simp only [pack_checked_loop.body,LoopRounds.noItem s i start,bind_ok,uncurry]
    · exact ⟨fun _ _ => ⟨n,top,rfl,rfl,rfl,rfl⟩,fun no => (no ⟨by simp,trivial⟩).elim⟩
  | cons x xs ih =>
    intro i out n top start room
    obtain ⟨step,rest,_⟩ := LoopRounds.item s i x xs start
    obtain ⟨id,size,a⟩ := x
    obtain ⟨r,run,value⟩ := aligned a n
    have stop (h : ¬((∀ x ∈ (id,size,a) :: xs, Power x.2.2) ∧ Fits n.val (((id,size,a) :: xs).map item)))
        (e : pack_checked_loop.body ⟨s,i⟩ out n top = ok (.done (none,out))) :
        ∃ r out' new, pack_checked_loop ⟨s,i⟩ out n top = ok (r,out') ∧ (r ≠ none → out'.val = out.val ++ new) ∧
          Packed n.val top ((id,size,a) :: xs) r new :=
      ⟨none,out,[],LoopRounds.last e,fun h => (h rfl).elim,⟨fun p f => (h ⟨p,f⟩).elim,fun _ => rfl⟩⟩
    cases r with
    | none =>
      refine stop ?_ ?_
      · rintro ⟨p,f⟩
        rw [ite_eq_left ⟨(power_iff a).mpr (p _ List.mem_cons_self),f.1⟩] at value
        cases value
      · simp only [pack_checked_loop.body,step,bind_ok,uncurry,lift,run,core.option.Try.branch,
          core.option.FromResidual.from_residual]
    | some o =>
      split at value
      swap
      · cases value
      rename_i good
      have ov : o.val = up a.val n.val := by simpa using value
      have sum := Std.U64.checked_add_bv_spec o size
      cases e : Std.U64.checked_add o size with
      | none =>
        rw [e] at sum
        refine stop ?_ ?_
        · rintro ⟨_,f⟩
          have := f.2.1
          simp only [item] at this
          simp only at sum
          scalar_tac
        · simp only [pack_checked_loop.body,step,bind_ok,uncurry,lift,run,e,core.option.Try.branch,
            core.option.FromResidual.from_residual]
      | some z =>
        rw [e] at sum
        simp only at sum
        have zv : z.val = up a.val n.val + size.val := by rw [sum.2.1,ov]
        obtain ⟨out',push,pv⟩ := Straight.result (alloc.vec.Vec.push_spec out (id,o) (by simp at room ⊢; omega))
        obtain ⟨r,last,new,more,whole,done_⟩ := ih (i+1) out' z (core.cmp.impls.OrdU64.max top a) rest
          (by rw [pv]; simp at room ⊢; omega)
        refine ⟨r,last,(id,o) :: new,(LoopRounds.more ?_).trans more,fun h => ?_,?_,?_⟩
        · simp only [pack_checked_loop.body,step,bind_ok,uncurry,lift,run,e,core.option.Try.branch,push]
        · rw [whole h,pv]
          simp
        · intro p f
          obtain ⟨last,max,rfl,packed,ids,most⟩ := done_.fits (fun y m => p y (List.mem_cons_of_mem _ m))
            (by rw [zv]; exact f.2.2)
          refine ⟨last,max,rfl,?_,by simp [ids],?_⟩
          · rw [zv] at packed
            simp only [List.map_cons,RunPacking.pack,item,← packed,ov]
          · rw [most]
            simp only [List.map_cons,List.foldl_cons]
            congr 1
            simp only [core.cmp.impls.OrdU64.max]
            split <;> scalar_tac
        · intro no
          refine done_.fails fun both => no ⟨?_,?_,?_,?_⟩
          · intro y m
            rcases List.mem_cons.mp m with rfl | m
            · exact (power_iff a).mp good.1
            · exact both.1 y m
          · exact good.2
          · have := z.hBounds
            simp only [item]
            scalar_tac
          · simp only [item]
            rw [← zv]
            exact both.2

/-- The offsets go behind those that `offsets` had. -/
theorem pack_exact (commons : Slice Row) (start : Std.U64) (offsets : alloc.vec.Vec (bald_input_types.GlobalId × Std.U64))
    (room : offsets.val.length + commons.val.length ≤ Std.Usize.max) :
    ∃ r out new, pack_checked commons start offsets = ok (r,out) ∧ (r ≠ none → out.val = offsets.val ++ new) ∧
      Packed start.val 1#u64 commons.val r new := by
  obtain ⟨r,out,new,run,rest⟩ := walk commons commons.val 0 offsets start 1#u64 (by simp) room
  exact ⟨r,out,new,by simpa only [pack_checked,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    core.slice.Slice.iter,bind_ok] using run,rest⟩

#print axioms pack_exact
end CommonPack
