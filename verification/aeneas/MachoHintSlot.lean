import IteratorStream
import MachoHintFind

/-! Where the file has a slot of the GOT that an address names. -/
open Aeneas Aeneas.Std Result bald_macho_loh
open MachoHintFind
namespace MachoHintSlot
-- Some steps below are needed in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

/-- The test of `got_location` for a section. -/
def around (a b : Nat) (s : bald_macho_core.OutSec) : Bool :=
  !s.zerofill && decide (s.addr.val ≤ a) && (U64.checked_add s.addr s.extent.size).any fun e => decide (b ≤ e.val)

private theorem test (a b : Std.U64) (s : bald_macho_core.OutSec) :
    got_location.closure.Insts.CoreOpsFunctionFnMutTupleShared4Shared1OutSecBool.call_mut (a,b) s = ok (around a.val b.val s,(a,b)) := by
  change (if s.zerofill then ok (false,(a,b)) else if a ≥ s.addr then _ else ok (false,(a,b))) = _
  unfold around
  cases s.zerofill with
  | true => simp
  | false =>
    by_cases h : a ≥ s.addr
    · have h' : s.addr.val ≤ a.val := h
      simp only [Bool.false_eq_true,ite_false,h,ite_true,h',bald_macho_core.SectionExtent.allocated,lift,bind_ok]
      cases U64.checked_add s.addr s.extent.size with
      | none => simp [core.option.Option.is_some_and]; rfl
      | some e =>
        simp [core.option.Option.is_some_and,got_location.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once]; rfl
    · have h' : ¬ s.addr.val ≤ a.val := h
      simp [h,h']

theorem location_is (len : Std.Usize) (outs : Slice bald_macho_core.OutSec) (a : Std.U64) : ∃ o, got_location len outs a = ok o ∧
    ∀ f s, o = some (f,s) → s ∈ outs.val ∧ s.zerofill = false ∧ s.addr.val ≤ a.val ∧ f.val = s.offset.val+(a.val-s.addr.val) ∧ f.val+8 ≤ len.val := by
  have eight64 : (8#u64 : Std.U64).val = 8 := rfl
  have eight : (8#usize : Std.Usize).val = 8 := rfl
  have no : ∀ {r : Result (Option (Std.Usize × bald_macho_core.OutSec))}, r = ok none → ∃ o, r = ok o ∧
    ∀ f s, o = some (f,s) → s ∈ outs.val ∧ s.zerofill = false ∧ s.addr.val ≤ a.val ∧ f.val = s.offset.val+(a.val-s.addr.val) ∧ f.val+8 ≤ len.val :=
    fun h => ⟨none,h,by simp⟩
  unfold got_location
  simp only [lift,bind_ok]
  have s1 := sum_is a 8#u64
  cases e1 : U64.checked_add a 8#u64 with
  | none => exact no (by simp)
  | some b =>
  obtain ⟨j,run⟩ := IteratorStream.findOn (core.iter.traits.iterator.IteratorSliceIter bald_macho_core.OutSec)
    got_location.closure.Insts.CoreOpsFunctionFnMutTupleShared4Shared1OutSecBool (a,b) (around a.val b.val)
    (IteratorStream.slice outs) fun s _ => test a b s
  change core.slice.iter.IteratorSliceIter.find _ _ _ = _ at run
  simp only [core.option.Try.branch,core.slice.Slice.iter,run,bind_ok,uncurry]
  cases found : outs.val.find? (around a.val b.val) with
  | none => exact no (by simp)
  | some s =>
  have mem := List.mem_of_find?_eq_some found
  have is := List.find?_some found
  simp only [around,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at is
  obtain ⟨⟨filled,before⟩,_⟩ := is
  obtain ⟨d,run,wrap,d_is⟩ := Straight.minus64 a s.addr before
  simp only [run,wrap,bind_ok]
  have s2 := sum_is (core.convert.num.FromU64U32.from s.offset) d
  cases e2 : U64.checked_add (core.convert.num.FromU64U32.from s.offset) d with
  | none => exact no (by simp [e2])
  | some g =>
  rw [e2] at s2; simp only at s2
  have off : (core.convert.num.FromU64U32.from s.offset).val = s.offset.val := by simp
  obtain ⟨r,run,fits,big⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec g)
  simp only [run,bind_ok]
  by_cases wide_ : g.val ≤ Std.Usize.max
  swap
  · exact no (by simp [big (by omega)])
  obtain ⟨u,rfl,u_is⟩ := fits wide_
  simp only [core.result.Result.ok,bind_ok]
  have s3 := sum_size u 8#usize
  cases e3 : Usize.checked_add u 8#usize with
  | none => exact no (by simp [e3])
  | some v =>
  rw [e3] at s3; simp only [eight] at s3
  by_cases out : len.val < v.val
  · exact no (by simp [e3,out])
  refine ⟨some (u,s),by simp [e3,out],?_⟩
  rintro _ _ ⟨⟩
  exact ⟨mem,filled,before,by omega,by omega⟩

#print axioms location_is

end MachoHintSlot
