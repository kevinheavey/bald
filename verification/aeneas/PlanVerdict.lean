import Straight
import InputCachePatch

/-! What a patch concludes from the record of a section and its new contents. It leaves a section alone only for one of the
reasons in `Alone`, and keeps the old bytes of its relocations only if the size and the hash of the windows are the old ones. -/
open Aeneas Aeneas.Std Result bald_input_cache_patch
open bald_input_fingerprint (SecFp)
open bald_input_patch_compare (Comparison)
namespace PlanVerdict
/-- The section has its recorded size. -/
def Sized (old : Previous) (sec : SecFp) : Prop := sec.body.len.val = old.size.val
/-- Its relocations are where they were, over the bytes that they had. -/
def Windowed (old : Previous) (sec : SecFp) : Prop := Sized old sec ∧ sec.winhash = old.winhash
/-- A bit of the recorded flags. -/
def Flag (old : Previous) (bit : Std.U8) : Prop := (old.flags &&& bit) ≠ 0#u8

/-- Why nothing is written for a section. `seen` is the comparison with the old file. -/
inductive Alone (old : Previous) (sec : SecFp) (seen : Comparison) : Prop where
  /-- It takes no part in the output as it is, and has its size. -/
  | dropped (flag : Flag old 128#u8) (size : Sized old sec)
  /-- One hash covers it together with others, which the caller compares, or it reaches no output. -/
  | elsewhere (check : old.check = .Aggregate ∨ old.check = .Ignored)
  | hash (check : old.check = .Hashed) (size : Sized old sec) (same : sec.sechash = old.sechash)
  /-- The old file has its bytes around the windows. -/
  | output (check : old.check = .Output) (windows : Windowed old sec) (same : seen = .Unchanged)

/-- What each verdict guarantees. `seen` and `table` are what the two closures would return. -/
def Sound (old : Previous) (sec : SecFp) (seen : Comparison) (table : Option Table) : Edit → Prop
  | .Skip => Alone old sec seen
  | .Defer kind => Sized old sec ∧ table = some kind
  | .Restore how => Windowed old sec ∧ Flag old 1#u8 ∧ table = none ∧ (how = .Changed ∨ old.check = .Output ∧ how = seen)
  | .Resize => ¬ Windowed old sec ∧ Flag old 1#u8 ∧ (Sized old sec → table = none)

theorem inspect_sound {C T : Type} (compares : core.ops.function.FnOnce C Unit Comparison) (tables : core.ops.function.FnOnce T Unit (Option Table))
    (old : Previous) (sec : SecFp) (compare : C) (table : T) (seen : Comparison) (kind : Option Table)
    (sees : compares.call_once compare () = ok seen) (knows : tables.call_once table () = ok kind) :
    ∃ r, inspect compares tables old sec compare table = ok r ∧ ∀ e, r = some e → Sound old sec seen kind e := by
  unfold inspect
  obtain ⟨r,run,fits⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec sec.body.len)
  simp only [run,bind_ok]
  cases r with
  | Err _ =>
    exact ⟨none,by simp [core.result.Result.ok,core.option.Try.branch,core.option.FromResidual.from_residual],fun _ h => by cases h⟩
  | Ok val =>
    have is : val.val = sec.body.len.val := by
      by_cases top : sec.body.len.val ≤ Std.U32.max
      · obtain ⟨x,e,v⟩ := fits.1 top
        cases e; exact v
      · cases fits.2 (by omega)
    have size : (val = old.size) ↔ Sized old sec := by
      unfold Sized
      rw [← is]
      exact ⟨congrArg _,UScalar.eq_of_val_eq⟩
    simp only [core.result.Result.ok,core.option.Try.branch,bind_ok,lift]
    by_cases drop : Flag old 128#u8
    · have drop' : ((old.flags &&& 128#u8) != 0#u8) = true := bne_iff_ne.mpr drop
      simp only [drop',ite_true]
      by_cases s_ : Sized old sec
      · exact ⟨_,ite_eq_left (size.mpr s_),fun e h => by cases h; exact .dropped drop s_⟩
      · exact ⟨_,ite_eq_right (fun h => s_ (size.mp h)),fun e h => by cases h⟩
    have drop' : ((old.flags &&& 128#u8) != 0#u8) = false := bne_eq_false_iff_eq.mpr (Decidable.not_not.mp drop)
    simp only [drop',Bool.false_eq_true,ite_false]
    by_cases s_ : val = old.size <;> by_cases w : sec.winhash = old.winhash <;> by_cases f : (old.flags &&& 1#u8) = 0#u8 <;>
      by_cases h : sec.sechash = old.sechash <;> cases check : old.check <;> cases kind <;> cases seen <;>
      simp [s_,w,f,h,sees,knows,Sound,Windowed,← size,Flag,check] <;>
      first
        | exact .elsewhere (.inl check)
        | exact .elsewhere (.inr check)
        | exact .hash check (size.mp s_) h
        | exact .output check ⟨size.mp s_,w⟩ rfl

#print axioms inspect_sound

end PlanVerdict
