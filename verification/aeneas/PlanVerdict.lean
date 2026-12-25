import Straight
import InputCachePatchPlan

/-! What a patch concludes from the record of a section and its new contents. It leaves a section alone only for one of the
reasons in `Alone`, and keeps the old bytes of its relocations only if the size and the hash of the windows are the old ones. -/
open Aeneas Aeneas.Std Result bald_input_cache_patch_plan bald_input_cache_patch
open bald_input_fingerprint (SecFp)
open bald_input_cache_patch_plan.bald_input_patch_compare (Comparison)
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
  | .Resize => ¬ Windowed old sec ∧ Flag old 1#u8 ∧ (Sized old sec → table = none) ∧ (old.check = .Hashed ∨ old.check = .Output)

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

/-- `inspect_sound` for closures that may not return: a verdict rests only on the answers that it asked for. -/
theorem inspect_said {C T : Type} {compares : core.ops.function.FnOnce C Unit Comparison} {tables : core.ops.function.FnOnce T Unit (Option Table)}
    {old : Previous} {sec : SecFp} {compare : C} {table : T} {seen : Comparison} {kind : Option Table} {e : Edit}
    (sees : ∀ x, compares.call_once compare () = ok x → seen = x) (knows : ∀ x, tables.call_once table () = ok x → kind = x)
    (run : inspect compares tables old sec compare table = ok (some e)) : Sound old sec seen kind e := by
  obtain ⟨r,again,sound⟩ := inspect_sound ⟨fun (_ : Unit) _ => ok seen⟩ ⟨fun (_ : Unit) _ => ok kind⟩ old sec () () seen kind rfl rfl
  refine sound e ?_
  suffices h : inspect ⟨fun (_ : Unit) _ => ok seen⟩ ⟨fun (_ : Unit) _ => ok kind⟩ old sec () () = ok (some e) by
    rw [h] at again; exact (by simpa using again.symm)
  clear again sound
  unfold inspect at run ⊢
  obtain ⟨n,size,_⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec sec.body.len)
  simp only [size,bind_ok] at run ⊢
  cases n with
  | Err _ => simp [core.result.Result.ok,core.option.Try.branch,core.option.FromResidual.from_residual] at run
  | Ok val =>
    simp only [core.result.Result.ok,core.option.Try.branch,bind_ok,lift] at run ⊢
    generalize compares.call_once compare () = a at sees run
    generalize tables.call_once table () = b at knows run
    -- Each closure is asked in the same places, and the verdict only exists behind an answer.
    have first {f : Comparison → Result (Option Edit)} (h : (a >>= f) = ok (some e)) : f seen = ok (some e) := by
      cases a with
      | ret x => obtain rfl := sees x rfl; simpa using h
      | vis _ _ => simp at h
      | div => simp at h
    have second {f : Option Table → Result (Option Edit)} (h : (b >>= f) = ok (some e)) : f kind = ok (some e) := by
      cases b with
      | ret x => obtain rfl := knows x rfl; simpa using h
      | vis _ _ => simp at h
      | div => simp at h
    by_cases drop : ((old.flags &&& 128#u8) != 0#u8) = true
    · simp only [drop,ite_true] at run ⊢; exact run
    simp only [drop,Bool.false_eq_true,ite_false] at run ⊢
    by_cases s_ : val = old.size <;> by_cases w : sec.winhash = old.winhash <;>
      by_cases h : sec.sechash = old.sechash <;> cases check : old.check <;>
      simp only [s_,w,h,check,ite_true,ite_false,bind_ok,decide_true,decide_false,Bool.false_eq_true] at run ⊢ <;>
      first
        | exact run
        | exact second run
        | (have run := first run; cases seen <;> first | exact run | exact second run)

#print axioms inspect_sound
#print axioms inspect_said

end PlanVerdict
