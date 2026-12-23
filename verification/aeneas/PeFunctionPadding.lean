import PeDriverLldOptions
import Straight

/-! `/functionpadmin`: the bytes before each function that can be patched, and the objects that get them. -/
open Aeneas Aeneas.Std Result bald_pe_driver_lld_options
namespace PeFunctionPadding
set_option linter.unusedSimpArgs false

/-- The bytes requested, if the machine and `/hotpatchcompatible` allow them. Only the bare switch depends on
the machine: x86 pads 5 bytes, ARM64 in any form has no default and the others pad 6. -/
def requested (asked : bald_args_pe.FunctionPadding) (hotpatch : Bool) (machine : Nat) : Option Nat :=
  let bytes := match asked with
    | .Disabled => some 0
    | .MachineDefault => if machine ∈ [0xaa64,0xa641,0xa64e] then none else some (if machine = 0x14c then 5 else 6)
    | .Bytes n => some n.val
  bytes.filter fun n => !hotpatch || 6 ≤ n

/-- `/hotpatchcompatible` is this bit of the extended characteristics. -/
def hotpatch (pe : bald_args_pe.PeArgs) : Bool := pe.ex_dll_characteristics.val.testBit 7

/-- The compiler's record says that the object can be patched. -/
def marked (o : bald_coff.CoffObject) : Bool := o.origin.any (·.val.testBit 14)

private theorem bit_test (x : Std.U32) (n : Nat) (m : Std.U32) (h : m.val = 2 ^ n) : ((x &&& m) != 0#u32) = x.val.testBit n := by
  have v : (x &&& m).val = (x.val.testBit n).toNat * 2 ^ n := by rw [UScalar.val_and,h,Nat.and_two_pow]
  cases t : x.val.testBit n with
  | false =>
    have z : x &&& m = 0#u32 := UScalar.eq_of_val_eq (by rw [v,t]; simp)
    simp [z]
  | true =>
    have z : x &&& m ≠ 0#u32 := by
      intro e
      have := congrArg UScalar.val e
      rw [v,t] at this
      simp at this
    simp [z]

/-- Every object is padded if all can be patched, and otherwise those whose record says so. -/
theorem pads (objects : Slice bald_coff.CoffObject) (padding : Std.U32) (all : Bool) :
    ∃ after, pad_objects objects padding all = ok after ∧
      after.val = objects.val.map fun o => if all ∨ marked o then {o with hotpatch_padding := padding} else o := by
  have reads (o : bald_coff.CoffObject) : hot_patchable o = ok (marked o) := by
    have bit : hot_patchable.HOT_PATCH = ok 16384#u32 := by unfold hot_patchable.HOT_PATCH; rw [Straight.shl _ _ (by decide)]; rfl
    unfold hot_patchable marked bald_coff.CoffObject.compile_flags
    cases o.origin with
    | none => simp [core.option.Option.is_some_and]
    | some flags =>
      simp only [bind_ok,bind_tc_ok,core.option.Option.is_some_and,hot_patchable.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once,
        bit,lift,Option.any_some]
      congr 1
      exact bit_test flags 14 16384#u32 rfl
  cases first : objects.val with
  | nil =>
    refine ⟨objects,?_,by simp [first]⟩
    have stop : core.slice.iter.IteratorIterMut.next (⟨objects,0⟩ : core.slice.iter.IterMut bald_coff.CoffObject) =
        ok (none,⟨objects,0⟩,fun it _ => it) := by simp [core.slice.iter.IteratorIterMut.next,first]
    unfold pad_objects
    refine (Straight.pass rfl _).trans ?_
    refine (Straight.pass (x := ⟨objects,0⟩) ?_ _).trans rfl
    unfold pad_objects_loop
    rw [loop.eq_def]
    simp [pad_objects_loop.body,stop]
  | cons o _ =>
  rw [← first]
  have : Inhabited bald_coff.CoffObject := ⟨o⟩
  obtain ⟨last,run,size,each⟩ := Straight.result (core.slice.iter.IterMut.loop_updateBody.spec
    (fun o => ok (if all ∨ marked o then {o with hotpatch_padding := padding} else o))
    (fun _ o p => p = if all ∨ marked o then {o with hotpatch_padding := padding} else o)
    (fun i b => pad_objects_loop.body padding all i b) ⟨objects,0⟩ rfl (by simp) (by
      intro it back
      unfold pad_objects_loop.body core.slice.iter.IterMut.updateBody
      congr 1
      funext ⟨o,i,b⟩
      cases o with
      | none => rfl
      | some o => cases all <;> cases m : marked o <;> simp [reads,m]))
  refine ⟨last.slice,?_,?_⟩
  · unfold pad_objects
    refine (Straight.pass rfl _).trans ?_
    exact Straight.pass run _
  · apply List.ext_getElem
    · simpa using size
    · intro i h g
      have h : i < objects.val.length := by simpa using g
      have k : i < last.slice.val.length := by simp at size; omega
      have := each i h
      simp only [getElem!_pos objects.val i h,getElem!_pos last.slice.val i k] at this
      simp [this]

private theorem requests (pe : bald_args_pe.PeArgs) (machine : Std.U16) :
    match requested pe.function_pad_min (hotpatch pe) machine.val with
    | none => requested_padding pe machine = ok (.Err ())
    | some n => ∃ padding : Std.U32, padding.val = n ∧ requested_padding pe machine = ok (.Ok padding) := by
  have allows (bytes : Std.U32) : bald_pe_write_types.characteristics.ExtendedCharacteristics.accepts_function_padding
      pe.ex_dll_characteristics bytes = ok (!hotpatch pe || decide (6 ≤ bytes.val)) := by
    have six : (bytes >= 6#u32) = (6 ≤ bytes.val) := rfl
    have t := bit_test pe.ex_dll_characteristics 7 128#u32 rfl
    unfold bald_pe_write_types.characteristics.ExtendedCharacteristics.accepts_function_padding
    have sum : (128#u32 + 0#u32 : Result Std.U32) = ok 128#u32 := rfl
    refine (Straight.pass sum _).trans ?_
    simp only [lift,bind_ok,bind_tc_ok]
    have cast : UScalar.cast .U32 128#u32 = 128#u32 := rfl
    rw [cast]
    unfold hotpatch
    rw [← t]
    by_cases z : pe.ex_dll_characteristics &&& 128#u32 = 0#u32 <;> simp [z]
  have arm : bald_coff_types.is_any_arm64 machine = ok (decide (machine.val ∈ [0xaa64,0xa641,0xa64e])) := by
    unfold bald_coff_types.is_any_arm64
    split
    · rfl
    · rfl
    · rfl
    · rename_i a b c
      congr 1; symm
      simp only [List.mem_cons,List.not_mem_nil,or_false,decide_eq_false_iff_not]
      rintro (h | h | h)
      · exact a (UScalar.eq_of_val_eq h)
      · exact b (UScalar.eq_of_val_eq h)
      · exact c (UScalar.eq_of_val_eq h)
  have x86 : machine = bald_coff_types.IMAGE_FILE_MACHINE_I386 ↔ machine.val = 0x14c := by
    unfold bald_coff_types.IMAGE_FILE_MACHINE_I386; scalar_tac
  unfold requested requested_padding
  have fails (t : Str) (o : Result (core.result.Result Std.U32 anyhow.Error)) (h : o = ok (.Err ())) :
      (do let a ← core.fmt.Arguments.from_str t; let error ← anyhow.__private.format_err a; ok (.Err error)) = o := by
    rw [h]; refine (Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl)
  have decided (bytes : Std.U32) (t : Str) : (do
      let b ← bald_pe_write_types.characteristics.ExtendedCharacteristics.accepts_function_padding pe.ex_dll_characteristics bytes
      if b then ok (core.result.Result.Ok bytes) else do
        let a ← core.fmt.Arguments.from_str t
        let error ← anyhow.__private.format_err a
        ok (core.result.Result.Err error)) = ok (if (!hotpatch pe || decide (6 ≤ bytes.val)) = true then .Ok bytes else .Err ()) := by
    refine (Straight.pass (allows bytes) _).trans ?_
    split
    · rfl
    · exact fails t _ rfl
  have answer (bytes : Std.U32) (n : Nat) (h : bytes.val = n) (o : Result (core.result.Result Std.U32 anyhow.Error))
      (run : o = ok (if (!hotpatch pe || decide (6 ≤ bytes.val)) = true then .Ok bytes else .Err ())) :
      match (some n).filter fun n => !hotpatch pe || decide (6 ≤ n) with
      | none => o = ok (.Err ())
      | some n => ∃ padding : Std.U32, padding.val = n ∧ o = ok (.Ok padding) := by
    subst h run
    by_cases c : (!hotpatch pe || decide (6 ≤ bytes.val)) = true
    · rw [Option.filter_some,ite_eq_left c,ite_eq_left c]; exact ⟨bytes,rfl,rfl⟩
    · rw [Option.filter_some,ite_eq_right c,ite_eq_right c]
  cases pe.function_pad_min with
  | Disabled => exact answer 0#u32 0 rfl _ (decided _ _)
  | MachineDefault =>
    dsimp only
    by_cases m : machine.val ∈ [0xaa64,0xa641,0xa64e]
    · rw [ite_eq_left m,Option.filter_none]
      refine (Straight.pass (arm.trans (by rw [decide_eq_true m])) _).trans ?_
      exact fails _ _ rfl
    · rw [ite_eq_right m]
      by_cases x : machine.val = 0x14c
      · rw [ite_eq_left x]
        refine answer 5#u32 5 rfl _ ?_
        refine (Straight.pass (arm.trans (by rw [decide_eq_false m])) _).trans ?_
        refine (Straight.pass (x := 5#u32) (ite_eq_left (x86.mpr x)) _).trans (decided _ _)
      · rw [ite_eq_right x]
        refine answer 6#u32 6 rfl _ ?_
        refine (Straight.pass (arm.trans (by rw [decide_eq_false m])) _).trans ?_
        refine (Straight.pass (x := 6#u32) (ite_eq_right (mt x86.mp x)) _).trans (decided _ _)
  | Bytes n => exact answer n n.val rfl _ (decided _ _)

/-- An accepted request pads the objects whose record says that they can be patched, or all of them in a native
link for x64, and keeps any earlier padding of the others. A refused one changes nothing. -/
theorem padding_exact (objects : Slice bald_coff.CoffObject) (pe : bald_args_pe.PeArgs) (machine : Std.U16) :
    ∃ after, function_padding objects pe machine = ok after ∧
      match requested pe.function_pad_min (hotpatch pe) machine.val with
      | none => after = (.Err (),objects)
      | some n => ∃ padding : Std.U32, padding.val = n ∧ after.1 = .Ok padding ∧
          after.2.val = objects.val.map fun o =>
            if n ≠ 0 ∧ (marked o ∨ pe.native_msvc ∧ machine.val = 0x8664) then {o with hotpatch_padding := padding} else o := by
  have asked := requests pe machine
  have all : all_hot_patchable pe machine = ok (decide (pe.native_msvc = true ∧ machine.val = 0x8664)) := by
    have amd : machine = bald_coff_types.IMAGE_FILE_MACHINE_AMD64 ↔ machine.val = 0x8664 := by
      unfold bald_coff_types.IMAGE_FILE_MACHINE_AMD64; scalar_tac
    unfold all_hot_patchable
    cases pe.native_msvc <;> simp [amd]
  unfold function_padding
  cases r : requested pe.function_pad_min (hotpatch pe) machine.val with
  | none =>
    rw [r] at asked
    exact ⟨(.Err (),objects),by simp [asked,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame],rfl⟩
  | some n =>
    rw [r] at asked
    obtain ⟨padding,rfl,run⟩ := asked
    by_cases zero : padding = 0#u32
    · subst zero
      exact ⟨(.Ok 0#u32,objects),by simp [run,core.result.Result.Insts.CoreOpsTry.branch],0#u32,rfl,rfl,by simp⟩
    · obtain ⟨after,pad,is⟩ := pads objects padding (decide (pe.native_msvc = true ∧ machine.val = 0x8664))
      have pad : pad_objects objects padding (pe.native_msvc && decide (machine.val = 0x8664)) = ok after := by
        rw [← pad]; congr 1
      have nz : padding.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
      refine ⟨(.Ok padding,after),?_,padding,rfl,rfl,?_⟩
      · simp [run,core.result.Result.Insts.CoreOpsTry.branch,nz,all,pad]
      · rw [is]
        apply List.map_congr_left
        intro o _
        simp [nz,or_comm]

#print axioms padding_exact
end PeFunctionPadding
