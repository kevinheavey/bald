import ArgsPe
import CliText
import LiteralText

/-! GNU PE options that only one of the two x86 emulations has. -/
open Aeneas Aeneas.Std Result bald_args_pe
open CliText
namespace PeEmulation
set_option linter.unusedSimpArgs false

/-- The options that `i386pe` refuses, and those that `i386pep` refuses. -/
def onlyPep : List Str := [toStr "--high-entropy-va",toStr "--disable-high-entropy-va",toStr "--no-high-entropy-va",
  toStr "--enable-extra-pep-debug"]
def onlyPe : List Str := [toStr "--large-address-aware",toStr "--disable-large-address-aware",toStr "--enable-extra-pe-debug"]

/-- Whether the emulation refuses an option. The start of the automatic image base is for `i386pe` alone. -/
def refuses (i386 : Bool) (option : Str) : Bool :=
  if i386 then option ∈ onlyPep else option ∈ onlyPe ∨ bytes (toStr "--enable-auto-image-base=") <+: bytes option

/-- The refusals of one option: no option is refused by both emulations. -/
private theorem step (o : EmulationOptions) (option spelling : Str) (i386 : Option Bool) :
    EmulationOptions.check_or_record o option spelling i386 =
      if refuses true option then
        match i386 with
        | none => ok (.Ok (),{o with invalid_on_i386 := some (o.invalid_on_i386.getD spelling)})
        | some i => ok (if i then .Err spelling else .Ok (),o)
      else if refuses false option then
        match i386 with
        | none => ok (.Ok (),{o with invalid_on_pep := some (o.invalid_on_pep.getD spelling)})
        | some i => ok (if i then .Ok () else .Err spelling,o)
      else ok (.Ok (),o) := by
  have insert (x : Option Str) : core.option.Option.get_or_insert_with
      EmulationOptions.check_or_record.closure.Insts.CoreOpsFunctionFnOnceTupleBoxStr x spelling = ok (x.getD spelling,some) := by
    cases x <;> simp [core.option.Option.get_or_insert_with,
      EmulationOptions.check_or_record.closure.Insts.CoreOpsFunctionFnOnceTupleBoxStr,
      EmulationOptions.check_or_record.closure.Insts.CoreOpsFunctionFnOnceTupleBoxStr.call_once,
      core.convert.IntoFrom.into,alloc.boxed.FromStr.from]
  have start : core.str.Str.starts_with core.str.pattern.PatternStr option (toStr "--enable-auto-image-base=") =
      ok (decide (bytes (toStr "--enable-auto-image-base=") <+: bytes option)) := by
    rw [starts]; congr 1; rw [Bool.eq_iff_iff,List.isPrefixOf_iff_prefix,decide_eq_true_iff]
  unfold EmulationOptions.check_or_record
  simp only [insert,start,core.str.traits.PartialEqStr.eq,bind_ok,decide_eq_true_eq]
  simp only [refuses,onlyPep,onlyPe,List.mem_cons,List.not_mem_nil,or_false,ite_true,Bool.false_eq_true,ite_false,Bool.decide_or,Bool.or_eq_true,decide_eq_true_eq]
  split_ifs <;> simp_all <;> rcases i386 with _ | _ | _ <;> rfl

/-- No option is refused by both. -/
private theorem exclusive {option : Str} (h : refuses true option = true) : refuses false option = false := by
  simp only [refuses,onlyPep,List.mem_cons,List.not_mem_nil,or_false,ite_true,decide_eq_true_eq] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

/-- With a known emulation an option is refused at once, under the spelling of the command line. -/
theorem known_exact (o : EmulationOptions) (option spelling : Str) (i386 : Bool) :
    EmulationOptions.check_or_record o option spelling (some i386) =
      ok (if refuses i386 option then .Err spelling else .Ok (),o) := by
  rw [step]
  by_cases a : refuses true option <;> by_cases b : refuses false option
  · exact absurd b (by simp [exclusive a])
  all_goals cases i386 <;> simp [a,b]

/-- Options as they are canonically named, each with its own spelling. -/
def record (o : EmulationOptions) (option : Str × Str) : Result EmulationOptions := do
  let (r,o) ← EmulationOptions.check_or_record o option.1 option.2 none
  match r with
  | .Ok _ => ok o
  | .Err _ => fail .panic

/-- Once the inputs show the machine, the first option that its emulation refuses is the one reported. -/
theorem first_refused (options : List (Str × Str)) (i386 : Bool) :
    ∃ o, options.foldlM record ⟨none,none⟩ = ok o ∧
      EmulationOptions.invalid_for o i386 = ok ((options.find? fun x => refuses i386 x.1).map (·.2)) := by
  suffices all : ∀ o : EmulationOptions, options.foldlM record o = ok
      ⟨o.invalid_on_i386.or ((options.find? fun x => refuses true x.1).map (·.2)),
        o.invalid_on_pep.or ((options.find? fun x => refuses false x.1).map (·.2))⟩ by
    refine ⟨_,all ⟨none,none⟩,?_⟩
    have deref (x : Option Str) : core.option.Option.as_deref (core.ops.deref.DerefBoxInst Str) x = ok x := by
      cases x <;> simp [core.option.Option.as_deref,core.ops.deref.DerefBoxInst,alloc.boxed.Box.deref]
    cases i386 <;> simp [EmulationOptions.invalid_for,deref]
  induction options with
  | nil => intro o; simp [pure]
  | cons x xs ih =>
    rintro ⟨p,q⟩
    rw [List.foldlM_cons,record,step]
    by_cases a : refuses true x.1 <;> by_cases b : refuses false x.1
    · exact absurd b (by simp [exclusive a])
    all_goals
      simp only [a,b,ite_true,Bool.false_eq_true,ite_false,bind_tc_ok,ih,List.find?_cons]
      cases p <;> cases q <;> simp

#print axioms known_exact
#print axioms first_refused
end PeEmulation
