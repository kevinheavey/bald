import CliSchema
import CliSlotRefines
import CliByteBoundary

/-! The two extra COFF vocabularies have different precedence. CLR,
WINMD and profile options bypass the option table. The two IFC names are considered
only after the table declines. Split at the first colon and compare
only ASCII letters without case. -/
open Aeneas Aeneas.Std Result CliText CliNumeric
open CliSlot (Key foldCase eqFold introduced introducer)
namespace CliWidths.Check
open bald_driver_option_bounds (link_exe_option)

attribute [local implicit_reducible] Str
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

def fields (xs : Key) : Key × Key := (partition 58#u8 xs).getD (xs, [])

private theorem splitFields (w : Str) :
    ∃ p, core.str.Str.split_once core.str.pattern.PatternChar w ':' = ok p ∧
      fields (bytes w) = ((p.getD (w, toStr "")).map bytes bytes) := by
  obtain ⟨p, read, parts⟩ := CliText.split w ':' 58#u8 (by decide +kernel)
  refine ⟨p, read, ?_⟩
  rw [fields, ← parts]
  cases p with
  | none =>
    have empty : bytes (toStr "") = [] := by decide +kernel
    simp [empty]
  | some v => rfl

def foldedEq (xs : Key) (key : Str) := decide (foldCase xs = foldCase (bytes key))

def linkExeOption (parts : Key × Key) :=
  let (key,value) := parts
  foldedEq key (toStr "clrthreadattribute") || foldedEq key (toStr "clrimagetype") ||
    foldedEq key (toStr "clrsupportlasterror") || foldedEq key (toStr "clrunmanagedcodecheck") ||
    foldedEq key (toStr "noassembly") || foldedEq key (toStr "assemblyresource") ||
    foldedEq key (toStr "assemblylinkresource") || foldedEq key (toStr "assemblymodule") ||
    foldedEq key (toStr "keyfile") || foldedEq key (toStr "keycontainer") ||
    foldedEq key (toStr "genprofile") || foldedEq key (toStr "fastgenprofile") ||
    foldedEq key (toStr "useprofile") || foldedEq key (toStr "pgd") ||
    foldedEq key (toStr "winmd") && foldedEq value (toStr "no")

def compatibility : Key → Bool
  | [] => false
  | b :: rest => decide (b.val < 128) && linkExeOption (fields rest)

private theorem pick (p : Prop) [Decidable p] (b : Bool) : (if p then ok true else ok b : Result Bool) = ok (decide p || b) := by
  by_cases h : p <;> simp [h]

private theorem both (p : Prop) [Decidable p] (b : Bool) : (if p then ok b else ok false : Result Bool) = ok (decide p && b) := by
  by_cases h : p <;> simp [h]

theorem link (w : Str) (h : AsciiEdges w) :
    link_exe_option w = ok (compatibility (bytes w)) := by
  match hw : Slice.val w with
  | [] => simp [link_exe_option, core.str.Str.as_bytes, compatibility, bytes, hw]
  | a :: xs =>
    simp [link_exe_option, core.str.Str.as_bytes, Slice.index_usize, bytes, hw,
      compatibility, UScalar.le_equiv]
    by_cases ascii : a.val < 128
    · have cut := h 0 a (by simp [hw]) ascii
      have small : a.val ≤ 127 := by omega
      obtain ⟨p, read, parts⟩ := splitFields (Slice.drop w 1#usize)
      simp only [bytes, Slice.getElem!_val_drop, hw, show (1#usize).val = 1 by rfl, List.drop_succ_cons,
        List.drop_zero] at parts
      simp [core.str.Str.split_at, cut, ascii, small, read, parts]
      rcases p with _ | ⟨n, x⟩ <;>
        simp only [core.option.Option.unwrap_or, lift, bind_ok, eqFold, linkExeOption,
          Option.getD, Prod.map, foldedEq, uncurry, both, pick, decide_eq_true_eq, Bool.or_assoc]
    · have big : ¬ a.val ≤ 127 := by omega
      simp [ascii, big]

deriving instance DecidableEq for Driver

theorem eqDriver (a b : Driver) :
    Driver.Insts.CoreCmpPartialEqDriver.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [Driver.Insts.CoreCmpPartialEqDriver.eq, Discriminant.read_discriminant,
    Driver.read_discriminant]

theorem neDriver (a b : Driver) :
    core.cmp.PartialEq.ne.trait_default Driver.Insts.CoreCmpPartialEqDriver a b =
      ok (decide (a ≠ b)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, eqDriver]

def plain : Option Matched := some ⟨false⟩

def ifc (xs : Key) :=
  let key := (fields xs).1
  foldedEq key (toStr "ifcmap") || foldedEq key (toStr "ifcdebugrecords")

private instance (xs : Key) : Decidable (introduced xs) := by unfold introduced; infer_instance

def fallback (d : Driver) (xs : Key) : Option Matched :=
  if d = .Coff ∧ introduced xs ∧ ifc xs.tail then plain else none

theorem lastChance (d : Driver) (w : Str) :
    validate.closure.Insts.CoreOpsFunctionFnOnceTupleOptionMatched.call_once (d,w) () =
      ok (fallback d (bytes w)) := by
  obtain ⟨yes,no⟩ := introducer w
  by_cases de : d = .Coff
  · subst d
    by_cases intro : introduced (bytes w)
    · obtain ⟨v, read, spec⟩ := yes intro
      obtain ⟨p, parts, pair⟩ := splitFields v
      simp [validate.closure.Insts.CoreOpsFunctionFnOnceTupleOptionMatched.call_once,
        neDriver, read, core.option.Try.branch, fallback, intro, ← spec, ifc, pair, parts]
      rcases p with _ | ⟨n, x⟩ <;>
        simp [core.option.Option.unwrap_or, foldedEq, eqFold, plain, Aeneas.Std.lift, uncurry] <;>
        split_ifs <;> simp_all
    · simp [validate.closure.Insts.CoreOpsFunctionFnOnceTupleOptionMatched.call_once,
        neDriver, fallback, intro, no intro, core.option.Try.branch, core.option.FromResidual.from_residual]
  · simp [validate.closure.Insts.CoreOpsFunctionFnOnceTupleOptionMatched.call_once,
      neDriver, fallback, de]

end CliWidths.Check
