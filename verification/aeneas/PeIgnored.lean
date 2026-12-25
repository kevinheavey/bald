import ArgsPeCompat
import LiteralText

/-! Which options of link.exe lld-link takes and ignores, bare or with a joined value. -/
open Aeneas Aeneas.Std Result bald_args_pe_compat
namespace PeIgnored
variable {σ : Type} [Foreign σ]

def bare : List Str := [toStr "ignoreidl",toStr "ltcg",toStr "assemblydebug",toStr "throwingnew",toStr "editandcontinue",
  toStr "fastfail",toStr "kernel",toStr "pdbcompress",toStr "emitpogophaseinfo",toStr "nocoffgrpinfo",toStr "noexp",
  toStr "novcfeature",toStr "clrunmanagedcodecheck",toStr "noassembly"]

def joined : List Str := [toStr "errorreport",toStr "idlout",toStr "ilk",toStr "ltcg",toStr "assemblydebug",toStr "maxilksize",
  toStr "tlbid",toStr "tlbout",toStr "guardsym",toStr "clrthreadattribute",toStr "clrimagetype",toStr "clrsupportlasterror",
  toStr "clrunmanagedcodecheck",toStr "assemblyresource",toStr "assemblylinkresource",toStr "assemblymodule",
  toStr "keyfile",toStr "keycontainer"]

/-- An empty value is still a value. `/winmd` is ignored only if it asks for no file, with `no` in any case. -/
def expected (word : Str) : Option Str → Bool
  | none => word ∈ bare
  | some v => word ∈ joined ∨ word = toStr "winmd" ∧
      (Slice.val v).map core.str.lowerAscii = (Slice.val (toStr "no")).map core.str.lowerAscii

theorem ignored_exact (word : Str) (value : Option Str) : ignored word value = ok (expected word value) := by
  have pick (p : Prop) [Decidable p] (b : Bool) : (if decide p = true then ok true else ok b : Result Bool) = ok (decide p || b) := by
    by_cases h : p <;> simp [h]
  cases value with
  | none =>
    unfold ignored expected bare
    simp only [core.str.traits.PartialEqStr.eq,bind_ok,pick,List.mem_cons,List.not_mem_nil,Bool.decide_or,decide_false]
  | some v =>
    unfold ignored expected joined
    simp only [core.str.traits.PartialEqStr.eq,bind_ok,pick,List.mem_cons,List.not_mem_nil,Bool.decide_or,Bool.decide_and,decide_false,
      core.str.Str.eq_ignore_ascii_case]
    by_cases h : word = toStr "winmd"
    · subst h
      simp [LiteralText.toStr_inj]
    · simp [h]

#print axioms ignored_exact
end PeIgnored
