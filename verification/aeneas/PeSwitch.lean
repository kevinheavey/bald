import ArgsPeValues
import CliText
import LiteralText

/-! lld-link's `/NAME[:YES|:NO]` switches: each replaces one choice and keeps the others. -/
open Aeneas Aeneas.Std Result bald_args_pe_values
namespace PeSwitch
set_option linter.unusedSimpArgs false

abbrev Pe := bald_args_pe.PeArgs

/-- The settings that a switch replaces, by its name in lower case. -/
def table (pe : Pe) (on : Bool) : List (Str × Pe) :=
  [(toStr "largeaddressaware",{pe with large_address_aware := some on}),(toStr "cetcompat",{pe with cet_compat := on}),
   (toStr "fixed",{pe with fixed := on}),(toStr "safeseh",{pe with safe_seh := some on}),
   (toStr "nxcompat",{pe with header := {pe.header with nx_compat := on}}),(toStr "dynamicbase",{pe with dynamic_base := some on})]

/-- A bare name and `YES` turn the switch on and `NO` off, in any case. -/
def choice : Option Str → Option Bool
  | none => some true
  | some v =>
    if (Slice.val v).map core.str.lowerAscii = (Slice.val (toStr "yes")).map (·.val) then some true
    else if (Slice.val v).map core.str.lowerAscii = (Slice.val (toStr "no")).map (·.val) then some false else none

private theorem boolean_on (value : Option Str) (on : Bool) (chosen : choice value = some on) : boolean value = ok (.Ok on) := by
  have word (v : Str) (t : String) (ht) (valid) (h) := LiteralText.lowered v t ht valid h
  have run (v : Str) (h : (Slice.val v).map core.str.lowerAscii = (Slice.val (toStr "yes")).map (·.val)) : boolean (some v) = ok (.Ok true) := by
    obtain ⟨s,a,b⟩ := word v "yes" _ (by decide +kernel) h
    have a : alloc.str.Str.to_ascii_lowercase v = ok s := a
    have b : alloc.string.String.as_str s = ok (toStr "yes") := b
    simp [boolean,core.option.Option.unwrap_or,lift,a,b]
  cases value with
  | none =>
    obtain rfl : true = on := by simpa [choice] using chosen
    exact run (toStr "yes") (by decide +kernel)
  | some v =>
    simp only [choice] at chosen
    split at chosen
    · rename_i h
      obtain rfl : true = on := by simpa using chosen
      exact run v h
    · split at chosen
      · rename_i h
        obtain rfl : false = on := by simpa using chosen
        obtain ⟨s,a,b⟩ := word v "no" (by rw [U32.max_eq]; decide +kernel) (by decide +kernel) h
        have a : alloc.str.Str.to_ascii_lowercase v = ok s := a
        have b : alloc.string.String.as_str s = ok (toStr "no") := b
        simp [boolean,core.option.Option.unwrap_or,lift,a,b,LiteralText.toStr_inj]
      · contradiction

theorem switch_exact (pe : Pe) (on : Bool) (word : Str) (value : Option Str) (after : Pe)
    (h : (word,after) ∈ table pe on) (chosen : choice value = some on) : switch word value pe = ok (.Ok true,after) := by
  have on_ := boolean_on value on chosen
  simp only [table,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> unfold switch <;>
    simp [LiteralText.toStr_inj,on_,core.result.Result.Insts.CoreOpsTry.branch]

/-- Another name is left to other options, and a refused value changes nothing. -/
theorem switch_keeps (pe : Pe) (word : Str) (value : Option Str) (r : core.result.Result Bool anyhow.Error) (after : Pe)
    (run : switch word value pe = ok (r,after)) (no : r ≠ .Ok true) : after = pe := by
  unfold switch at run
  simp only [core.str.traits.PartialEqStr.eq,bind_ok,bind_tc_ok] at run
  cases b : boolean value with
  | ret r =>
    cases r <;> simp only [b,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok] at run <;>
      split_ifs at run <;>
      simp_all [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame]
  | vis e k => simp only [b] at run; split_ifs at run <;> simp_all
  | div => simp only [b] at run; split_ifs at run <;> simp_all

/-- `/fixed:No` -/
theorem switch_example (pe : Pe) : switch (toStr "fixed") (some (toStr "No")) pe = ok (.Ok true,{pe with fixed := false}) :=
  switch_exact pe false _ _ _ (by simp [table]) (by decide +kernel)

/-- `/driver` is another option. -/
theorem keeps_example (pe : Pe) : ∃ r after, switch (toStr "driver") none pe = ok (r,after) ∧ after = pe := by
  have run : switch (toStr "driver") none pe = ok (.Ok false,pe) := by unfold switch; simp [LiteralText.toStr_inj]
  exact ⟨_,_,run,switch_keeps pe _ _ _ _ run (by simp)⟩

#print axioms switch_exact
#print axioms switch_keeps
#print axioms switch_example
#print axioms keeps_example
end PeSwitch
