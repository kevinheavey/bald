import ArgsPeGnu
import LiteralText

/-! GNU ld's switches for the PE header. Relocations, a dynamic base and high-entropy addresses each need the one
before: asking for one brings what it needs, and refusing one takes away what needs it. -/
open Aeneas Aeneas.Std Result bald_args_pe_gnu
namespace PeHeaderSwitch
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {σ : Type} [Foreign σ]
abbrev Pe := bald_args_pe.PeArgs

/-- The chain of requests, the first of which needs nothing. -/
inductive Request where
  | relocations | dynamicBase | highEntropy
deriving DecidableEq

def Request.rank : Request → Nat
  | .relocations => 0 | .dynamicBase => 1 | .highEntropy => 2

/-- GNU ld spells a refusal in two ways, except that of the relocations. -/
def Request.spellings : Request → Bool → List Str
  | .relocations, true => [toStr "--enable-reloc-section"]
  | .relocations, false => [toStr "--disable-reloc-section"]
  | .dynamicBase, true => [toStr "--dynamicbase"]
  | .dynamicBase, false => [toStr "--disable-dynamicbase",toStr "--no-dynamicbase"]
  | .highEntropy, true => [toStr "--high-entropy-va"]
  | .highEntropy, false => [toStr "--disable-high-entropy-va",toStr "--no-high-entropy-va"]

/-- A request decides itself and what it needs. A refusal decides itself and what needs it. -/
def Request.decides (r : Request) (on : Bool) (other : Request) : Bool :=
  if on then other.rank ≤ r.rank else r.rank ≤ other.rank

def Request.apply (r : Request) (on : Bool) (pe : Pe) : Pe :=
  {pe with
    fixed := if r.decides on .relocations then !on else pe.fixed
    dynamic_base := if r.decides on .dynamicBase then some on else pe.dynamic_base
    header := {pe.header with high_entropy_va := if r.decides on .highEntropy then on else pe.header.high_entropy_va}}

/-- A switch of the chain changes the settings that it decides and nothing else. -/
theorem chain_exact (pe : Pe) (r : Request) (on : Bool) (arg : Str) (h : arg ∈ r.spellings on) :
    header_switch arg pe = ok (true,r.apply on pe) := by
  cases r <;> cases on <;> simp only [Request.spellings,List.mem_cons,List.not_mem_nil,or_false] at h <;>
    (try rcases h with h | h) <;> (try subst h) <;> unfold header_switch <;>
    simp [LiteralText.toStr_inj,header_switch.closure.Insts.CoreOpsFunctionFnTupleMut2PeArgsTuple.call,Request.apply,Request.decides,Request.rank]

/-- The switches that decide one bit each, with the bit that a bare name means. -/
def single (pe : Pe) (on : Bool) : List (List Str × Pe) :=
  let spelled (yes : Str) (no : List Str) := if on then [yes] else no
  [(spelled (toStr "--nxcompat") [toStr "--disable-nxcompat",toStr "--no-nxcompat"],{pe with header := {pe.header with nx_compat := on}}),
   (spelled (toStr "--tsaware") [toStr "--disable-tsaware"],{pe with terminal_server_aware := some on}),
   (spelled (toStr "--no-seh") [toStr "--disable-no-seh"],{pe with no_seh := on}),
   (spelled (toStr "--no-isolation") [toStr "--disable-no-isolation"],{pe with header := {pe.header with allow_isolation := !on}}),
   (spelled (toStr "--no-bind") [toStr "--disable-no-bind"],{pe with header := {pe.header with allow_bind := !on}}),
   (spelled (toStr "--wdmdriver") [toStr "--disable-wdmdriver"],{pe with driver_wdm := on}),
   (spelled (toStr "--forceinteg") [toStr "--disable-forceinteg"],{pe with header := {pe.header with integrity_check := on}})]

/-- Every other switch replaces its own choice and keeps all the rest. -/
theorem single_exact (pe : Pe) (on : Bool) (arg : Str) (after : Pe)
    (h : ∃ row ∈ single pe on, arg ∈ row.1 ∧ row.2 = after) : header_switch arg pe = ok (true,after) := by
  obtain ⟨row,h,member,rfl⟩ := h
  cases on <;> simp only [single,List.mem_cons,List.not_mem_nil,or_false,ite_true,Bool.false_eq_true,ite_false] at h <;>
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member <;>
    (try rcases member with member | member) <;> (try subst member) <;> unfold header_switch <;>
    simp [LiteralText.toStr_inj]

theorem chain_example (pe : Pe) : header_switch (toStr "--no-dynamicbase") pe = ok (true,Request.dynamicBase.apply false pe) :=
  chain_exact pe .dynamicBase false _ (by simp [Request.spellings])

theorem single_example (pe : Pe) : header_switch (toStr "--no-seh") pe = ok (true,{pe with no_seh := true}) :=
  single_exact pe true _ _ ⟨([toStr "--no-seh"],{pe with no_seh := true}),by simp [single],by simp,rfl⟩

#print axioms chain_exact
#print axioms single_exact
#print axioms chain_example
#print axioms single_example
end PeHeaderSwitch
