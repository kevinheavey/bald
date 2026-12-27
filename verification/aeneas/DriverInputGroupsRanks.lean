import InputRanks
import DriverGnuDomain
import DriverInputSchedulerDrain

/-! open_groups calls scan_ranks(inputs, after.unwrap_or(0)). Here after
is None. The 64-occurrence bound belongs to the raw invocation, before
parsing, binding or even deciding whether any worker returns Ok. -/
namespace LinkReference.Equivalence.DriverProductionRoot.Groups
open DirectInputOrder (Index)
open Aeneas Aeneas.Std Result bald_input_rank
open DriverGnuDomain

variable {disk : CoreLink.Files} {paths : List String} {strip : Bool}

theorem limit (raw : Domain disk (argv strip paths)) :
    paths ≠ [] ∧ paths.length ≤ 64 ∧ ∀ p ∈ paths, Direct disk p := by
  obtain ⟨s,ps,same,h⟩ := raw
  have eq : paths = ps := by
    cases strip <;> cases s <;> simp [argv] at same <;> exact same
  exact eq.symm ▸ h

variable {σ : Type} [Foreign σ]
abbrev InputsOf (σ : Type) [Foreign σ] := Slice (bald_args_common.Input (σ := σ))

theorem ranks (raw : Domain disk (argv strip paths)) (xs : InputsOf σ)
    (len : xs.val.length = paths.length)
    (plain : ∀ a ∈ xs.val, a.group = 0#u32) :
    ∃ v, scan_ranks xs 0#u32 = ok v ∧ v.val.length = paths.length ∧
      ∀ i : Index paths, ∃ r : Std.U32, v.val[i.val]? = some r ∧
        r.val = 1024 * (i.val + 1) ∧ r.val ≤ 65536 := by
  have few := (limit raw).2.1
  have room : (0#u32).val + 1024 * xs.length ≤ Std.U32.max := by
    simp [Slice.length,U32.max_eq]
    omega
  obtain ⟨v,call,size,atRank⟩ := InputRanks.scan_ranks_count xs 0#u32 room
  refine ⟨v,call,size.trans len,fun i => ?_⟩
  have lt : i.val < v.val.length := by rw [size,len]; exact i.isLt
  have all : (List.range (i.val + 1)).countP (InputRanks.starts (xs.val.map (·.group))) =
      (List.range (i.val + 1)).length := by
    apply List.countP_eq_length.mpr
    intro j mem
    have small := List.mem_range.mp mem
    have bound : j < xs.val.length := by omega
    have g := plain xs.val[j] (List.getElem_mem bound)
    simp [InputRanks.starts,List.getElem?_map,bound,g]
  have value := atRank i.val lt
  rw [all,List.length_range] at value
  have exactRank : v.val[i.val].val = 1024 * (i.val + 1) := by simpa using value
  exact ⟨_,List.getElem?_eq_getElem lt,exactRank,by omega⟩

#print axioms limit
#print axioms ranks
end LinkReference.Equivalence.DriverProductionRoot.Groups
