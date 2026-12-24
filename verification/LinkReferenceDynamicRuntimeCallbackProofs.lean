import LinkReferenceDynamicRuntimeAbiProofs
import LinkReferenceDynamicRuntimeTemplate
import LinkReferenceDynamicRuntimeAbi
import LinkReferenceDynamicRuntimeCallbacks
import LinkReferenceDynamicTlsRuntimeProofs
import LinkReferenceCfaRows
import LinkReferenceDynamicCompareUnwind
import LinkReferenceCfaProofs
import LinkReferenceDynamicRuntimeSharedSites
import LinkReferenceDynamicSource
import LinkReferenceDynamicCatchCompare
import LinkReferenceDynamicSourceProofs
import LinkReferenceDynamicSearch
import LinkReferenceDynamicRustPersonality

/-! The loader visits preinit and init in increasing order and fini
in decreasing order. After removing the recognized startup entry, all
application slots have the same logical targets in both loaded files. -/
namespace LinkReference.Dynamic.RuntimeCompare.Startup
open Relr.Elf
open Relr.Store (File)
open Relr.Dynamic.Runtime (Call Record)
open LinkArrays (Family)

variable {b : ByteArray} {ref : Bool} {bias i j : Nat} {resolve : Import → Nat} {lookup : Export → Nat}

theorem ordered (gap : Option Nat) (before : i < j) : offset gap i < offset gap j := by
  cases gap with
  | none => exact before
  | some n => simp only [offset]; split <;> split <;> omega

theorem complete {n : Nat} {gap : Option Nat} (fits : ∀ g ∈ gap, g ≤ n)
    (index : j < n + gap.toList.length) :
    gap = some j ∨ ∃ i < n, offset gap i = j := by
  cases gap with
  | none => exact Or.inr ⟨j,by simpa using index,rfl⟩
  | some g =>
    simp only [Option.mem_def,Option.some.injEq,Option.toList_some,List.length_cons,
      List.length_nil] at index fits
    have := fits g rfl
    by_cases h : g = j
    · exact Or.inl (congrArg some h)
    right
    by_cases lt : j < g
    · exact ⟨j,by omega,by simp [offset,lt]⟩
    · exact ⟨j-1,by omega,by simp only [offset]; split <;> omega⟩

def visit (k : Family) (n i : Nat) := if k = .fini then n-1-i else i

theorem direction (k : Family) {n : Nat} (gap : Option Nat) (before : i < j) (last : j < n) :
    if k = .fini then offset gap (visit k n j) < offset gap (visit k n i)
    else offset gap (visit k n i) < offset gap (visit k n j) := by
  split <;> rename_i h <;> apply ordered <;> simp only [visit,h,↓reduceIte] <;> omega

end LinkReference.Dynamic.RuntimeCompare.Startup
