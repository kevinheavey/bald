import WasmText

/-! The unresolved request may be an alias of an earlier *selected*
name. Strip one complete prefix. Retain every remaining byte, even
when the suffix starts with another alias or is empty. -/
open Aeneas Aeneas.Std Result Wasm.Text
namespace Wasm.Wrap

def real := bytes (toStr "__real_")
def wrapper := bytes (toStr "__wrap_")
def marked (s : List Std.U8) := real.isPrefixOf s || wrapper.isPrefixOf s
def target (s : List Std.U8) : Option (List Std.U8) :=
  if marked s then some (s.drop 7) else none

theorem realLength : real.length = 7 := by decide +kernel
theorem wrapLength : wrapper.length = 7 := by decide +kernel

theorem complete (s t : List Std.U8) :
    target s = some t ↔ s = real ++ t ∨ s = wrapper ++ t := by
  constructor
  · simp only [target,marked,Bool.or_eq_true,List.isPrefixOf_iff_prefix]
    split
    next h =>
      rintro h'
      cases Option.some.inj h'
      rcases h with ⟨tail,rfl⟩ | ⟨tail,rfl⟩
      · left; rw [← realLength,List.drop_left]
      · right; rw [← wrapLength,List.drop_left]
    · simp
  · rintro (rfl|rfl)
    · simp [target,marked,List.isPrefixOf_iff_prefix,← realLength]
    · simp [target,marked,List.isPrefixOf_iff_prefix,← wrapLength]

def hit (prior : List String) (key : List Std.U8) :=
  prior.any fun sym => decide (owned sym = key)

def supported (prior : List String) (request : String) :=
  (target (owned request)).any (hit prior)

theorem support (prior : List String) (request : String) :
    supported prior request = true ↔ ∃ old ∈ prior,
      owned request = real ++ owned old ∨ owned request = wrapper ++ owned old := by
  simp only [supported,Option.any_eq_true,hit,List.any_eq_true,decide_eq_true_eq,← complete]
  constructor
  · rintro ⟨t,eq,old,h,rfl⟩
    exact ⟨old,h,eq⟩
  · rintro ⟨old,h,eq⟩
    exact ⟨_,eq,old,h,rfl⟩

def consider (prior : List String) (request : String) (present : Bool) :=
  if present || supported prior request then prior ++ [request] else prior

#print axioms complete
#print axioms support
end Wasm.Wrap
