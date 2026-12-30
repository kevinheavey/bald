import WasmSteps

/-! The names that a command asks for after its inputs, as Bald numbers them and as the replay needs them. -/
open Aeneas Aeneas.Std Result bald_wasm_archive_rounds bald_wasm_archive_rounds.bald_wasm_names
open WasmNamed (Made Spells)
open WasmChosen (Spelled)
namespace WasmAskedFor
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The number of a name, if a file mentions it. -/
def Numbered (n : names.Names) (o : Option Nat) (z : Str) : Prop := match o with
  | some i => Spells n i z
  | none => ∀ i, ¬Spells n i z

/-- These numbers are those that the names `zs` have, in their order. -/
def Asked (n : names.Names) (zs : List Str) (ids : List Nat) : Prop := ∃ os, List.Forall₂ (Numbered n) os zs ∧ ids = os.filterMap id

theorem Asked.append {n : names.Names} {a b : List Str} {is js : List Nat} (h : Asked n a is) (k : Asked n b js) : Asked n (a++b) (is++js) := by
  obtain ⟨os,x,rfl⟩ := h
  obtain ⟨ps,y,rfl⟩ := k
  exact ⟨os++ps,List.rel_append x y,by rw [List.filterMap_append]⟩

/-- **So these are the names that the proofs of the order ask about** (`named` in `WasmGiven.given_right`). -/
theorem needs_right {n : names.Names} (made : Made n) {zs : List Str} {ids : List Nat} {names : List String} (asked : Asked n zs ids) (spelled : List.Forall₂ Spelled zs names) :
    ∃ needs : List (Option Nat × String), needs.map (·.2) = names ∧ ids = needs.filterMap (·.1) ∧ ∀ x ∈ needs, match x.1 with
      | some id => ∃ z, Spells n id z ∧ Spelled z x.2
      | none => ∀ id < n.values.val.length, ∃ z y, Spells n id z ∧ Spelled z y ∧ y ≠ x.2 := by
  obtain ⟨os,numbers,rfl⟩ := asked
  induction numbers generalizing names with
  | nil => cases spelled; exact ⟨[],rfl,rfl,by simp⟩
  | @cons o z os zs one _ ih =>
    cases spelled with
    | @cons _ y _ names s rest =>
      obtain ⟨needs,a,b,c⟩ := ih rest
      refine ⟨(o,y)::needs,by simp [a],by cases o <;> simpa using b,fun x m => ?_⟩
      rcases List.mem_cons.mp m with rfl | m
      · cases o with
        | some i => exact ⟨z,one,s⟩
        | none =>
          intro id lt
          obtain ⟨w,h⟩ := made.read id lt
          have own : Spelled w (CoreLink.ofLetters (w.val.map (·.val))) := rfl
          refine ⟨w,_,h,own,fun e => ?_⟩
          have e : CoreLink.ofLetters (w.val.map (·.val)) = y := e
          have : w = z := Spelled.bytes (e ▸ own) s
          exact one id (this ▸ h)
      · exact c x m

end WasmAskedFor
