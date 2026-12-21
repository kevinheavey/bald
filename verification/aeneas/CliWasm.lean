import CliWasmPossible
import CliDarwinHeads

/-! Group the same input under native and WebAssembly syntax. A selector
needs a native group containing its operand, if any, and must be a head
in the WebAssembly grouping at that same original position. -/
open Aeneas Aeneas.Std CliGroups
namespace CliWasm

def groups (start : Nat) : List Group → List (Nat × Group)
  | [] => []
  | g :: gs => (start,g) :: groups (start + 1 + g.values.length) gs

def qualifies (word : String → Str) (g : Group) :=
  marker (word g.head) (g.values.head?.map word)

def joint (word : String → Str) (positions : List Nat) (i : Nat) (gs : List Group) : Bool :=
  (groups i gs).any fun (k,g) => qualifies word g && decide (k ∈ positions)

def detect (word : String → Str) (native : Arity) (ws : List String) :=
  joint word (cuts 0 (split (arity word) ws).options) 0 (split native ws).options

private theorem indexed {k : Nat} {g : Group} {i : Nat} {gs : List Group}
    (h : (k,g) ∈ groups i gs) : (k,g.head) ∈ CliDarwin.indexed i gs := by
  induction gs generalizing i with
  | nil => simp [groups] at h
  | cons x xs ih =>
    simp only [groups, List.mem_cons] at h
    rw [CliDarwin.indexed]
    rcases h with h | h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact .head _
    · exact .tail _ (ih h)

theorem visible (word : String → Str) (native : Arity) (ws : List String) :
    detect word native ws = true ↔
      ∃ k g, (k,g) ∈ groups 0 (split native ws).options ∧
        (k,g.head) ∈ CliDarwin.indexed 0 (split (arity word) ws).options ∧
        qualifies word g = true := by
  simp only [detect, joint, List.any_eq_true, Prod.exists, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨k,g,mem,hit,cut⟩
    obtain ⟨_,rest⟩ := (CliDarwin.atCut _ _ _ _ _).mp (indexed mem)
    exact ⟨k,g,mem,(CliDarwin.atCut _ _ _ _ _).mpr ⟨cut,rest⟩,hit⟩
  · rintro ⟨k,g,mem,shown,hit⟩
    exact ⟨k,g,mem,hit,((CliDarwin.atCut _ _ _ _ _).mp shown).1⟩

theorem absent (word : String → Str) (positions : List Nat) (native : Arity)
    (ws : List String) (miss : raw (ws.map word) = false) (start : Nat) :
    joint word positions start (split native ws).options = false := by
  induction ws using split.induct native generalizing start with
  | case1 => rw [split]; rfl
  | case2 xs => rw [CliGroups.stop]; rfl
  | case3 x xs head n ih =>
    simp only [List.map_cons, raw, Bool.or_eq_false_iff] at miss
    have off := noPrefix (word x) (xs.map word) miss.1 n
    have rest := noSuffix (xs.map word) miss.2 n
    rw [← List.map_drop] at rest
    rw [← List.map_take, List.head?_map] at off
    dsimp only [n] at off
    rw [split, ite_eq_right head]
    simp [joint, groups, qualifies, off]
    simpa [joint, qualifies, n] using ih rest (start + 1 + min n xs.length)

end CliWasm
