import CliGroups
import CliText

/-! A Darwin marker must be an option head at the same argv index
under both conventional ld and Mach-O. Looking at the spelling alone
would misclassify marker-looking filenames and other operands. -/
open Aeneas Aeneas.Std CliGroups
open CliText (bytes)
namespace CliDarwin

def names : List Str :=
  [toStr "-arch", toStr "-platform_version", toStr "-syslibroot", toStr "-dynamic",
    toStr "-dylib", toStr "-bundle", toStr "-dead_strip", toStr "-all_load",
    toStr "-search_paths_first", toStr "-no_deduplicate", toStr "-U"]

def marker (w : Str) : Bool :=
  decide (w ∈ names) ||
    ([45#u8].isPrefixOf (bytes w) && (bytes (toStr "_version_min")).isSuffixOf (bytes w))

/-- Give each group the index of its head in the unpartitioned input. -/
def indexed (start : Nat) : List Group → List (Nat × String)
  | [] => []
  | g :: gs => (start,g.head) :: indexed (start + 1 + g.values.length) gs

def joint (word : String → Str) (positions : List Nat) (i : Nat) (gs : List Group) : Bool :=
  (indexed i gs).any (fun (k,x) => marker (word x) && decide (k ∈ positions))

def detect (word : String → Str) (ld macho : Arity) (ws : List String) : Bool :=
  joint word (cuts 0 (split macho ws).options) 0 (split ld ws).options

theorem shared (word : String → Str) (ld macho : Arity) (ws : List String) :
    detect word ld macho ws = true ↔
      ∃ k x, (k,x) ∈ indexed 0 (split ld ws).options ∧
        k ∈ cuts 0 (split macho ws).options ∧ marker (word x) = true := by
  simp [detect, joint, and_comm]

theorem silent (word : String → Str) (positions : List Nat) (ld : Arity) (ws : List String)
    (miss : (ws.map word).any marker = false) (start : Nat) :
    joint word positions start (split ld ws).options = false := by
  induction ws using split.induct ld generalizing start with
  | case1 => rw [split]; rfl
  | case2 xs => rw [CliGroups.stop]; rfl
  | case3 x xs head n ih =>
    simp only [List.map_cons, List.any_cons, Bool.or_eq_false_iff] at miss
    have rest : ((xs.drop n).map word).any marker = false := by
      simp only [List.any_eq_false] at *
      intro w hw
      exact miss.2 w (List.mem_of_mem_drop (i := n) (by rw [← List.map_drop]; exact hw))
    rw [split, ite_eq_right head]
    simp [joint, indexed, miss.1]
    simpa [joint, n] using ih rest (start + 1 + min n xs.length)

end CliDarwin
