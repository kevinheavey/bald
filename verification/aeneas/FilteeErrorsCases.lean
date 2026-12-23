import ElfErrorPolicy

/-! How many bytes of diagnostics each driver prints for `-F` and `-f`. -/
open Aeneas Aeneas.Std Result bald_elf_error_policy
namespace FilteeErrorsCases

def names (n : Nat) (h : n ≤ 1) : Slice String := .from (List.replicate n "") (by rw [List.length_replicate]; scalar_tac)

def prints (filters auxiliary : Slice String) (limit : Option Std.Usize) (line : String) (length : Nat) : Bool :=
  match (check_filtees false filters auxiliary limit).match with
  | .ok (.Err message) => ((Slice.val message).take 2 |>.map (·.val)) == line.toByteArray.toList.map (·.toNat) && (Slice.val message).length == length
  | _ => false

/-- Both options with a limit of one error. -/
def FilteeLimit : Bool := prints (names 1 (by decide)) (names 1 (by decide)) (some 1#usize) "-F" 112

/-- An auxiliary filter alone. -/
def FilteeName : Bool := prints (names 0 (by decide)) (names 1 (by decide)) none "-f" 34

end FilteeErrorsCases
