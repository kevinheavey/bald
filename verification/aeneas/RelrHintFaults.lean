import Auth

/-! Check the production reservation comparison at equality and after
a shrink. No layout or proof definitions are needed to run the tests. -/
open Aeneas Aeneas.Std Result bald_aarch64_pauth_got

private def decision (fallback : Bool) : Option (Bool × Bool) :=
  let s : bald_aarch64_auth_relr.State := ⟨none, 0#u64, fallback, none⟩
  match (s.next_hints 0#u64 0#u64 0#u64).match with
  | .ok (h, settled) => some (h.fallback, settled)
  | _ => none

def ELF8 := decision false
def X10 := decision true
