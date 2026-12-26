import LinkReferenceAssertionWords
import DynPlaceScriptMir

/-! The checked natural-number arithmetic agrees with the existing 64-bit GNU script
operations, including signed division and remainder. No layout environment is needed. -/
namespace LinkReference.Assertion
open Relr.Dynamic Relr.Dynamic.Script
def machineOp (op : String) (x y : Nat) : Option Nat := do
  let (code,_) ← operator op
  Place.Script.Mir.binary false x y code

private theorem small {x : Nat} (h : x < 2^63) :
    (BitVec.ofNat 64 x).toNat = x ∧ (BitVec.ofNat 64 x).msb = false := by
  have e : (BitVec.ofNat 64 x).toNat = x := Nat.mod_eq_of_lt (by omega)
  exact ⟨e,BitVec.msb_eq_false_iff_two_mul_lt.mpr (by rw [e]; omega)⟩

theorem machineOp_eq {op x y n} (hx : x < 2^63) (hy : y < 2^63) (hn : n < 2^63)
    (h : binary op x y = some n) : machineOp op x y = some n := by
  have bound : n < Place.bound := by unfold Place.bound; omega
  obtain ⟨ex,sx⟩ := small hx
  obtain ⟨ey,sy⟩ := small hy
  unfold binary at h
  split at h
  · cases h
    exact congrArg some (Nat.mod_eq_of_lt bound)
  · split at h
    · rename_i le
      cases h
      change some ((x+Place.bound-y)%Place.bound) = _
      rw [show x+Place.bound-y = x-y+Place.bound by omega,Nat.add_mod_right,Nat.mod_eq_of_lt bound]
    · contradiction
  · cases h
    exact congrArg some (Nat.mod_eq_of_lt bound)
  · split at h
    · contradiction
    · rename_i nz
      cases h
      change Place.Script.Mir.binary false x y 3 = _
      simp [Place.Script.Mir.binary,nz,BitVec.sdiv_eq,sx,sy,BitVec.toNat_udiv,ex,ey]
  · split at h
    · contradiction
    · rename_i nz
      cases h
      change Place.Script.Mir.binary false x y 4 = _
      simp [Place.Script.Mir.binary,nz,BitVec.srem_eq,sx,sy,ex,ey]
  · cases h
    change some (bit (decide (x = y))) = _
    simp [bit]
  · cases h
    change some (bit (decide (x ≠ y))) = _
    simp [bit]
  · exact h
  · exact h
  · exact h
  · exact h
  · cases h
    change Place.Script.Mir.binary false x y 10 = _
    by_cases z : x = 0 <;> simp [Place.Script.Mir.binary,z,bit,Place.Script.Mir.bit]
  · cases h
    change Place.Script.Mir.binary false x y 11 = _
    by_cases z : x = 0 <;> simp [Place.Script.Mir.binary,z,bit,Place.Script.Mir.bit]
  · contradiction

def machine : Tree → Option Nat
  | .atom s => (numeral s).map (· % Place.bound)
  | .call fn a => if fn = "" then machine a else none
  | .infixOp op a b => do machineOp op (← machine a) (← machine b)
  | _ => none

theorem Value.machine_eq {a n} (h : Value a n) : n < 2^63 ∧ machine a = some n := by
  induction h with
  | number e b =>
    have lt : _ < Place.bound := Nat.lt_trans b (by decide)
    exact ⟨b,by simp [machine,e,Nat.mod_eq_of_lt lt]⟩
  | parens _ ih => exact ih
  | operation _ _ e b l r =>
    exact ⟨b,by simp [machine,l.2,r.2,machineOp_eq l.1 r.1 b e]⟩

open LibraryScript

/-- A condition reduced by the validator becomes exactly the assertion prescribed
by evaluation with GNU-mode 64-bit operations. Its message and the tail survive. -/
theorem command_machine {bs t m msg} (rest : List Token) (ok : (test bs).map literal = some t)
    (message : spell m = some msg) :
    ∃ src ts tree n, spell bs = some src ∧ Script.tokens src = some ts ∧
      expression ts = some tree ∧ tree.render = ts ∧ machine tree = some n ∧
      command (word "ASSERT" :: .mark 40 :: t :: .mark 44 :: .quoted m :: .mark 41 :: rest) =
        some (.assert (decide (n ≠ 0)) msg,rest) := by
  obtain ⟨src,ts,tree,n,s,p,a,r,v,c⟩ := decoded rest ok message
  exact ⟨src,ts,tree,n,s,p,a,r,v.machine_eq.2,c⟩

#print axioms command_machine
#print axioms conservative

end LinkReference.Assertion
