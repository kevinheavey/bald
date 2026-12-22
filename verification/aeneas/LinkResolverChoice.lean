import GlobalInvocation
import LinkWorkerPolicy

/-! Supply the decisions for a successful fresh static x86-64 row.
The tests distinguish the raw section number from the placement
selected by sym_real_section. A missing placement is valid for
SHN_ABS. These inputs have no IFUNC, TLS or dynamic state. -/
open Aeneas Aeneas.Std Result GlobalEffects
open LinkObjects
namespace LinkReference.Resolver
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

structure View where
  number : Nat
  type : Nat
  target : Option Nat
  emit : Bool

namespace View

def fast (v : View) : Aeneas.Control.Test → Bool
  | .value "move _14" => v.number != 0
  | .value "move _16" => decide (v.number < 0xff00)
  | .value "move _18" => v.type != 10
  | .variant "_21" => v.target.isSome
  | .value "move _30" => v.target.any (fun n => 2 < n)
  | .value "move _90" => v.type == 6
  | _ => false

def general (v : View) : Aeneas.Control.Test → Bool
  | .value "move _32" | .value "move _115" => v.target == some 0
  | .variant "_18" => v.target.isSome
  | .value "move _39" | .value "move _133" => v.target == some 1
  | .variant "_53" => true
  | .value "move _82" => v.type == 10
  | .value "move _96" => v.emit
  | .value "move _108" => v.number == shnAbs
  | .value "move _120" => v.target == some 2
  | .value "copy _173" => v.type == 6
  | _ => false

def tests (v : View) : Tests := { kind := .section, answer := v.general }

def call (v : View) (mode : GlobalValue.Mode) : Call :=
  { request := v.tests, nested := v.tests
    fast := match mode with | .general => none | .fast _ => some v.fast }

def direct (v : View) (mode : GlobalValue.Mode) : Bool :=
  match mode with
  | .general => false
  | .fast _ => Fast.direct ((v.call mode).answers v.fast)

def ordinary (v : View) :=
  v.number ≠ 0 ∧ v.number ≠ shnAbs ∧ v.type ≤ 3 ∧ ∃ p, v.target = some p ∧ 2 < p

def absolute (v : View) := v.number = shnAbs ∧ v.type ≤ 3 ∧ v.target = none

private theorem guards (v : View) (mode : GlobalValue.Mode) :
    Fast.direct ((v.call mode).answers v.fast) =
      (((v.number != 0) && decide (v.number < 0xff00) && (v.type != 10) && v.target.isSome) &&
        v.target.any (fun n => 2 < n)) := by rfl

theorem fast_iff {v : View} (b : GlobalValue.Base) (h : v.ordinary) :
    v.direct (.fast b) = decide (v.number < 0xff00) := by
  obtain ⟨nz,_,kind,p,hit,live⟩ := h
  have plain : v.type ≠ 10 := by omega
  have present : (v.number != 0) = true := bne_iff_ne.mpr nz
  have notIfunc : (v.type != 10) = true := bne_iff_ne.mpr plain
  simp [direct,guards,present,notIfunc,hit,live]

theorem absolute_slow {v : View} (mode : GlobalValue.Mode) (h : v.absolute) :
    v.direct mode = false := by
  obtain ⟨_,_,none⟩ := h
  cases mode <;> simp [direct,guards,none]

private theorem typed {v : View} (h : v.type ≤ 3) :
    Call.directResult v.fast = ⟨.ok,.section⟩ := by
  have n : v.fast (.value "move _90") = false := by
    change (v.type == 6) = false
    simp; omega
  simp [Call.directResult,n]

private theorem selected {v : View} (h : v.ordinary ∨ v.absolute) :
    Section.effect v.tests = ⟨.ok,.section⟩ := by
  have plain : v.type ≤ 3 := by rcases h with h|h; exact h.2.2.1; exact h.2.1
  have tls : Section.tlsStatus v.tests = .ok := by
    have n : v.tests.answer (.value "copy _173") = false := by
      change (v.type == 6) = false
      simp; omega
    simp [Section.tlsStatus,n]
  have result : Section.status v.tests = .ok := by
    have canonical : v.tests.bit "_100" = false := rfl
    unfold Section.status
    rw [canonical]
    rcases h with ⟨_,abs,_,p,hit,live⟩ | ⟨abs,_,miss⟩
    · have frame : v.tests.bit "_133" = false := by
        change (v.target == some 1) = false
        simp [hit]; omega
      have present : v.tests.variant "_18" = true := by change v.target.isSome = _; simp [hit]
      simp [Section.outputStatus,tls,present,frame]
    · have a : v.tests.bit "_108" = true := by change (v.number == shnAbs) = true; simp [abs]
      simp [a,tls]
  have dropped : v.tests.bit "_32" = false := by
    change (v.target == some 0) = false
    rcases h with ⟨_,_,_,p,hit,live⟩ | ⟨_,_,hit⟩ <;> simp [hit]; omega
  have frame : v.tests.bit "_39" = false := by
    change (v.target == some 1) = false
    rcases h with ⟨_,_,_,p,hit,live⟩ | ⟨_,_,hit⟩ <;> simp [hit]; omega
  have notIfunc : v.tests.bit "_82" = false := by change (v.type == 10) = false; simp; omega
  have computed : v.tests.variant "_53" = true := rfl
  simp [Section.effect,dropped,frame,Section.via,computed,Section.result,result,notIfunc]

theorem resolves {v : View} (mode : GlobalValue.Mode) (h : v.ordinary ∨ v.absolute) :
    (v.call mode).resolve = ⟨.ok,.section⟩ := by
  have normal (m : GlobalValue.Mode) : (v.call m).ordinary = ⟨.ok,.section⟩ := by
    change (if (Section.effect v.tests).status = .retry then _ else Section.effect v.tests) = _
    rw [selected h]; rfl
  cases mode with
  | general => exact normal .general
  | fast b =>
    have small : v.type ≤ 3 := by rcases h with h|h; exact h.2.2.1; exact h.2.1
    change (if v.direct (.fast b) then Call.directResult v.fast else (v.call (.fast b)).ordinary) = _
    rw [typed small,normal]; simp

theorem routed {v : View} (mode : GlobalValue.Mode) (h : v.ordinary ∨ v.absolute) :
    (v.call mode).Routed ⟨.ok,.section⟩ :=
  (Call.routed_iff _ _).mpr (resolves mode h).symm

end View
end LinkReference.Resolver
