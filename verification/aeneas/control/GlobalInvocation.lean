import GlobalAssigned
import GlobalFallback
import GlobalOverrides

/-! Combine one invocation with its possible linker-defined retry
and optional fast caller. Case choices for each frame are separate.
The fast caller's Result discriminant comes from the callee. -/
open Aeneas.Control Observe.Contract
namespace GlobalEffects
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def Reports (q : Tests) (a : Assignment) :=
  ∃ xs, Trace compiled q.ask 0 xs ∧ decode xs = some a

theorem reports_iff (q : Tests) (a : Assignment) : Reports q a ↔ a = assigned q.kind q := by
  constructor
  · rintro ⟨xs,run,read⟩
    exact Option.some.inj (read.symm.trans (stored run))
  · rintro rfl
    exact ⟨_,dispatches q,interpreted _ _⟩

theorem onlyWeak {q : Tests} {a : Assignment} (run : Reports q a) (retry : a.status = .retry) :
    q.kind = .weak ∧ a.slot = .previous := by
  rw [(reports_iff q a).mp run] at retry ⊢
  cases hk : q.kind <;> rw [hk] at retry <;> simp only [assigned] at retry ⊢
  · have tls : Section.tlsStatus q ≠ .retry := by
      unfold Section.tlsStatus
      (repeat' split) <;> decide
    have output : Section.outputStatus q ≠ .retry := by
      unfold Section.outputStatus
      (repeat' split) <;> first | exact tls | decide
    have record : Section.status q ≠ .retry := by
      unfold Section.status
      (repeat' split) <;> first | exact tls | exact output | decide
    have entered (w : Word) (b : Bool) : (Section.via q w b).status ≠ .retry := by
      cases b
      · intro h; contradiction
      · exact record
    unfold Section.effect at retry
    (repeat' split at retry) <;> first | contradiction | exact (entered _ _ retry).elim
  · contradiction
  · exact (Linker.avoidsRetry _ retry).elim
  · contradiction
  · unfold Weak.effect at retry ⊢
    split
    · rename_i h
      rw [ite_eq_left h] at retry
      contradiction
    · rename_i h
      rw [ite_eq_right h] at retry
      split
      · exact ⟨trivial,rfl⟩
      · rename_i no
        rw [ite_eq_right no] at retry
        contradiction
  · contradiction
  · unfold Dynamic.effect at retry
    split at retry <;> contradiction
  · contradiction

structure Call where
  request : Tests
  nested : Tests
  fast : Option (Test → Bool)

namespace Call

def reentry (c : Call) : Tests := { c.nested with kind := .linker }

def ordinary (c : Call) : Assignment :=
  let first := assigned c.request.kind c.request
  if first.status = .retry then Linker.effect c.reentry else first

def General (c : Call) (a : Assignment) :=
  ∃ first, Reports c.request first ∧
    if first.status = .retry then Reports c.reentry a else a = first

theorem general_iff (c : Call) (a : Assignment) : General c a ↔ a = c.ordinary := by
  simp only [General,reports_iff,exists_eq_left,ordinary]
  by_cases h : (assigned c.request.kind c.request).status = .retry
  · rw [ite_eq_left h,ite_eq_left h]; rfl
  · rw [ite_eq_right h,ite_eq_right h]

theorem completes (c : Call) : c.ordinary.status ≠ .retry := by
  unfold ordinary
  dsimp only
  split
  · exact Linker.avoidsRetry _
  · assumption

def answers (c : Call) (ask : Test → Bool) : Tests :=
  { kind := c.request.kind
    answer := fun t => if t = .variant "_113" then c.ordinary.status == .ok else ask t }

def directResult (ask : Test → Bool) : Assignment :=
  ⟨if ask (.value "move _90") && !ask (.variant "_93") then .failed else .ok, .section⟩

def resolve (c : Call) : Assignment :=
  match c.fast with
  | none => c.ordinary
  | some ask => if Fast.direct (c.answers ask) then directResult ask else c.ordinary

def Routed (c : Call) (a : Assignment) : Prop :=
  match c.fast with
  | none => c.General a
  | some ask => ∃ xs, Trace Fast.actual (c.answers ask).ask 0 xs ∧
    match xs with
    | [.direct,.success] => a = ⟨.ok,.section⟩
    | [.direct,.error] => a = ⟨.failed,.section⟩
    | [.delegate,.compact,.success] => c.General a ∧ a.status = .ok
    | [.delegate,.error] => c.General a ∧ a.status = .failed
    | _ => False

theorem routed_iff (c : Call) (a : Assignment) : Routed c a ↔ a = c.resolve := by
  unfold Routed resolve
  cases c.fast with
  | none => exact general_iff c a
  | some ask =>
    simp only [Fast.traced_iff,exists_eq_left,Fast.expected]
    by_cases direct : Fast.direct (c.answers ask) = true
    · rw [ite_eq_left direct,ite_eq_left direct]
      have returned : Fast.returned (c.answers ask) =
          (if ask (.value "move _90") then if ask (.variant "_93") then [.success] else [.error] else [.success]) := rfl
      rw [returned,directResult]
      cases ask (.value "move _90") <;> cases ask (.variant "_93") <;> rfl
    · rw [ite_eq_right direct,ite_eq_right direct]
      have terminal := c.completes
      simp only [Fast.delegated,answers,ite_true]
      cases h : c.ordinary.status with
      | retry => contradiction
      | _ => simp [general_iff]; rintro rfl; exact h

theorem invokes (c : Call) : c.Routed c.resolve := (routed_iff _ _).mpr rfl

theorem finished (c : Call) : c.resolve.status ≠ .retry := by
  unfold resolve
  cases c.fast with
  | none => exact completes c
  | some ask =>
    change (if Fast.direct (c.answers ask) then directResult ask else c.ordinary).status ≠ .retry
    split
    · unfold directResult
      split <;> decide
    · exact completes c

end Call

open Control_bald_layout_assign_values

/-- Identify the numeric constructor tags in the typed operands
by the names printed in the corresponding control instructions. -/
def constructors : Bool :=
  ((Observe.read blocks 445).join.bind fun b => b.ops.head?) ==
    some (.assign "_292" "bald_resolve_types::Definition::LinkerDefined {  }") &&
  (fn_x32[0]?.join.bind fun b => b.ops.head?) ==
    some (.assign "_1" "bald_elf_types::Arch::X32 {  }")

theorem validated (c : Call) :
    Inputs.placement ∧ Inputs.sources data_fn_general ∧ Inputs.overrides data_fn_general ∧
    Inputs.helpers ∧ Inputs.edges blocks ∧ Inputs.fast ∧ constructors ∧
    c.Routed c.resolve ∧ c.resolve.status ≠ .retry := by
  have checks := Inputs.computed
  simp only [Bool.and_eq_true] at checks
  exact ⟨Inputs.projected,Inputs.supplied,checks.1.1,checks.1.2,checks.2,
    Inputs.forwarded,by decide +kernel,c.invokes,c.finished⟩

#print axioms onlyWeak
#print axioms Call.routed_iff
#print axioms validated

end GlobalEffects
