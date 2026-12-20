import HistoryJump

/-! X36 connects the decoded jump to the direct-call exception. Names
may have any length. The current and prior lookup domains need not
share a single address. -/
open Aeneas Aeneas.Std Result calls
namespace Evidence.Jump

def destination (r : Answer) : Option Std.U64 :=
  match r with
  | .Ok target => some target
  | .Err _ => none

def via (site : Std.U64) (off : Std.U64) :=
  if off = 1#u64 then some site else none

def verified (site : Std.U64) (approved : Option Std.U64) (pc : Std.U64) :=
  if pc = site then approved else none

def Direct (call : Rela) : Prop :=
  call.kind = 4#u32 ∧ call.addend = (-4)#i64 ∧ call.offset = 1#u64

theorem route (call : Rela) (site canonical : Std.U64) (jump : Option Std.U64) :
    forward.route (getName _) (getName _) call canonical (via site) (verified site jump)
      ⦃ pc => (Direct call ∧ jump = some canonical → pc = site) ∧
        (¬(Direct call ∧ jump = some canonical) → pc = canonical) ⦄ := by
  have kind : core.tuple.PartialEqPair.eq core.cmp.PartialEqU32 core.cmp.PartialEqI64
      (call.kind,call.addend) (4#u32,(-4)#i64) =
      ok (decide (call.kind = 4#u32 ∧ call.addend = (-4)#i64)) := by
    change (do
      let eq ← ok (decide (call.kind = 4#u32))
      if eq then ok (decide (call.addend = (-4)#i64)) else ok false) = _
    by_cases h : call.kind = 4#u32 <;> simp [h]
  have target : core.option.PartialEqOption.eq core.cmp.PartialEqU64 jump (some canonical) =
      ok (decide (jump = some canonical)) := by
    cases jump with
    | none => rfl
    | some x =>
      change ok (decide (x = canonical)) = _
      simp
  simp only [forward.route,kind,bind_ok,decide_eq_true_eq,getName,via]
  split
  · by_cases pos : call.offset = 1#u64
    · simp only [pos,ite_true,bind_ok,verified,target,decide_eq_true_eq]
      split <;> simp_all [Direct]
    · simp [pos,Direct]
  · simp_all [Direct]

def previousAt {T : Type} (entry : Std.U64) (present : Bool) (original : T) (atPC : Std.U64) :=
  if present ∧ atPC = entry then some original else none

def currentAt {T : Type} (body : Std.U64) (moved : Bool) (symbol : T) (atPC : Std.U64) :=
  if atPC = body then some (symbol,moved) else none

def Same {T : Type} (site : Std.U64) (ibt : Bool) (d : Std.I32)
    (body : Std.U64) (present moved : Bool) (original symbol : T) : Prop :=
  Points site ibt d body ∧ present ∧ moved ∧ symbol = original

private theorem names {T : Type} (entry body pc : Std.U64) (present moved : Bool)
    (original symbol : T) :
    Named (previousAt entry present original) (currentAt body moved symbol) entry pc ↔
      pc = body ∧ present ∧ moved ∧ symbol = original := by
  by_cases target : pc = body <;> cases present <;>
    simp [Named,previousAt,currentAt,target,and_comm]

theorem forwarding {T : Type} [DecidableEq T] (site : Std.U64) (ibt : Bool) (d : Std.I32)
    (old : Option Std.U64) (body : Std.U64) (present moved : Bool) (original symbol : T)
    (call : Rela) (canonical : Std.U64) :
    proposes site ibt d old (previousAt (old.getD site) present original)
      (currentAt body moved symbol) ⦃ result =>
      (∀ pc, destination result = some pc ↔ pc = body ∧ Same site ibt d body present moved original symbol) ∧
      (destination result = none ↔ ¬Same site ibt d body present moved original symbol) ∧
      forward.route (getName _) (getName _) call canonical (via site) (verified site (destination result))
        ⦃ pc => let allowed := Direct call ∧ Same site ibt d body present moved original symbol ∧ body = canonical
                (allowed → pc = site) ∧ (¬allowed → pc = canonical) ⦄ ⦄ := by
  apply WP.spec_mono (approved _ _ _ _ _ _)
  rintro result ⟨_,correct⟩
  have verdict : ∀ pc, destination result = some pc ↔
      pc = body ∧ Same site ibt d body present moved original symbol := by
    intro pc
    have h : destination result = some pc ↔ result = .Ok pc := by cases result <;> simp [destination]
    rw [h,correct,names]
    unfold Same
    constructor
    · rintro ⟨point,rfl,rest⟩
      exact ⟨rfl,point,rest⟩
    · rintro ⟨rfl,point,rest⟩
      exact ⟨point,rfl,rest⟩
  refine ⟨verdict, ?_, ?_⟩
  · constructor
    · intro none same
      have := (verdict body).mpr ⟨rfl,same⟩
      simp [none] at this
    · intro no
      cases h : destination result with
      | none => rfl
      | some p => exact (no ((verdict p).mp h).2).elim
  · apply WP.spec_mono (route _ _ _ _)
    intro pc h
    rw [verdict] at h
    rw [eq_comm (a := canonical) (b := body), and_comm (a := body = canonical)] at h
    exact h

#print axioms route
#print axioms forwarding
end Evidence.Jump
