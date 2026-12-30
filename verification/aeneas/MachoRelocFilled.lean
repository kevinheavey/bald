import MachoRelocPairReady
import MachoRelocStub
import MachoLinkInPiece

/-! **What Bald leaves in a field is what the claim computes**, in the claim's own words: with the cells and the stub that the image has for the field's symbol. -/
open Aeneas Aeneas.Std Result
open MachoLink.Reloc (Context Site Resolved Rule Asks Covers rule implicit apply)
open MachoLink.InPlace (through)
namespace MachoRelocFilled
open MachoRelocKinds MachoRelocWorld MachoRelocRuns MachoRelocReady MachoRelocSpots
open MachoTargets (Object Sect)

variable {w : World} {f : Nat} {c c' : Context} {st : Site} {fx : MachoLink.Fixup} {data : ByteArray} {via : Int → Int}

theorem aim_rule {stored : Nat} {r : Rule} {a : MachoLink.Reloc.Aim} (h : MachoLink.Reloc.aim c st fx stored = .ok (r,a)) : rule c.arch fx.kind = some r := by
  unfold MachoLink.Reloc.aim at h
  cases found : rule c.arch fx.kind with
  | none => rw [found] at h; cases h
  | some r' =>
    rw [found] at h
    suffices r' = r by rw [this]
    dsimp only at h
    repeat' first
      | (cases h; rfl)
      | cases h
      | (obtain ⟨_,_,h⟩ := CoreLink.bind_ok.mp h)
      | split at h

/-- Only calls go through thunks. -/
theorem through_plain (plain : ∀ r, rule c.arch fx.kind = some r → r.reach ≠ .call) : through (turn via) c st fx data = apply c st fx data := by
  unfold through apply
  congr 1; funext _; congr 1; funext stored
  cases aims : MachoLink.Reloc.aim c st fx stored with
  | error _ => rfl
  | ok y =>
    obtain ⟨r,a⟩ := y
    change (CoreLink.require _ _ >>= _) = (CoreLink.require _ _ >>= _)
    have same : turn via r a = a := by
      have := plain r (aim_rule aims)
      unfold turn
      split
      · rename_i call; exact absurd call this
      · rfl
    simp only [same]

theorem through_same : through (turn fun t => t) c st fx data = apply c st fx data := by
  have : turn (fun t => t) = fun _ a => a := by
    funext r a
    unfold turn
    split <;> rfl
  rw [this]; rfl

/-- The stub that the claim's choice has for the field. Other fields of that symbol can use another. -/
def stubbed (ch : MachoLink.Meaning.Choice) (t : Nat) : MachoLink.Meaning.Choice := { ch with stub := some t }

theorem stubbed_symbol {ch : MachoLink.Meaning.Choice} {behind t i : Nat} {d : Resolved} (known : (here w f ch behind).symbol i = some d) :
    (here w f (stubbed ch t) behind).symbol i = some { d with stub := some (t : Int) } := by
  change w.l.resolve w.im w.seen.view.base ch (w.l.job.resolved.referent f i) (w.l.aliased ch f i) = some d at known
  change w.l.resolve w.im w.seen.view.base (stubbed ch t) (w.l.job.resolved.referent f i) (w.l.aliased ch f i) = _
  unfold MachoLink.Meaning.Link.resolve at known ⊢
  cases h : w.l.job.resolved.home (w.l.job.resolved.referent f i) <;> rw [h] at known <;> first
    | (cases known; done)
    | (cases known; rfl)
    | (simp only [Option.bind_eq_bind] at known ⊢
       obtain ⟨q,of_,rest⟩ := Option.bind_eq_some_iff.mp known
       obtain ⟨a,spot,made⟩ := Option.bind_eq_some_iff.mp rest
       cases made
       rw [of_,Option.bind_some,spot,Option.bind_some]; rfl)

/-- **A call through a thunk** to `v`. -/
theorem call_filled {ch : MachoLink.Meaning.Choice} {i : Nat} {d : Resolved} {r : Rule} {v : Nat} (target : fx.target = .symbol i) (single : fx.kind.minus = none)
    (found : rule (here w f ch 0).arch fx.kind = some r) (call : r.reach = .call) (known : (here w f ch 0).symbol i = some d)
    (start : ∀ stored, CoreLink.field data fx.offset fx.kind.width = .ok stored → implicit (here w f ch 0).arch fx.kind.code r.form stored+fx.addend = 0)
    (goes : ∀ t, (here w f ch 0).place fx.target 0 = .ok t ∨ d.stub = some t → via t = v) {o : MachoLink.Reloc.Output}
    (ok : through (turn via) (here w f ch 0) st fx data = .ok o) : apply (here w f (stubbed ch v) 0) st fx data = .ok o :=
  MachoLink.InPlace.through_stub (c := here w f ch 0) (c' := here w f (stubbed ch v) 0) rfl rfl target single found call known
    (fun t direct => by unfold turn; rw [call]) start (fun t h => by rw [stubbed_symbol known,goes t h]) ok

/-- **A field that names a section.** Both contexts have the same place for what it asks. -/
theorem section_filled {ch : MachoLink.Meaning.Choice} {behind j start : Nat} {p : Sect} (same : ∀ stored, CoreLink.field data fx.offset fx.kind.width = .ok stored →
      ∀ a, Asks (here w f ch behind) st fx stored j a → (here w f ch behind).inside j a = (view (here w f ch behind) j p start).inside j a)
    {o : MachoLink.Reloc.Output} (ok : apply (view (here w f ch behind) j p start) st fx data = .ok o) : apply (here w f ch behind) st fx data = .ok o :=
  MachoLink.Reloc.apply_covers (fun stored held => (view_covers (same stored held)).2) ok

#print axioms through_plain
#print axioms call_filled
#print axioms section_filled

end MachoRelocFilled
