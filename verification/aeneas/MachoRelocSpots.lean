import MachoRelocMinus
import MachoLinkRelocCovers

/-! Relocations by section number. Bald knows where a whole piece went, and the claim where each place of the section did. -/
open Aeneas Aeneas.Std Result
open bald_macho_reloc hiding Site
open MachoLink.Reloc (Context Site Asks Covers)
namespace MachoRelocSpots
open MachoTargets (Object Sect external number)
open MachoRelocWorld MachoRelocRuns MachoRelocLookups
set_option linter.unusedSimpArgs false

variable {C : RelocContext} {w : World} {o : bald_macho_ids.ObjectId} {f j : Nat} {x : Object}

/-- **What cutting and layout owe about places in sections**: the claim's image has a place where Bald's piece took it. An empty piece goes where it likes. -/
def Spots (C : RelocContext) (w : World) (o : bald_macho_ids.ObjectId) (f : Nat) (x : Object) : Prop :=
  ∀ (q : bald_macho_ids.InputSectionId) (p : Sect) (t : Nat), x.sections.val[q.val]? = some p → 0 < p.size.val → MachoRelocStrings.Holds x p t q.val →
    ∀ v start, there w f p.input_section.val t = some v → MachoTargets.Went (targets C) o q start → v = start+(t-p.addr.val)

/-- The claim's context, but with what Bald knows about section `j`: its piece `p` went to `start` as a whole. -/
def view (c : Context) (j : Nat) (p : Sect) (start : Nat) : Context := { c with
  inside := fun i v => if i = j then
    if MachoTargets.literal p ∧ ¬(p.addr.val ≤ v ∧ v ≤ p.addr.val+p.size.val) then none else some (start+(v-p.addr.val)) else c.inside i v }

/-- That is `Placed`, which `section_law` asks for. -/
theorem view_placed {c : Context} {q : bald_macho_ids.InputSectionId} {p : Sect} {start : Nat} (object : C.objects.val[o.val]? = some x)
    (sect : x.sections.val[q.val]? = some p) (low : MachoRelocNames.Low p.addr) (went : MachoTargets.Went (targets C) o q start) :
    MachoRelocLookups.Placed C o x q p (view c j p start) j start :=
  ⟨object,sect,low,went,fun v => by simp [view]⟩

/-- **The same place** for each address that the relocation asks for, if it is in the piece and in the image. -/
theorem view_same {c : MachoLink.Meaning.Choice} {behind : Nat} (spots : Spots C w o f x) {q : bald_macho_ids.InputSectionId} {p : Sect} {start : Nat}
    (sect : x.sections.val[q.val]? = some p) (went : MachoTargets.Went (targets C) o q start) (some_ : 0 < p.size.val) {a : Int} (positive : 0 ≤ a)
    (holds : MachoRelocStrings.Holds x p a.toNat q.val) (kept : (there w f p.input_section.val a.toNat).isSome = true) :
    (here w f c behind).inside p.input_section.val a = (view (here w f c behind) p.input_section.val p start).inside p.input_section.val a := by
  obtain ⟨v,has⟩ := Option.isSome_iff_exists.mp kept
  have is := spots q p a.toNat sect some_ holds v start has went
  obtain ⟨n,at_,_,low,high,_⟩ := holds
  cases Option.some.inj (sect.symm.trans at_)
  have inside : p.addr.val ≤ a ∧ a ≤ p.addr.val+p.size.val := by omega
  have claim : (here w f c behind).inside p.input_section.val a = some (v : Int) := by
    simp only [here,MachoLink.Meaning.Link.context]
    rw [ite_eq_right (by omega)]
    unfold there at has
    cases e : w.l.pieces.locate w.l.job.resolved f p.input_section.val a.toNat with
    | none => simp [e] at has
    | some io =>
      simp only [e,Option.bind_some] at has ⊢
      change Option.map Int.ofNat ((w.im.at io.1).map (·+io.2)) = _
      rw [has]; rfl
  rw [claim]
  simp only [view,ite_true,inside,and_self,not_true,and_false,ite_false,ite_true,is]
  congr 1
  omega

/-- **A relocation means the same in both contexts** if they agree about what it asks for. -/
theorem view_covers {c : Context} {p : Sect} {start : Nat} {s : Site} {fx : MachoLink.Fixup} {stored : Nat}
    (same : ∀ a, Asks c s fx stored j a → c.inside j a = (view c j p start).inside j a) :
    Covers (Asks c s fx stored) c (view c j p start) ∧ Covers (Asks (view c j p start) s fx stored) (view c j p start) c := by
  have asks : Asks (view c j p start) s fx stored = Asks c s fx stored := rfl
  have inside (i : Nat) (a : Int) (h : Asks c s fx stored i a) : c.inside i a = (view c j p start).inside i a := by
    by_cases e : i = j
    · subst e; exact same a h
    · simp [view,e]
  exact ⟨⟨rfl,rfl,fun _ _ => id,fun _ => rfl,fun i a b h k => by rw [← inside i a h]; exact k,fun _ _ _ _ _ _ => rfl⟩,
    ⟨rfl,rfl,fun _ _ => id,fun _ => rfl,fun i a b h k => by rw [inside i a (asks ▸ h)]; exact k,fun _ _ _ _ _ _ => rfl⟩⟩

#print axioms view_placed
#print axioms view_same
#print axioms view_covers

end MachoRelocSpots
