import MachoAliasChains
import MachoLinkResolve
import Batteries.Tactic.OpenPrivate

/-! After `settle`, a name means what the name at the end of its chain of aliases means in the Lean linker (`Resolved.follow`). -/
open MachoLink (Resolved)
open MachoAliasChains
namespace MachoAliasNames

open private followFrom from MachoLinkResolve

variable {κ μ : Type} {f : String → κ}

/-- Bald's list of aliases is that of the link: each is a name and what it stands for. -/
def Lists (f : String → κ) (r : Resolved) (pairs : List (κ × κ)) : Prop := ∀ t a, (t,a) ∈ pairs ↔ ∃ real alias_, r.aliased alias_ = some real ∧ t = f real ∧ a = f alias_

theorem from_leads {r : Resolved} {pairs : List (κ × κ)} (lists : Lists f r pairs) (inj : Function.Injective f) {start : κ → Option μ} (new : ∀ p ∈ pairs, start p.2 = none)
    {m : μ} : ∀ (fuel : Nat) (x : String), start (f (followFrom r fuel x)) = some m → Leads pairs start (f x) m := by
  intro fuel
  induction fuel with
  | zero =>
    intro x h
    exact .here (fun p hp e => by have := new p hp; rw [e] at this; rw [show followFrom r 0 x = x from rfl,this] at h; cases h) h
  | succ fuel ih =>
    intro x h
    cases a : r.aliased x with
    | some t =>
      have : followFrom r (fuel+1) x = followFrom r fuel t := by simp only [followFrom,a]
      rw [this] at h
      exact .through ((lists _ _).mpr ⟨t,x,a,rfl,rfl⟩) (ih t h)
    | none =>
      have : followFrom r (fuel+1) x = x := by simp only [followFrom,a]
      rw [this] at h
      refine .here (fun p hp e => ?_) h
      obtain ⟨real,alias_,is,_,pa⟩ := (lists p.1 p.2).mp hp
      rw [inj (pa.symm.trans e),a] at is; cases is

/-- An alias has the same end as its target. The claim about links asks for that (`Follows`). -/
theorem follow_alias {r : Resolved} (exact : r.table.Exact) (follows : ∀ g ∈ r.table.globals.toList, r.Follows g) {x t : String} (a : r.aliased x = some t) : r.follow x = r.follow t := by
  have chosen : (r.chosen x).isSome := by
    unfold Resolved.aliased at a
    cases c : r.chosen x with
    | none => rw [c] at a; cases a
    | some _ => rfl
  unfold Resolved.chosen at chosen
  cases g : r.table.find? x with
  | none => rw [g] at chosen; cases chosen
  | some g' =>
    have name_ := CoreLink.Table.find_name exact g
    have mem : g' ∈ r.table.globals.toList := by
      obtain ⟨i,_,at_⟩ := Option.bind_eq_some_iff.mp g
      exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? at_)
    have := follows g' mem t (by rw [name_]; exact a)
    rw [name_] at this
    exact MachoLink.Referent.global.inj this

theorem follow_own {r : Resolved} {x : String} (a : r.aliased x = none) : r.follow x = x := by
  unfold Resolved.follow
  cases r.table.globals.size with
  | zero => rfl
  | succ n => simp only [followFrom,a]

/-- **What a name means to Bald after its aliases, by what the names of the files mean before.** -/
theorem means_same {r : Resolved} (exact : r.table.Exact) (follows : ∀ g ∈ r.table.globals.toList, r.Follows g) {pairs : List (κ × κ)} (lists : Lists f r pairs)
    (inj : Function.Injective f) {start now : κ → Option μ} {parked : κ → List Nat} (new : ∀ p ∈ pairs, start p.2 = none) (h : Settled pairs start now parked) (x : String) :
    now (f x) = start (f (r.follow x)) := by
  have ends : ∀ y m, Leads pairs start y m → ∀ x, y = f x → start (f (r.follow x)) = some m := by
    intro y m leads
    induction leads with
    | here own at_ =>
      rintro x rfl
      have : r.aliased x = none := by
        cases a : r.aliased x with
        | none => rfl
        | some t => exact absurd rfl (own _ ((lists (f t) (f x)).mpr ⟨t,x,a,rfl,rfl⟩))
      rw [follow_own this]; exact at_
    | through mem _ ih =>
      rintro x rfl
      obtain ⟨t,y,a,rt,ry⟩ := (lists _ _).mp mem
      rw [inj ry,follow_alias exact follows a]
      exact ih t rt
  cases n : now (f x) with
  | some m => exact (ends _ m (h.leads _ m n) x rfl).symm
  | none =>
    cases s : start (f (r.follow x)) with
    | none => rfl
    | some m => rw [h.chain (from_leads lists inj new _ x s)] at n; cases n

#print axioms means_same
end MachoAliasNames
