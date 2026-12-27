import ChangedNames
import SelectedMembers

/-! Coverage of archive membership changes. Run the translated membership decision at each
slot and resolve the owner against the compact population on the side where it exists.
For retirements this requires the prior selection on the same ordered inventory. This
adapter checks alignment by length. The association of keys to slots is a caller invariant. -/

open Aeneas Aeneas.Std Result
open bald_elf_replace_population.selection.membership
open bald_elf_replace_population.bald_elf_replace_reach.archive
open SelectedMembers
namespace IncrementalElfCoverage

variable {File Name Say : Type}

def resolve (keys : List File) (mask : List Bool) (owners : List (Option SelectedOwner))
    (i : Nat) : Option File := do
  let some owner ← owners[i]? | none
  match (SelectedOwner.index owner).match with
  | .ok n => (((keys.zip mask).filter (·.2)).map (·.1))[n.val]?
  | _ => none

/-- True for an addition, false for a retirement. Keep the holes so that repeated
keys and their positions survive the comparison. -/
def row (keys : List File) (a b : List Bool) (left right : List (Option SelectedOwner))
    (i : Nat) : Option (Bool × File) := do
  let old ← a[i]?
  let now ← b[i]?
  match (Change.between old now).match with
  | .ok .Add => (resolve keys b right i).map (true, ·)
  | .ok .Retire => (resolve keys a left i).map (false, ·)
  | _ => none

def changes (keys : List File) (a b : Slice Bool) : Option (List (Option (Bool × File))) :=
  if a.val.length = keys.length ∧ b.val.length = keys.length then
    match (SelectedOwner.positions a).match, (SelectedOwner.positions b).match with
    | .ok left, .ok right => some ((List.range keys.length).map (row keys a.val b.val left.val right.val))
    | _, _ => none
  else none

private theorem resolved (keys : List File) (mask : List Bool) (owners : List (Option SelectedOwner))
    (len : mask.length = keys.length) (i : Nat) (h : i < owners.length)
    (atSlot : At mask i owners[i]) (live : mask[i]? = some true) :
    resolve keys mask owners i = keys[i]? := by
  simp only [At,live] at atSlot
  obtain ⟨owner,n,here,run,rank⟩ := atSlot
  unfold resolve
  rw [List.getElem?_eq_getElem h,here]
  simp
  rw [run]
  have eq := compacted keys mask i len live
  rw [← rank,List.getElem?_map] at eq
  exact eq

theorem changes_exact (keys : List File) (a b : Slice Bool)
    (ha : a.val.length = keys.length) (hb : b.val.length = keys.length) :
    ∃ rows, changes keys a b = some rows ∧ rows.length = keys.length ∧
      ∀ (i : Nat) x y f, a.val[i]? = some x → b.val[i]? = some y → keys[i]? = some f →
        rows[i]? = some (if x = y then none else some (y,f)) := by
  obtain ⟨l,hl,ll,al⟩ := positions_exact a
  obtain ⟨r,hr,lr,ar⟩ := positions_exact b
  unfold changes
  rw [ite_eq_left ⟨ha,hb⟩,hl,hr]
  refine ⟨(List.range keys.length).map (row keys a.val b.val l.val r.val),rfl,by simp,?_⟩
  intro i x y f hx hy hf
  have hi := (List.getElem?_eq_some_iff.mp hf).choose
  have il : i < l.val.length := by omega
  have ir : i < r.val.length := by omega
  rw [List.getElem?_map,List.getElem?_range hi]
  have left := resolved keys a.val l.val ha i il (al i il)
  have right := resolved keys b.val r.val hb i ir (ar i ir)
  cases x <;> cases y <;> simp [row,hx,hy,Change.between]
  · rw [right hy,hf]
  · rw [left hx,hf]

/-- The extraction masks describe the two full links on a common inventory.
Inputs outside this archive comparison retain their participation. -/
structure Selection (old new : ChangedNames.Link File Name Say)
    (keys : List File) (a b : Slice Bool) : Prop where
  outside : ∀ f ∉ keys, old.loaded f ↔ new.loaded f
  prior : ∀ (i : Nat) f, keys[i]? = some f → (old.loaded f ↔ a.val[i]? = some true)
  current : ∀ (i : Nat) f, keys[i]? = some f → (new.loaded f ↔ b.val[i]? = some true)

theorem membership {old new : ChangedNames.Link File Name Say} {keys a b rows}
    (aligned : Selection old new keys a b) (run : changes keys a b = some rows)
    {f} (moved : ¬(old.loaded f ↔ new.loaded f)) : ∃ live, some (live,f) ∈ rows := by
  by_cases h : a.val.length = keys.length ∧ b.val.length = keys.length
  · obtain ⟨rows',done,_,atRow⟩ := changes_exact keys a b h.1 h.2
    have eq := Option.some.inj (done.symm.trans run)
    subst rows'
    have mem : f ∈ keys := by
      by_contra absent
      exact moved (aligned.outside f absent)
    obtain ⟨i,hf⟩ := List.mem_iff_getElem?.mp mem
    have hi := (List.getElem?_eq_some_iff.mp hf).choose
    have hx := List.getElem?_eq_getElem (show i < a.val.length by omega)
    have hy := List.getElem?_eq_getElem (show i < b.val.length by omega)
    have ne : a.val[i] ≠ b.val[i] := by
      intro same
      apply moved
      rw [aligned.prior i f hf,aligned.current i f hf,hx,hy,same]
    exact ⟨_,List.mem_iff_getElem?.mpr ⟨i,by simpa only [ite_eq_right ne] using atRow i _ _ f hx hy hf⟩⟩
  · simp [changes,h] at run

#print axioms changes_exact
#print axioms membership
end IncrementalElfCoverage
