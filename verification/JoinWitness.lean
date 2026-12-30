import DriverStages

/-! The assumptions of `join` can hold together. The Lean linker is a pipeline that meets the claims of all stages, for every link
whose relocations can be served by some slots (`Slotted`). The test of the slots finds such slots for real links, by running the
check `Slots.lacking`. [SystemExampleSlots](SystemExampleSlots.lean) proves for one link that it is `Slotted` and one of `AsksSystem`.

`in_order` shows the same for `Threads`: writers that run one after the other are one way for threads to write.
For `Faithful` and `Drives` there is no example yet. -/
namespace LinkReference.Equivalence.JoinWitness
open CoreLink (Files Snapshot)
open SystemLink SystemLink.Meaning SystemLink.Stages

/-- A command asks for one program only. -/
theorem asks_one {files : Files} {args : List String} {p q : Selection} (a : AsksSystem files args p) (b : AsksSystem files args q) : p = q := by
  obtain ⟨⟨_,_,one,_,_,_,_⟩,_,left,_,_⟩ := a
  obtain ⟨⟨_,_,two,_,_,_,_⟩,_,right,_,_⟩ := b
  cases one.symm.trans two
  exact Except.ok.inj (left.symm.trans right)

/-- What a run of the Lean linker shows. -/
structure Run where
  (p : Selection) (extra : List Section) (places : Meaning.Places) (own out : ByteArray) (file : File)
  (slots : Slots) (changes : Section → Nat → Bool)

/-- The run is one of this command. -/
structure Good (files : Files) (args : List String) (r : Run) : Prop where
  asks : AsksSystem files args r.p
  out : reference files args = some r.out
  behind : LinkFinish.Extends r.own r.out
  allowed : r.p.allows r.extra = true
  opened : File.open r.own r.places.startup = .ok r.file
  right : ∀ c ∈ Case.conditions ⟨r.p.grown r.extra,r.places,r.file⟩, c.2 = true
  bounded : Case.bounded ⟨r.p.grown r.extra,r.places,r.file⟩ = true
  enough : r.slots.Enough (r.p.grown r.extra) r.changes fun _ => true

/-- Some slots serve every relocation of the program. -/
def Slotted (files : Files) (args : List String) : Prop := ∀ p extra, AsksSystem files args p → p.allows extra = true →
  ∃ (s : Slots) (changes : Section → Nat → Bool), s.Enough (p.grown extra) changes fun _ => true

open Classical in
noncomputable def own : Pipeline Run Run Unit where
  select files args := if h : ∃ r, Good files args r then some h.choose else none
  scan := some
  place _ _ := some ()
  write x _ _ := some x.own
  finish x _ _ := some x.out

def means : Meanings Run Run Unit where
  on := Slotted
  knows x p kept := (∃ files args, Good files args x) ∧ p = x.p.grown x.extra ∧ kept = fun _ => true
  slots := Run.slots
  changes := Run.changes
  places t _ := t.places

theorem selected {files : Files} {args : List String} {x : Run} (h : own.select files args = some x) : Good files args x := by
  unfold own at h
  dsimp only at h
  split at h
  · rename_i ex; cases h; exact ex.choose_spec
  · cases h

theorem selects {files : Files} {args : List String} {p : Selection} (h : Linked means files args p) : ∃ r, Good files args r := by
  obtain ⟨on,asks,made⟩ := h
  obtain ⟨out,made⟩ := Option.isSome_iff_exists.mp made
  obtain ⟨own,behind,extra,w,f,allowed,opened,right,bounded⟩ := reference_shows asks made
  obtain ⟨s,changes,enough⟩ := on p extra asks allowed
  exact ⟨⟨p,extra,w,own,out,f,s,changes⟩,asks,made,behind,allowed,opened,right,bounded,enough⟩

/-- Each claim holds for the Lean linker. -/
theorem correct : Correct own means where
  select := {
    sound := fun files args p x linked chosen => by
      have good := selected chosen
      cases asks_one linked.2.1 good.asks
      exact ⟨x.extra,fun _ => true,linked,good.allowed,⟨files,args,good⟩,rfl,rfl⟩
    complete := fun files args p linked => .inl (by
      have ex := selects linked
      unfold own; simp only [dite_eq_left ex,Option.isSome_some]) }
  scan := {
    sound := fun files args p extra kept x t chose scanned => by
      cases scanned
      obtain ⟨⟨_,_,good⟩,same,rfl⟩ := chose.knows
      rw [same]; exact good.enough
    complete := fun _ _ _ _ _ _ _ => .inl rfl }
  refuses files args on clash := by
    unfold Pipeline.link
    cases h : own.select files args with
    | none => rfl
    | some x =>
      have := (selected h).out
      rw [reference_clashes clash] at this; cases this
  owes stage files args p extra kept x t l b f ready written _ opened := by
    cases ready.scanned
    cases written
    obtain ⟨⟨_,_,good⟩,same,_⟩ := ready.chose.knows
    cases good.opened.symm.trans opened
    intro c mem _
    rw [same] at mem
    exact good.right c mem
  limits files args p extra kept x t l b f ready written _ opened := by
    cases ready.scanned
    cases written
    obtain ⟨⟨_,_,good⟩,same,_⟩ := ready.chose.knows
    cases good.opened.symm.trans opened
    rw [same]
    exact good.bounded
  completes := {
    place := fun _ _ _ _ _ _ _ _ _ => .inl rfl
    write := fun _ _ _ _ _ _ _ _ _ => .inl rfl
    opens := fun files args p extra kept x t l b ready written => by
      cases ready.scanned
      cases written
      obtain ⟨⟨_,_,good⟩,_,_⟩ := ready.chose.knows
      exact ⟨_,good.opened⟩
    finish := fun files args p extra kept x t l b ready written => by
      cases written
      obtain ⟨⟨_,_,good⟩,_,_⟩ := ready.chose.knows
      exact ⟨_,rfl,good.behind⟩ }

/-- This pipeline returns the file of the Lean linker, so the claims are about real files. -/
theorem same_file {files : Files} {args : List String} {p : Selection} (h : Linked means files args p) :
    own.link files args = reference files args := by
  have ex := selects h
  have chosen : own.select files args = some ex.choose := by unfold own; simp only [dite_eq_left ex]
  rw [(selected chosen).out]
  unfold Pipeline.link
  rw [chosen]; rfl

theorem interleaved {A : Type} : ∀ xs ys : List A, LinkSchedule.Interleave xs ys (xs ++ ys)
  | [],[] => .nil
  | [],_ :: ys => .right (interleaved [] ys)
  | _ :: xs,ys => .left (interleaved xs ys)

theorem in_order : LinkRoutes.Threads fun n ws => LinkRoutes.write (LinkRoutes.zeros n) ws.flatten := fun n ws =>
  ⟨ws.flatten,by induction ws with
    | nil => exact .nil
    | cons w ws ih => exact .cons ih (interleaved w ws.flatten),rfl⟩

#print axioms in_order
#print axioms correct
#print axioms same_file
end LinkReference.Equivalence.JoinWitness
