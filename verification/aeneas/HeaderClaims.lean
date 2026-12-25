import HeaderPlan
import HeaderNote

/-! Stage 89 as a whole. `Supplied` lists what is still assumed: facts that the
stages before it have to prove, and that Bald runs these functions. -/
open Aeneas Aeneas.Std Result
namespace HeaderClaims
open HeaderStage HeaderImage
open BaldStage hiding Sound Table
open bald_output_apply_types (Foreign)

variable {μ σ τ : Type} [Foreign μ] [bald_output_notes.Foreign σ] [bald_output_section_headers.Foreign τ]

/-- Filling in the ID changes only the value of the note. -/
def Filled (w : Work) (a : Addresses) (own new : ByteArray) : Prop :=
  (w.notes.build_id = none ∧ new = own) ∨ ∃ v o, w.notes.build_id = some v ∧ a.outputs[NoteBytes.number v.section]? = some o ∧
    ∀ i, i < o.offset.val + 16 ∨ o.offset.val + 16 + v.value.val ≤ i → new.data[i]? = own.data[i]?

/-- What layout supplies for one link. -/
structure Ready (τ : Type) [bald_output_section_headers.Foreign τ] (x : Settings) (w : Work) (s : BaldStage.Sections)
    (a : Addresses) (n : Nat) : Prop where
  given : Given w s a n
  shaped : HeaderPlan.Shaped w n
  /-- What the program headers describe lies in the file. -/
  rowed : Rowed w.layout a n
  labelled : Labelled w a
  returns : SectionRows.Returns τ w.tail
  mapped : n ≤ Std.Usize.max
  known : HeaderNote.Known x s w

theorem Ready.settled {x : Settings} {w s a n d raw m t g} (r : Ready τ x w s a n) (h : Addressed d raw m s a t g) : Settled w s a n :=
  ⟨r.given,h.files⟩

/-- Bald runs the translated functions with this input. -/
structure Supplied (σ τ : Type) [bald_output_notes.Foreign σ] [bald_output_section_headers.Foreign τ] (s : Stages μ)
    (par : bald_output_program_headers.bald_par.Par) (work : BaldStage.Program μ → BaldStage.Sections → Addresses → Work) : Prop where
  grows : NoteBytes.Grows σ
  ready : ∀ files args d xs raw m p sizes o a t g, Placed s files args d xs raw m p sizes o a t g →
    ∃ n, s.extent p o a = some n ∧ Ready τ p.settings (work p o a) o a n
  headers : ∀ p o a old new, s.headers p o a old = some new ↔
    ∃ x y, bytesOf x = old ∧ bytesOf y = new ∧ Made σ τ par (work p o a) x y
  identify : ∀ files args d xs raw m p sizes o a t g own, Placed s files args d xs raw m p sizes o a t g →
    ∃ new, s.identify p.settings own = some new ∧ Filled (work p o a) a own new

theorem slice_of (b : ByteArray) (h : b.size ≤ Std.Usize.max) : ∃ x : Slice Std.U8, bytesOf x = b ∧ x.val.length = b.size := by
  have len : (b.data.toList.map fun x => (⟨x.toBitVec⟩ : Std.U8)).length = b.size := by
    rw [List.length_map,Array.length_toList]; rfl
  refine ⟨.from (b.data.toList.map fun x => ⟨x.toBitVec⟩) (by rw [len]; exact h),?_,by rw [Slice.from_val]; exact len⟩
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp only [bytesOf,Slice.from_val,List.map_map]
  refine (List.map_congr_left fun x _ => ?_).trans (List.map_id _)
  exact UInt8.ofNat_toNat

theorem extended {w : Work} {s a n} {old new : Slice Std.U8} {last : ByteArray} (set : Settled w s a n) (size : old.val.length = n)
    (left : Left w s a old.val new.val) (ends : Ends w n) (wired : Wired w n) (within : Within w n) (label : Labelled w a) (blank : Blank s a (bytesOf old))
    (fill : Filled w a (bytesOf new) last) : LinkFinish.Extends (bytesOf new) last := by
  rcases fill with ⟨_,rfl⟩ | ⟨v,o,some_,out,same⟩
  · exact .inl rfl
  · obtain ⟨x,o',read,out',id⟩ := identified set size left ends wired within label blank v some_
    rw [out] at out'; cases out'
    exact .stamped read id same

/-- **Stage 89.** -/
theorem claim {s : Stages μ} {par} {work} (h : Supplied σ τ s par work) : HeaderClaim s where
  extent := by
    intro files args d xs raw m p sizes o a t g placed
    obtain ⟨n,extent,r⟩ := h.ready _ _ _ _ _ _ _ _ _ _ _ _ placed
    exact ⟨n,extent,Nat.le_trans r.given.sorted.2.1 r.given.sorted.2.2,r.mapped⟩
  sound := by
    intro files args d xs raw m p sizes o a t g n old new placed extent size blank run
    obtain ⟨n',extent',r⟩ := h.ready _ _ _ _ _ _ _ _ _ _ _ _ placed
    obtain rfl := Option.some.inj (extent.symm.trans extent')
    obtain ⟨x,y,rfl,rfl,made⟩ := (h.headers ..).mp run
    rw [size_of] at size
    exact headed par h.grows (r.settled placed.addressed) (HeaderPlan.gives r.shaped).1 r.returns size blank made (HeaderNote.noted placed r.known)
  identified := by
    intro files args d xs raw m p sizes o a t g n old own new placed extent size blank run _ last
    obtain ⟨n',extent',r⟩ := h.ready _ _ _ _ _ _ _ _ _ _ _ _ placed
    obtain rfl := Option.some.inj (extent.symm.trans extent')
    obtain ⟨x,y,rfl,rfl,made⟩ := (h.headers ..).mp run
    rw [size_of] at size
    obtain ⟨new',last',fill⟩ := h.identify _ _ _ _ _ _ _ _ _ _ _ _ (bytesOf y) placed
    obtain rfl := Option.some.inj (last.symm.trans last')
    exact extended (r.settled placed.addressed) size ((leaves par h.grows (r.settled placed.addressed) (HeaderPlan.gives r.shaped).1 r.returns x size).2 y made) (HeaderPlan.gives r.shaped).1 (HeaderPlan.gives r.shaped).2 (within (r.settled placed.addressed) (fits (r.settled placed.addressed) r.rowed placed.addressed.extent) placed.addressed.extent) r.labelled blank fill
  complete := by
    intro files args d xs raw m p sizes o a t g n old placed extent size blank
    obtain ⟨n',extent',r⟩ := h.ready _ _ _ _ _ _ _ _ _ _ _ _ placed
    obtain rfl := Option.some.inj (extent.symm.trans extent')
    obtain ⟨x,rfl,len⟩ := slice_of old (by rw [size]; exact r.mapped)
    obtain ⟨y,made⟩ := (leaves par h.grows (r.settled placed.addressed) (HeaderPlan.gives r.shaped).1 r.returns x (len.trans size)).1
    obtain ⟨new,last,_⟩ := h.identify _ _ _ _ _ _ _ _ _ _ _ _ (bytesOf y) placed
    exact ⟨_,new,(h.headers ..).mpr ⟨x,y,rfl,rfl,made⟩,last⟩

#print axioms claim
end HeaderClaims
