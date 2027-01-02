import DriverHeaderNoteNames
import DriverHeaderNoteCommand
import DriverHeaderNoteRun
import OutputHeaderLayout

/-! Source obligations at the unextracted binning and content boundaries. -/
namespace DriverHeaderNote
open LinkReference.Equivalence
open Aeneas Aeneas.Std BaldStage DriverGnuDomain
variable {μ δ : Type} [bald_output_apply_types.Foreign μ] [bald_output_header_layout.Foreign δ]

abbrev Layout := bald_output_header_layout.bald_layout_types.Layout (σ := δ)

/-- A switch outside the static command or another argument to -z. -/
def Extra (args : List String) : Prop :=
  ∃ w ∈ args, (w.startsWith "-" ∧ w ∉ ["-static","-s","-z","-o"]) ∨
    ∃ i : Nat, args[i]? = some "-z" ∧ args[i+1]? = some w ∧ w ≠ "noexecstack"

private theorem plain {disk args} (domain : Domain disk args) : ¬ Extra args := by
  obtain ⟨strip,paths,rfl,_,_,direct⟩ := domain
  have dash : ∀ p ∈ paths, p.startsWith "-" = false := by
    intro p hp
    have ok := (direct p hp).1
    simp only [path,Bool.and_eq_true] at ok
    have first := ok.1.2
    rw [String.startsWith_string_eq_false_iff]
    rintro ⟨tail,e⟩
    rw [← e] at first
    change false = true at first
    contradiction
  have noZ : "-z" ∉ paths := fun h => (by decide +kernel : ("-z".startsWith "-" ≠ false)) (dash "-z" h)
  rintro ⟨w,mem,⟨sw,other⟩ | ⟨i,z,arg,diff⟩⟩
  · cases strip <;> simp [argv] at mem
    · rcases mem with rfl | rfl | rfl | rfl | rfl | hp
      all_goals first | exact Bool.noConfusion (sw.symm.trans (dash _ hp)) | revert sw other; decide +kernel
    · rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | hp
      all_goals first | exact Bool.noConfusion (sw.symm.trans (dash _ hp)) | revert sw other; decide +kernel
  · cases strip
    · match i with
      | 0 | 1 | 2 | 3 | 4 => simp_all [argv]
      | i+5 => exact noZ (List.mem_of_getElem? (show paths[i]? = some "-z" from z))
    · match i with
      | 0 | 1 | 2 | 3 | 4 | 5 => simp_all [argv]
      | i+6 => exact noZ (List.mem_of_getElem? (show paths[i]? = some "-z" from z))

/-- Layout allocation provenance (bald-layout-bin). In particular an explicit
CET, seal or stack request may synthesize properties, and legacy Android
switches can produce memtag even on a non-ARM target. -/
structure Sources (args : List String) (p : Program μ) (a : Layout (δ := δ)) : Prop where
  arch : a.target.arch = .X86_64
  property : ∀ v, a.metadata.gnu_property = some v → Extra args ∨
    Named p ".note.gnu.property"
  attributes : ∀ v, a.metadata.riscv_attributes = some v →
    Named p ".riscv.attributes" ∨ Named p ".ARM.attributes" ∨ Named p ".gnu.attributes"
  package : ∀ v, a.metadata.package = some v → ∃ json, p.settings.finish.package = some json
  memtag : ∀ v, a.metadata.memtag = some v →
    Extra args ∨ a.target.arch = .Aarch64 ∨ a.target.arch = .Aarch64Be
  identity : ∀ v, a.metadata.build_id = some v → ∃ id, p.settings.finish.buildId = some id

/-- The five Option.map operations of bald-output-content preserve presence.
Payload conversion, section names and offsets need no assumptions here. -/
structure Copy (a : Layout (δ := δ)) (l : bald_output_notes.NoteLayout) : Prop where
  arch : a.target.arch = .X86_64 → l.arch = .X86_64
  property : l.gnu_property.isSome = a.metadata.gnu_property.isSome
  attributes : l.riscv_attributes.isSome = a.metadata.riscv_attributes.isSome
  package : l.package.isSome = a.metadata.package.isSome
  memtag : l.memtag.isSome = a.metadata.memtag.isSome
  identity : l.build_id.isSome = a.metadata.build_id.isSome

private theorem absent {α β : Type} {x : Option α} {y : Option β}
    (copy : x.isSome = y.isSome) (no : ∀ v, y = some v → False) : x = none := by
  cases y with
  | some v => exact (no v rfl).elim
  | none => cases x <;> first | rfl | contradiction

theorem fields {disk args} {p : Program μ} {a : Layout (δ := δ)} {l}
    (domain : Domain disk args) (reads : DirectReads p)
    (opts : p.settings.finish.buildId = none ∧ p.settings.finish.package = none)
    (src : Sources args p a) (copy : Copy a l) : Ordinary l ∧ l.build_id = none := by
  refine ⟨⟨copy.arch src.arch,absent copy.property ?_,absent copy.attributes ?_,
    absent copy.package ?_,absent copy.memtag ?_⟩,absent copy.identity ?_⟩
  · intro v hit
    exact (by decide : ".note.gnu.property" ∉ DriverDomainNames.permitted)
      (permitted reads ((src.property v hit).resolve_left (plain domain)))
  · intro v hit
    rcases src.attributes v hit with h | h | h
    all_goals have bad := permitted reads h; revert bad; decide
  · intro v hit
    obtain ⟨_,e⟩ := src.package v hit
    rw [opts.2] at e
    contradiction
  · intro v hit
    have arm := (src.memtag v hit).resolve_left (plain domain)
    simp [src.arch] at arm
  · intro v hit
    obtain ⟨_,e⟩ := src.identity v hit
    rw [opts.1] at e
    contradiction

/-- The placements vector has one row per object and a cell for
each physical section in its compact slots. Projection may drop cells but cannot invent one. -/
structure Indexed (p : Program μ) (s : Sections) (a : Layout (δ := δ)) : Prop where
  rows : List.Forall₂ (fun u r => u.file.sections.val.length = r.slots.val.length)
    p.files a.sections.placements.val
  lookup : ∀ f i v, s.placements f i = some v →
    ∃ r, a.sections.placements.val[f]? = some r ∧ ∃ cell, r.slots.val[i]? = some cell

theorem physical {p : Program μ} {s} {a : Layout (δ := δ)}
    (ix : Indexed p s a) : Physical p s := by
  intro f i v hit
  obtain ⟨r,row,_,cell⟩ := ix.lookup f i v hit
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp row
  have obj : f < p.files.length := by rwa [ix.rows.length_eq]
  have len := (List.forall₂_iff_get.mp ix.rows).2 f obj lt
  simp only [List.get_eq_getElem] at len
  have valid : i < p.files[f].file.sections.val.length := by
    rw [len]
    exact (List.getElem?_eq_some_iff.mp cell).choose
  exact ⟨_,List.getElem?_eq_getElem obj,_,List.getElem?_eq_getElem valid⟩

#print axioms fields
#print axioms physical
end DriverHeaderNote
