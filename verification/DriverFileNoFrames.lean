import DriverOpenStaticRead
import UnwindDelivers

/-! Discharge the unwinding owner on the opened image. A selected empty
.eh_frame can still give startup code a registration address. -/
namespace DriverFileNoFrames
open SystemLink SystemLink.Meaning SystemLink.Stages
open LinkReference.Equivalence (Delivers Pipeline Meanings Ready Owes)

/-- The reader visits all selected atoms, including ones without a base. -/
def EmptyInputs (p : Selection) : Prop :=
  ∀ i, i < p.atoms.size → Frames.named p.atoms[i]!.data = true →
    Frames.records p.atoms[i]!.data = .ok #[]

theorem described_empty {p : Selection} (h : EmptyInputs p) (kept : Section → Bool) :
    described p kept = .ok [] := by
  have collect (f : Nat → Except String (List Described)) (is : List Nat)
      (each : ∀ i ∈ is, f i = .ok []) :
      is.mapM f = .ok (is.map fun _ => []) := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      rw [List.mapM_cons, each i (by simp), ih (fun j m => each j (by simp [m]))]
      rfl
  unfold described
  rw [collect]
  · simp [bind, Except.bind, pure, Except.pure]
  · intro i mem
    dsimp only
    cases named : Frames.named p.atoms[i]!.data with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, h i (List.mem_range.mp mem) named]
      rfl

/-- The decoded header matters only on request. Registration independently
requires a successful walk, even if there are no records to find. -/
theorem lists {c : Case}
    (table : c.options.frameHeader = true → ∀ a rows,
      c.view.unwind c.bytes = some (a,rows) → rows = #[])
    (startup : c.options.static = true → ∀ x ∈ c.present,
      Frames.named (c.data x.1) = true → c.listing x.2 = some #[]) :
    Listing.Lists c [] [] := by
  have index : Listing.indexed c [] = true ∧ Listing.tableOrdered c = true := by
    cases asks : c.options.frameHeader with
    | false => simp [Listing.indexed, Listing.tableOrdered, asks]
    | true =>
      cases read : c.view.unwind c.bytes with
      | none => simp [Listing.indexed, Listing.tableOrdered, asks, read]
      | some pair =>
        obtain ⟨a,rows⟩ := pair
        have empty := table asks a rows read
        rw [empty] at read
        simp only [Listing.indexed, Listing.tableOrdered, asks, read]
        exact ⟨rfl,by simp [Listing.ordered]⟩
  have reg : Listing.registered c [] = true ∧ Listing.registeredOrdered c = true := by
    cases stat : c.options.static with
    | false => simp [Listing.registered, Listing.registeredOrdered, stat]
    | true =>
      simp only [Listing.registered, Listing.registeredOrdered, stat, Bool.not_true,
        Bool.false_or, List.all_eq_true]
      constructor <;> intro x mem <;> cases named : Frames.named (c.data x.1) with
      | false => rfl
      | true => rw [startup stat x mem named]; first | rfl | simp [Listing.ordered]
  simp [Listing.Lists, Listing.conditions, index.1, index.2, reg.1, reg.2]

theorem delivers {c : Case} (inputs : EmptyInputs c.program)
    (table : c.options.frameHeader = true → ∀ a rows,
      c.view.unwind c.bytes = some (a,rows) → rows = #[])
    (startup : c.options.static = true → ∀ x ∈ c.present,
      Frames.named (c.data x.1) = true → c.listing x.2 = some #[]) :
    Delivers .unwinding c :=
  delivers_of_lists (kept := fun _ => true) (fun _ _ => rfl)
    (described_empty inputs _) (lists table startup)

/-- In the ordinary slice there are no registration starts. The code
section substitution in Case.data preserves the name. -/
def Absent (p : Selection) : Prop :=
  ∀ i, i < p.atoms.size → Frames.named p.atoms[i]!.data = false

theorem absent_present {c : Case} (h : Absent c.program) {x : Nat × Nat}
    (mem : x ∈ c.present) : Frames.named (c.data x.1) = false := by
  obtain ⟨i,lt,atBase⟩ := List.mem_filterMap.mp mem
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp atBase
  have no := h i (List.mem_range.mp lt)
  simp only [Case.data, Frames.named] at no ⊢
  split
  · exact no
  split
  next same =>
    simp only [Bool.and_eq_true, beq_iff_eq] at same
    rw [same.2]
    exact no
  next => exact no

theorem delivers_absent {c : Case} (inputs : Absent c.program)
    (table : c.options.frameHeader = true → ∀ a rows,
      c.view.unwind c.bytes = some (a,rows) → rows = #[]) :
    Delivers .unwinding c := by
  refine delivers ?_ table ?_
  · intro i lt named
    rw [inputs i lt] at named
    contradiction
  · intro _ x mem named
    rw [absent_present inputs mem] at named
    contradiction

/-- Read the count at the mapped address of the first PT_GNU_EH_FRAME,
not at an independently supplied offset. Missing headers need no bytes. -/
def ZeroCount (b : ByteArray) : Prop :=
  ∀ s, (LinkReference.segments b).find? (·.kind == 0x6474e550) = some s →
    ∀ off, Relr.Mapping.mapRange (LinkReference.segments b) b.size s.vaddr s.filesz = some off →
      Relr.Elf.number b (off+8) 4 = 0

theorem empty_table {b : ByteArray} {v : View} (seen : DriverOpenStatic.EmptyView b v)
    (count : ZeroCount b) {a rows} (read : v.unwind b = some (a,rows)) :
    rows = #[] := by
  obtain ⟨machine,segments,_⟩ := seen
  unfold View.unwind at read
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at read
  obtain ⟨s,found,off,mapped,rest⟩ := read
  rw [segments] at found
  unfold View.offset at mapped
  rw [segments] at mapped
  have zero : v.machine.read b (off+8) 4 = 0 := by
    rw [machine]
    exact count s found off mapped
  simp only [zero] at rest
  split at rest
  · contradiction
  · cases rest
    simp

/-- Derive the header observation from the program headers in the writer's
bytes. With the option off, no restriction on PT_GNU_EH_FRAME is needed. -/
theorem opened {p : Selection} {w : Places} {b : ByteArray} {f : File}
    (inputs : Absent p) (headers : DriverOpenStatic.Headers b)
    (start : ∃ a, w.startup = some (a,a))
    (count : p.options.frameHeader = true → ZeroCount b)
    (ok : File.open b w.startup = .ok f) :
    Delivers .unwinding ⟨p,w,f⟩ := by
  obtain ⟨a,eq⟩ := start
  rw [eq] at ok
  obtain ⟨g,read,bytes,seen⟩ := headers.opened a
  rw [ok] at read
  cases read
  apply delivers_absent inputs
  intro asks addr rows found
  change f.view.unwind f.bytes = _ at found
  rw [bytes] at found
  exact empty_table seen (count asks) found

theorem owes {σ τ υ : Type} {s : Pipeline σ τ υ} {m : Meanings σ τ υ}
    (facts : ∀ files args p extra kept x t l b,
      Ready s m files args p extra kept x t l → s.write x t l = some b →
      Absent (p.grown extra) ∧ DriverOpenStatic.Headers b ∧
      (∃ a, (m.places t l).startup = some (a,a)) ∧
      ((p.grown extra).options.frameHeader = true → ZeroCount b)) :
    Owes s m .unwinding := by
  intro files args p extra kept x t l b f ready wrote _ ok
  obtain ⟨inputs,headers,start,count⟩ := facts _ _ _ _ _ _ _ _ _ ready wrote
  exact opened inputs headers start count ok

#print axioms delivers
#print axioms owes
end DriverFileNoFrames
