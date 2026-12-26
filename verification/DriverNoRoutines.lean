import DriverNoRoutinesOutput
import SystemLinkMeaning

/-! Absence of the two executable startup routines for static ET_EXEC.
Check the selection used by the case (including any extra kept atoms).
The output directory check is independent: Case.routines alone would
accept an extra output section if the input parts were empty. -/
namespace DriverNoRoutines
open SystemLink SystemLink.Meaning

/-- Match Case.parts exactly. Even a non-code input of the given name
would participate, and a zero-sized one needs no placement. -/
def inputs (p : Selection) : Bool :=
  p.atoms.all fun a => a.data.size == 0 || !routineName a.data.name

theorem parts_empty {c : Case} (ok : inputs c.program = true)
    {s : String} (name : routineName s = true) :
    c.parts (·.name == s) = some [] := by
  unfold Case.parts
  have empty : (List.range c.program.atoms.size).filter (fun i =>
      let d := c.program.atoms[i]!.data
      d.size != 0 && d.name == s) = [] := by
    rw [List.filter_eq_nil_iff]
    intro i hi
    have bound := List.mem_range.mp hi
    have allowed := Array.all_eq_true.mp ok i bound
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, getElem!_pos c.program.atoms i bound]
    rintro ⟨nz, eq⟩
    simp [eq, name, nz] at allowed
  rw [empty]
  simp

/-- File.open with no startup range requires exactly one PT_DYNAMIC.
Consequently the static case takes the direct branch for both routines. -/
theorem direct {c : Case} {b : ByteArray}
    (opened : File.open b c.places.startup = .ok c.file)
    (absent : c.view.segments.filter (·.kind == 2) = []) :
    c.places.startup.isSome = true := by
  cases start : c.places.startup with
  | some => rfl
  | none =>
    rw [start] at opened
    unfold File.open at opened
    split at opened
    · rename_i v read
      obtain ⟨_, one, _⟩ := View.read_dynamic read
      have same := Except.ok.inj opened
      unfold Case.view at absent
      rw [← same] at absent
      change v.segments.filter (·.kind == 2) = [] at absent
      rw [one] at absent
      contradiction
    · contradiction

theorem routines {c : Case} (ok : inputs c.program = true)
    (startup : c.places.startup.isSome = true) : c.routines = true := by
  rw [Case.routines, List.all_eq_true]
  rintro ⟨s, tag, symbol⟩ mem
  have name : routineName s = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with h | h <;> cases h <;> decide
  dsimp only
  rw [parts_empty ok name]
  simp [Case.inTurn, startup]

/-- The same bytes supply the program headers and the section names. -/
structure Checked (c : Case) (b : ByteArray) : Prop where
  opened : File.open b c.places.startup = .ok c.file
  static : c.view.segments.filter (·.kind == 2) = []
  noInterp : c.view.interp = none
  selected : inputs c.program = true
  directory : output b = true

open Relr.Elf.Objects

structure Absent (c : Case) (b : ByteArray) : Prop where
  parts : ∀ s, routineName s = true → c.parts (·.name == s) = some []
  sections : ∀ i, i < sectionCount b → ∀ s, routineName s = true →
    sectionName b i = .ok (s.toList.map Char.toNat) → (header b i).size = 0
  right : c.routines = true

theorem Checked.absent {c : Case} {b : ByteArray} (h : Checked c b) : Absent c b :=
  ⟨fun _ => parts_empty h.selected, fun _ hi _ => output_empty h.directory hi,
    routines h.selected (direct h.opened h.static)⟩

end DriverNoRoutines
