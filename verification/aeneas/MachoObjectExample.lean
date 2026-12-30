import MachoCutSplit
import MachoInputOthers
import MachoInputWitness
import Evaluate

/-! An object with two functions, of which the first calls the second. Bald and the Lean linker read it and cut it into pieces. -/
open Aeneas Aeneas.Std Result bald_macho_atoms bald_macho_atoms.bald_macho_input MachoInputWitness
open LinkBytes (bytes)
namespace MachoObjectExample
set_option maxRecDepth 100000

def le (n v : Nat) : List Nat := (List.range n).map fun i => v/256^i%256
def word (v : Nat) : List Nat := le 4 v
def zeros (n : Nat) : List Nat := List.replicate n 0
def title (s : List Nat) : List Nat := s++zeros (16-s.length)
def text : List Nat := [95,95,84,69,88,84]
def commands : List Nat :=
  word 0x19++word 152++title []++le 8 0++le 8 16++le 8 208++le 8 16++word 7++word 7++word 1++word 0++
    title [95,95,116,101,120,116]++title text++le 8 0++le 8 16++word 208++word 2++word 224++word 1++word 0x80000400++zeros 12++
  word 2++word 24++word 232++word 2++word 264++word 8
/-- `_f` calls `_g`. -/
def file : List Nat := word 0xfeedfacf++word 0x0100000c++word 0++word 1++word 2++word 176++word 0x2000++word 0++commands++
  word 0x94000000++word 0xd65f03c0++word 0xd65f03c0++word 0xd503201f++word 0++word (1+2^24+2^26+2^27+2*2^28)++
  word 1++[0x0f,1,0,0]++le 8 0++word 4++[0x0f,1,0,0]++le 8 8++[0,95,102,0,95,103,0,0]
def octets : List Std.U8 := file.map fun n => ⟨BitVec.ofNat _ n⟩
def data : Slice Std.U8 := .from octets (by rw [show octets.length = 272 by decide +kernel]; scalar_tac)
def name_ : Str := (Evaluate.text "a").deref

set_option maxHeartbeats 0 in
run_def object : parse_bytes_impl (σ := World) name_ data using reads_header, reads_command, reads_segment, reads_section, reads_symtab, reads_row, reads_reloc, reads_four,
  sizes_header, sizes_command, sizes_segment, sizes_section, sizes_symtab, sizes_row, sizes_reloc, sizes_four
/-! The kernel can't run `mergeSort`, so an insertion sort stands in for it. -/

theorem sort_eq (l : List Nat) : l.mergeSort = l.insertionSort (· ≤ ·) := (List.mergeSort_eq_insertionSort (· ≤ ·) l)
def sorted (s : Slice Std.U64) : List Std.U64 := s.val.insertionSort (·.val ≤ ·.val)
theorem sorted_length (s : Slice Std.U64) : (sorted s).length ≤ Std.Usize.max := by unfold sorted; rw [List.length_insertionSort]; exact s.property
theorem sorts (s : Slice Std.U64) : core.slice.Slice.sort_unstable_u64 core.cmp.OrdU64 s = ok (Slice.from (sorted s) (sorted_length s)) := by
  unfold core.slice.Slice.sort_unstable_u64 sorted
  let r (a b : Std.U64) : Prop := a.val ≤ b.val
  have : IsTrans Std.U64 r := ⟨fun _ _ _ => Nat.le_trans⟩
  have : Std.Total r := ⟨fun a b => Nat.le_total a.val b.val⟩
  have : Std.Antisymm r := ⟨fun _ _ h k => UScalar.eq_of_val_eq (Nat.le_antisymm h k)⟩
  have e := List.mergeSort_eq_insertionSort r s.val
  refine congrArg ok (Slice.ext _ _ ?_)
  exact (Slice.from_val _ _).trans (e.trans (Slice.from_val (sorted s) (sorted_length s)).symm)

set_option maxHeartbeats 0 in
run_def split : split_object (σ := World) false object none using sorts
/-- One cut, where `_g` starts. -/
def middle : alloc.vec.Vec Std.U64 := .from [8#u64] (by simp; scalar_tac)
def cuts : alloc.vec.Vec (alloc.vec.Vec Std.U64) := .from [middle] (by simp; scalar_tac)
def keep : Slice Bool := .from [false] (by simp; scalar_tac)
def none_ : alloc.vec.Vec MachoSection := .from [] (by simp)
set_option maxHeartbeats 0 in
run_def halves : bald_macho_atom_cut.cut (σ := World) { object with sections := none_ } object.sections keep cuts using sorts

/-- The Lean linker takes the object, and divides it. -/
theorem read : ∃ f atoms, MachoLink.ObjectFile.parse "a" (bytes octets) = .ok f ∧ f.WellFormed ∧ f.divide = .ok atoms := by
  have all : (match MachoLink.ObjectFile.parse "a" (bytes octets) with | .ok f => decide f.WellFormed && (match f.divide with | .ok _ => true | .error _ => false) | .error _ => false) = true := by
    unfold MachoLink.ObjectFile.divide MachoLink.Read.divide MachoLink.Read.cutsOf
    simp only [sort_eq]
    decide +kernel
  cases e : MachoLink.ObjectFile.parse "a" (bytes octets) with
  | error => rw [e] at all; cases all
  | ok f =>
    rw [e] at all
    simp only [Bool.and_eq_true,decide_eq_true_eq] at all
    cases d : f.divide with
    | error => rw [d] at all; cases all.2
    | ok atoms => exact ⟨f,atoms,rfl,all.1,d⟩

/-- **Both read and cut it alike.** Bald has two pieces, and the relocation is the first one's. -/
theorem both : ∃ f atoms, MachoLink.ObjectFile.parse "a" (bytes octets) = .ok f ∧ (MachoInput.held object).Means f ∧ (MachoInput.restOf object).Means f ∧
    (∃ x : MachoLink.Bald.Parts, x.held = MachoInput.held split ∧ MachoLink.Bald.CutFrom (MachoInput.held object) (MachoCut.Atomic (MachoInput.held object) atoms) x) ∧
    (∃ x : MachoLink.Bald.Parts, x.held = MachoInput.held halves ∧ MachoLink.Bald.CutFrom (MachoInput.held object) (MachoCut.Allowed cuts.val) x) ∧
    split.sections.val.map (fun s => (s.size.val,s.relocs.val.length)) = [(8,1),(8,0)] ∧ halves.sections.val.length = 2 := by
  obtain ⟨f,atoms,lean,well,divided⟩ := read
  have data_ : data.val = octets := Slice.from_val _ _
  have lean' : MachoLink.ObjectFile.parse "a" (bytes data.val) = .ok f := by rw [data_]; exact lean
  obtain ⟨x,x1,_,x2,_⟩ := MachoCut.read_split_ok pods object_run lean' well divided split_run
  obtain ⟨y,y1,_,y2,_⟩ := MachoCut.read_cut_ok pods object_run lean' well (fun k s cs h1 h2 c m => by
    have c_ : cuts.val = [middle] := alloc.vec.Vec.from_val _ _
    have size_ : object.sections.val.map (·.size.val) = [16] := by decide +kernel
    rw [c_] at h2
    match k with
    | 0 =>
      have h2 := Option.some.inj h2
      rw [← h2,show middle.val = [8#u64] from alloc.vec.Vec.from_val _ _] at m
      have c_ : c = 8#u64 := by simpa using m
      have s_ := congrArg (·[0]?) size_
      simp only [List.getElem?_map,h1,Option.map_some] at s_
      have s_ : s.size.val = 16 := Option.some.inj s_
      rw [c_,s_]; decide
    | k+1 => simp at h2) halves_run
  exact ⟨f,atoms,lean,MachoInput.parse_ok pods object_run lean',MachoInput.parse_rest_ok pods object_run lean',⟨x,x1,x2⟩,⟨y,y1,y2⟩,by decide +kernel,by decide +kernel⟩
#print axioms both
end MachoObjectExample
