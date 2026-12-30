import FrameTouches

/-! A file of 40 bytes with an `.eh_frame` of 24 bytes at offset 8, in which stage 88 fills two records. -/
open Aeneas Aeneas.Std Result bald_output_apply_types
namespace FrameTouchesExample
open BaldStage

/-- `.eh_frame`: loaded data at address 0x400008. -/
def frame : bald_layout_merge_types.OutputSection :=
  ⟨.from [] (by simp), 2#u64, 1#u32, none, 8#u64, 24#u64, 0#u64, 0x400008#u64, 0x400008#u64, 8#u64, 0#u16, 0#u16, 0#u8, false, 0#u8, 0#u8⟩
def sections : Sections := {outputs := [frame], placements := fun _ _ => none, merges := [], pools := fun _ => [], commons := [], frames := [0], note := none, metadata := []}
def addresses : Addresses := {outputs := [frame], segments := [], page := 4096, tls := none, index := none, headers := 8, finish := 32, values := fun _ _ => 0, entry := 0}

def file (byte : Nat → UInt8) : ByteArray := ⟨((List.range 40).map byte).toArray⟩
/-- Without records, with the first one, and with both. -/
def empty : ByteArray := file fun _ => 0
def half : ByteArray := file fun i => if 8 ≤ i ∧ i < 20 then 7 else 0
def full : ByteArray := file fun i => if 8 ≤ i ∧ i < 20 then 7 else if 20 ≤ i ∧ i < 32 then 9 else 0

theorem file_at (f : Nat → UInt8) (i : Nat) : (file f).data[i]? = if i < 40 then some (f i) else none := by
  simp only [file,List.getElem?_toArray,List.getElem?_map]
  split
  · rename_i h; rw [List.getElem?_range h]; rfl
  · rename_i h; rw [List.getElem?_eq_none (by simpa using h)]; rfl

/-- **Both records together change only `.eh_frame`.** -/
theorem records_touch : Touches (fun i => frameZone sections addresses i ∨ tail addresses i) empty full := by
  have within (base : Nat) (checked : base+12 ≤ 24) : FrameTouches.Within sections addresses (8+base) (8+base+12) :=
    FrameTouches.records_within (o := frame) (k := 0) (by simp [sections]) rfl (by decide) (by decide) base 12 checked
  refine FrameTouches.touches (.next (within 0 (by decide)) (mid := half) ⟨?_,fun i no => ?_⟩ (.next (within 12 (by decide)) ⟨?_,fun i no => ?_⟩ (.done _)))
  · simp [half,empty,file,ByteArray.size]
  · have no : ¬(8 ≤ i ∧ i < 20) := no
    unfold half empty; rw [file_at,file_at]; simp only [no,ite_false]
  · simp [half,full,file,ByteArray.size]
  · have no : ¬(20 ≤ i ∧ i < 32) := no
    unfold half full; rw [file_at,file_at]; simp only [no,ite_false]

#print axioms records_touch
end FrameTouchesExample
