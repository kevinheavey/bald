import PeOffsetsSound

/-! The assumptions about the offsets of PE contributions can hold together: two for the first output section and one for the second. See clanker-docs/pe-link-claim.md. -/
open Aeneas Aeneas.Std bald_pe_section_offsets
open bald_pe_write_plan (OutSec)
open OffsetRuns PeOffsets PeOffsetsSound PeLink.Meaning
namespace OffsetsWitness

def section_ : OutSec :=
  { number := none, «name» := alloc.vec.Vec.new _, chars := 0#u32, align := 16#u64, size := 0#u64, rva := 0#u64, file_off := 0#u64, has_raw := false, initialized_size := none }

def row (out : Std.U32) : Row := (⟨0#u32,0#u32⟩,out,0#u64)

def rows : Slice Row := .from [row 0#u32,row 0#u32,row 1#u32] (by simp; scalar_tac)
def needs : Slice Needs := .from [⟨0#u8,0#u8,true,0#u32,3#u64⟩,⟨4#u8,0#u8,true,0#u32,2#u64⟩,⟨0#u8,0#u8,true,0#u32,1#u64⟩] (by simp; scalar_tac)
def sections : Slice OutSec := .from [section_,section_] (by simp; scalar_tac)

theorem sorted : Sorted 0 rows.val needs.val sections.val := by
  constructor <;> simp [rows,needs,sections,row,out,section_]
  decide

def need : Key → Need
  | .part _ 0 => ⟨3,1,false⟩
  | .part _ 1 => ⟨2,16,false⟩
  | _ => ⟨1,1,false⟩

theorem example_offsets (par : bald_par.Par) : ∃ offs oss, offsets_by_output par rows needs sections = .ok (offs,oss) ∧
    (packed (Key.part 0) rows.val offs.val oss.val).Sound need := by
  obtain ⟨offs,oss,run,laid⟩ := offsets_ok par rows needs sections sorted
  refine ⟨offs,oss,run,packed_sound laid ?_⟩
  -- The alignment of an output section stays.
  have aligns : oss.val.map (·.align.val) = [16,16] := by
    have : ∀ {k cs ns os offs os'}, Laid k cs ns os offs os' → os'.map (·.align.val) = os.map (·.align.val) := by
      intro k cs ns os offs os' h
      induction h with
      | nil => rfl
      | cons _ _ _ grown _ ih => rw [List.map_cons,List.map_cons,ih,grown.1]
    rw [this laid]
    rfl
  refine ⟨fun i j _ _ h => by simpa using h,?_,?_,?_⟩
  · intro j n hn
    match j with
    | 0 | 1 | 2 => cases hn; decide
    | j+3 => simp [needs] at hn
  · intro j n hn
    match j with
    | 0 | 1 | 2 => cases hn; decide
    | j+3 => simp [needs] at hn
  · intro j c n os _ hn hos
    have : os.align.val = 16 := by
      have := List.mem_map_of_mem (f := fun (s : OutSec) => s.align.val) (List.mem_of_getElem? hos)
      simpa [aligns] using this
    rw [this]
    match j with
    | 0 | 1 | 2 => cases hn; decide
    | j+3 => simp [needs] at hn

#print axioms example_offsets
end OffsetsWitness
