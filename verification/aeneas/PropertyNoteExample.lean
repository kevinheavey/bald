import PropertyNote
import LinkBytes

/-! A program whose note gives IBT and SHSTK, and the level of x86-64 that it needs, meets the hypotheses of `PropertyNote`. -/
-- `sum'` is for the build without overflow checks.
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result
open bald_output_content bald_output_notes PropertyNote
namespace PropertyNoteExample

def section_ : bald_layout_merge_types.OutputSection :=
  { «name» := Slice.new _, flags := 2#u64, sh_type := 7#u32, script_command := none, align := 8#u64,
    size := 48#u64, entsize := 0#u64, addr := 64#u64, lma := 64#u64, offset := 64#u64, rank := 0#u16, mbind_node := 0#u16,
    inputs := 0#u8, script_name_primary := false, backend_metadata := 0#u8, script_input_policy := 0#u8 }

/-- The linker's own bytes start at the start of each section. -/
def nothing : Slice (bald_layout_merge_types.OutputSectionId × Std.U64 × Std.U64) := .from [] (by simp)

def places : Places := ⟨.from [section_] (by simp; scalar_tac),nothing⟩

def property (kind value : Std.U32) : Property := ⟨kind,value,0#u32,.Word,0#u64⟩

def merged : Slice Property := .from [property 0xc0000002#u32 3#u32,property 0xc0008002#u32 1#u32] (by simp; scalar_tac)

/-- One loaded segment, and the two headers for the note. -/
def view : SystemLink.View :=
  let note (kind : Nat) : Relr.Mapping.Segment := {kind, offset := 64, vaddr := 64, filesz := 48, memsz := 48}
  let load : Relr.Mapping.Segment := {kind := 1, offset := 0, vaddr := 0, filesz := 112, memsz := 112}
  { machine := .x86, kind := 3, start := 0, segments := [load,note 4,note 0x6474e553], access := [(load,4,4096),(note 4,4,8),(note 0x6474e553,4,8)],
    physical := [], tags := [], interp := none, entries := [], sites := {}, versions := [], optional := [], own := [] }

theorem found : Places.find places 0#u32 = ok (some 64#usize) := by
  have none_ : own_start nothing 0#u32 = ok 0#u64 := by
    unfold own_start own_start_loop
    rw [FileParts.iter,bind_ok]
    exact LoopRounds.last (by simp only [own_start_loop.body,LoopRounds.noItem nothing 0 (by simp [nothing]),bind_ok,uncurry_apply_pair])
  have one : Slice.index_usize places.outsecs (UScalar.cast .Usize (0#u32 : Std.U32)) = ok section_ := by
    unfold Slice.index_usize
    rw [Slice.getElem?_Usize_eq]
    simp [places]
  obtain ⟨z,sum,sum',is⟩ := Straight.plus64 64#u64 0#u64 (by change 64+0 ≤ _; scalar_tac)
  have cast : (UScalar.cast .Usize z : Std.Usize) = 64#usize := UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq,is]; exact Nat.mod_eq_of_lt (by scalar_tac))
  unfold Places.find note_offset
  simp only [bald_layout_merge_types.OutputSectionId.index,bind_ok,one,bald_layout_merge_types.OutputSection.is_nobits,
    bald_address_domains.FileOffset.get,show places.own = nothing from rfl,none_,lift]
  simp only [section_,sum,sum',bind_ok,cast]
  simp [bald_elf_types.SHT_NOBITS]

theorem placed (pre l : Bytes) : At (LinkBytes.bytes (pre++l)) pre.length l := by
  intro i lt
  have h : pre.length+i < (LinkBytes.bytes (pre++l)).size := by simp; omega
  simp only [Relr.Elf.bytes,h,↓reduceDIte]
  change ((LinkBytes.bytes (pre++l)).data[pre.length+i]).toNat = _
  simp [LinkBytes.bytes,LinkBytes.raw]

theorem example_seen : ∃ w b, properties_note .X86_64 places (some ⟨0#u32,merged⟩) = ok (some (64#usize,w)) ∧ At b 64 w.val ∧ DriverGNUProperties.Evidence b view 3 := by
  have is : merged.val = [property 0xc0000002#u32 3#u32,property 0xc0008002#u32 1#u32] := by simp [merged]
  have all : total merged.val = 32 := by rw [is]; rfl
  obtain ⟨w,run,long,seen⟩ := note_seen places 0#u32 merged 64#usize found (by rw [all]; decide)
    (by rw [is]; intro p mem _; simp at mem; rcases mem with rfl | rfl <;> rfl)
  rw [all] at long
  let pre : Bytes := List.replicate 64 0#u8
  have at_ : At (LinkBytes.bytes (pre++w.val)) 64 w.val := by simpa [pre] using placed pre w.val
  have size : (LinkBytes.bytes (pre++w.val)).size = 112 := by simp [pre]; omega
  refine ⟨w,_,run,at_,?_⟩
  have three : promised merged.val = 3 := by rw [is]; decide +kernel
  rw [← three]
  refine seen _ view {kind := 0x6474e553, offset := 64, vaddr := 64, filesz := 48, memsz := 48} 4 at_ (by decide +kernel) ?_ (by rw [long]) ?_
  · unfold SystemLink.View.offset
    rw [size]; decide +kernel
  · exact ⟨_,4,List.mem_cons_of_mem _ List.mem_cons_self,rfl,Nat.le_refl _,Nat.le_refl _⟩

#print axioms example_seen
end PropertyNoteExample
