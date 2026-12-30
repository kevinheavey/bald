import PackedSlots

/-! A name for which the assumptions of `PackedSlots.partition` hold: its address 0x1000 moves with the file, and its word is at 0x1010. -/
open Aeneas Aeneas.Std Result
namespace PackedSlotsExample

instance : bald_relr_collect.Foreign Unit := by constructor <;> exact Unit
instance : bald_relr_collect.Calls Unit := by constructor <;> (intros; first | exact ok none | exact ok false | exact ok 0#u8 | exact fail .panic)
-- Which foreign types and functions there are depends on the rest of the workspace.
set_option linter.unusedTactic false in
instance : bald_output_dyn_records.Foreign Unit := by
  constructor
  all_goals intros
  all_goals exact Unit
set_option linter.unusedTactic false in
instance : bald_output_dyn_records.Calls Unit := by constructor <;> (intros; first | exact ok none | exact ok false | exact ok 0#u8 | exact ok 0#u64 | exact ok (.Ok none) | exact fail .panic)

/-- Every table is empty, every number zero and every condition false. -/
macro "blank" : tactic => `(tactic| repeat' first
  | exact () | exact false | exact 0#u64 | exact 0#u32 | exact 0#u16 | exact 0#u8 | exact 0#usize | exact none
  | exact alloc.vec.Vec.new _ | exact Slice.from [] (by simp) | exact "" | exact Array.repeat _ (0#u64) | exact Array.repeat _ (0#u32)
  | exact Array.repeat _ none | exact id | constructor!)

def flags : Slice Std.U8 := .from [4#u8] (by scalar_tac)

def table : bald_relr_collect.GotSlots (σ := Unit) where
  arch := .X86_64
  got := ⟨⟨[]⟩,none,alloc.vec.Vec.new _,0#u64,8#u64,0#u64,false,false,0#u32,none,none⟩
  files := .from [] (by simp)
  flags := flags
  iplt := ⟨⟨[]⟩,alloc.vec.Vec.new _,⟨[]⟩,⟨[]⟩⟩
  imports := .Sparse ⟨[]⟩
  tags := ()
  resolution := ()

def ordinary : bald_output_dyn_records.got.Slots (σ := Unit) where
  arch := .X86_64
  got := ⟨⟨[]⟩,none,alloc.vec.Vec.new _,0#u64,8#u64,0#u64,false,false,0#u32,none,none⟩
  files := .from [] (by simp)
  symbols := .from [] (by simp)
  globals := .from [0x1000#u64] (by scalar_tac)
  flags := flags
  iplt := ⟨⟨[]⟩,alloc.vec.Vec.new _,⟨[]⟩,⟨[]⟩⟩
  placements := .from [] (by simp)
  merged := (.from [] (by simp),.from [] (by simp))
  imports := .Sparse ⟨[]⟩
  packed := true
  tags := ()
  resolution := by blank

/-- **The packed table has the word**, and there is no ordinary relocation for it. -/
theorem example_partition : ∃ a : Std.U64, a.val = 0x1010 ∧ ordinary.recorded (.Addr (.Global 0#u32)) = ok (.Ok none) ∧ table.site (.Addr (.Global 0#u32)) (0x1000#u64,16#u64) = ok (some a) := by
  have value : ordinary.globals.get 0#u32 = ok 0x1000#u64 := by
    simp [ordinary,bald_output_dyn_records.bald_resolve_types.GlobalValues.get,bald_output_dyn_records.bald_input_types.GlobalId.index,core.slice.Slice.get,core.slice.index.Usize.get,
      alloc.vec.Vec.deref]
  have both := PackedSlots.partition (s := table) (o := ordinary) (entry := .Addr (.Global 0#u32)) (entry' := .Addr (.Global 0#u32)) (t := .Global 0#u32) (t' := .Global 0#u32) (value := 0x1000#u64) (addend := 0#i64) (merged := none)
    (size := none) (base := 0x1000#u64) (offset := 16#u64) ⟨rfl,rfl⟩ ⟨by rfl,by rfl⟩ ⟨⟨false,4#u8,by rfl,by simp [table,flags],by decide⟩,⟨false,4#u8,by rfl,by simp [ordinary,flags],value,by decide⟩⟩
    ⟨rfl,rfl⟩ rfl rfl (by decide)
  rcases both with ⟨_,run,_⟩ | done
  · have none_ := GotRecords.recorded (s := ordinary) (entry := .Addr (.Global 0#u32)) (t := .Global 0#u32) (value := 0x1000#u64) (moves := true) (addend := 0#i64) (merged := none) (size := none) rfl (by rfl)
      ⟨false,4#u8,by rfl,by simp [ordinary,flags],value,by decide⟩ rfl rfl
    have same := run.symm.trans none_
    simp only [Result.ok.injEq,core.result.Result.Ok.injEq] at same
    cases same
  · exact done

#print axioms example_partition
end PackedSlotsExample
