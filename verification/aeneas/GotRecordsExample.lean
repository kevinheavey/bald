import GotLibrary
import GotRecords

/-! The word with an address in the library of `GotLibrary` has all that `GotRecords.moved` asks for: name 1 is at 0x1208, its word at 0x1200 is in the packed table, and Bald writes no other
relocation for it. -/
open Aeneas Aeneas.Std Result bald_output_dyn_records bald_output_dyn_records.bald_got_key
open SystemLink SystemLink.Meaning SystemLink.Stages
namespace GotRecordsExample

instance : Foreign Unit := by constructor <;> exact Unit
instance : Calls Unit := ⟨fun _ _ => fail .panic,fun _ _ _ _ => ok none,fun _ _ _ _ => ok none,fun _ _ => fail .panic,fun _ _ _ => ok false,fail .panic,
  fun _ _ _ => fail .panic,fun _ _ _ _ => ok (.Ok none)⟩

/-- The address of name 1 moves with the file. -/
def slots : got.Slots (σ := Unit) where
  arch := .X86_64
  got := ⟨⟨[]⟩,none,alloc.vec.Vec.new _,0#u64,8#u64,0#u64,false,false,0#u32,none,none⟩
  files := .from [] (by simp)
  symbols := .from [] (by simp)
  globals := .from [0x11e0#u64,0x1208#u64] (by scalar_tac)
  flags := .from [0#u8,4#u8] (by scalar_tac)
  iplt := ⟨⟨[]⟩,alloc.vec.Vec.new _,⟨[]⟩,⟨[]⟩⟩
  placements := .from [] (by simp)
  merged := (.from [] (by simp),.from [] (by simp))
  imports := .Sparse ⟨[]⟩
  packed := true
  tags := ()
  resolution := ()

theorem x_moves : GotRecords.Finds slots 0x1208#u64 true (.Global 1#u32) :=
  ⟨false,4#u8,by rfl,by simp [slots],by simp [slots,bald_resolve_types.GlobalValues.get,bald_input_types.GlobalId.index,core.slice.Slice.get,core.slice.index.Usize.get,alloc.vec.Vec.deref],by decide⟩

theorem example_moved : ∃ c : Case, File.open c.bytes none = .ok c.file ∧ c.shared = true ∧ slots.recorded (.Addr (.Global 1#u32)) = ok (.Ok none) ∧ Spots.holds c .address 1 0x1200 = true := by
  obtain ⟨f,opened,own,all⟩ := GotLibrary.opens
  have run : slots.recorded (.Addr (.Global 1#u32)) = ok (.Ok none) :=
    GotRecords.recorded (addend := 0#i64) (merged := none) (size := none) rfl (by rfl) x_moves rfl rfl
  refine ⟨GotLibrary.case f,by rw [show (GotLibrary.case f).bytes = GotLibrary.bytes from own]; exact opened,rfl,run,?_⟩
  refine GotRecords.moved (value := 0x1208#u64) (size := none) rfl x_moves rfl rfl (GotLibrary.reads all).1 (fun n own => ?_) (fun _ => GotLibrary.listed all (by decide))
    (by unfold Case.immobile; rw [show (GotLibrary.case f).place 1 = .inside 0 2 0 from rfl]; simp) (GotLibrary.stands (k := 1) (n := 2) (o := 0) (a := 0x1208) (by decide)) (.inl ⟨0,2,0,rfl⟩)
  have same := run.symm.trans own
  simp only [Result.ok.injEq,core.result.Result.Ok.injEq] at same
  cases same

#print axioms example_moved
end GotRecordsExample
