import GotFilled
import GotLibrary
import GotStoresExample

/-! The small library of `GotLibrary` has all that the theorems of `GotFilled` ask for. -/
open Aeneas Aeneas.Std Result
open SystemLink SystemLink.Meaning SystemLink.Stages GotFilled GotLibrary
namespace GotFilledExample

/-! ## What Bald knows -/

/-- `t` has no flag. The address of `x` moves with the file. -/
def flags : Slice Std.U8 := .from [0#u8,4#u8] (by scalar_tac)

/-- What stores the numbers. `t` is at 0x11e0, and `x` at 0x1208. -/
def slots : GotStores.Slots Unit := {GotStoresExample.slots with
  resolution := {GotStoresExample.names with values := .from [0x11e0#u64,0x1208#u64] (by scalar_tac)}
  flags := flags
  module := ⟨true,true,0x11d8#u64,0#u64,0#u64⟩}

-- Which foreign types and functions there are depends on the rest of the workspace.
set_option linter.unusedTactic false in
instance : bald_output_dyn_records.Foreign Unit := by
  constructor
  all_goals intros
  all_goals exact Unit
set_option linter.unusedTactic false in
instance : bald_output_dyn_records.Calls Unit := by
  constructor
  all_goals first
    | exact fun (_ : bald_output_dyn_records.bald_got_key.GotTarget) _ _ => ok 0x11e0#u64
    | exact fun _ _ (_ : bald_output_dyn_records.bald_got_key.GotTarget) => ok false
    | exact fun _ _ _ (_ : bald_output_dyn_records.bald_input_types.InputSymbolId) => ok none
    | exact fun _ _ _ (_ : bald_output_dyn_records.bald_input_types.GlobalId) => ok none
    | exact fun _ _ _ (_ : bald_output_dyn_records.bald_got_key.GotTarget × Std.I64) => ok (.Ok none)
    | intros; exact fail .panic

/-- Every table is empty, every number zero and every condition false. -/
macro "blank" : tactic => `(tactic| repeat' first
  | exact () | exact false | exact 0#u64 | exact 0#u32 | exact 0#u16 | exact 0#u8 | exact 0#usize | exact none
  | exact alloc.vec.Vec.new _ | exact Slice.from [] (by simp) | exact "" | exact Array.repeat _ (0#u64) | exact Array.repeat _ (0#u32)
  | exact Array.repeat _ none | exact id | constructor!)

/-- What writes the relocations. -/
def records : TlsRecords.Slots Unit where
  got := ⟨⟨[]⟩,none,alloc.vec.Vec.new _,0#u64,8#u64,0#u64,false,false,0#u32,none,none⟩
  flags := flags
  dynsyms := .Sparse ⟨[]⟩
  resolution := by blank
  symbols := .from [] (by simp)
  module := ⟨true,true,0x11d8#u64,0#u64,0#u64⟩
  kinds := ⟨18#u32,16#u32,17#u32,36#u32⟩
  plt := false
  apart := false

theorem t_is : GotStores.Is slots (.Own 0x11e0#u64) (.Global 0#u32) := by
  have at_ : GotStores.Address slots 0x11e0#u64 (.Global 0#u32) := ⟨GotStoresExample.called,by simp [slots,GotStoresExample.names],by simp [GotStoresExample.called],
    by simp [slots,bald_output_content_tables.bald_resolve_types.GlobalValues.get,bald_output_content_tables.bald_input_types.GlobalId.index,core.slice.Slice.get,core.slice.index.Usize.get,
      alloc.vec.Vec.deref]⟩
  exact ⟨0#u8,by simp [slots,flags],by rw [ite_eq_right (by decide)]; exact ⟨GotStoresExample.called,by simp [slots,GotStoresExample.names],_,rfl,at_⟩⟩

theorem x_at : GotStores.Address slots 0x1208#u64 (.Global 1#u32) := ⟨GotStoresExample.called,by simp [slots,GotStoresExample.names],by simp [GotStoresExample.called],
  by simp [slots,bald_output_content_tables.bald_resolve_types.GlobalValues.get,bald_output_content_tables.bald_input_types.GlobalId.index,core.slice.Slice.get,core.slice.index.Usize.get,
    alloc.vec.Vec.deref]⟩

/-- What writes the relocations for addresses, or leaves them to the packed table. -/
def moving : bald_output_dyn_records.got.Slots (σ := Unit) where
  arch := .X86_64
  got := records.got
  files := .from [] (by simp)
  symbols := .from [] (by simp)
  globals := .from [0x11e0#u64,0x1208#u64] (by scalar_tac)
  flags := flags
  iplt := ⟨⟨[]⟩,alloc.vec.Vec.new _,⟨[]⟩,⟨[]⟩⟩
  placements := .from [] (by simp)
  merged := (.from [] (by simp),.from [] (by simp))
  imports := .Sparse ⟨[]⟩
  packed := true
  tags := ()
  resolution := by blank

theorem x_moves : GotRecords.Finds moving 0x1208#u64 true (.Global 1#u32) :=
  ⟨false,4#u8,by rfl,by simp [moving,flags],by simp [moving,bald_output_dyn_records.bald_resolve_types.GlobalValues.get,bald_output_dyn_records.bald_input_types.GlobalId.index,core.slice.Slice.get,
    core.slice.index.Usize.get,alloc.vec.Vec.deref],by decide⟩

theorem t_at : TlsRecords.At records (.Global 0#u32) (.here 0x11e0#u64) := by
  have one : bald_output_dyn_records.bald_reloc_scan.GF_INTERPOSABLE = ok 1#u8 := by unfold bald_output_dyn_records.bald_reloc_scan.GF_INTERPOSABLE; rfl
  refine ⟨?_,rfl⟩
  simp [bald_output_dyn_records.bald_reloc.got_target_dynsym,records,bald_output_dyn_records.bald_input_types.GlobalId.index,one,core.bool.Bool.then,lift,show flags.index_usize (UScalar.cast .Usize 0#u32) = ok 0#u8 from GotStores.index (by simp [flags])]

/-- **The words of the library hold what they are for**: two that the loader writes by the relocations of Bald, a number that Bald stores, and an
address that Bald stores and the packed table names. -/
theorem example_filled : ∃ c : Case, File.open c.bytes none = .ok c.file ∧ c.shared = true ∧ Same slots records c ∧ Meant slots records c 0 (.Global 0#u32) (.Global 0#u32) ∧
    Spots.holds c .threadOffset 0 0x11e8 = true ∧ Spots.holds c .general 0 0x11f0 = true ∧ Packed slots c (.Global 1#u32) 0x1200 ∧ Spots.holds c .address 1 0x1200 = true := by
  obtain ⟨f,opened,own,all⟩ := opens
  obtain ⟨machine,entries,block,word,table⟩ := reads all
  have by_ := @listed f all
  have number_ := stays own all
  have block_ : (case f).block.1 = 0x11d8 := by unfold Case.block; rw [show (case f).view.template = _ from block]; rfl
  have same : Same slots records (case f) := ⟨machine,⟨rfl,rfl⟩,rfl,nofun,⟨block_,rfl⟩,nofun,rfl,⟨rfl,rfl,rfl,rfl⟩,rfl⟩
  have owns : (case f).owns 0 0x11e0 0 = true := by
    unfold Case.owns
    rw [show (case f).place 0 = .inside 0 1 8 from rfl,show (case f).view.template = _ from block]
    exact stands (k := 0) (n := 1) (o := 8) (a := 0x11e0) (by decide)
  have meant : Meant slots records (case f) 0 (.Global 0#u32) (.Global 0#u32) := .inr (.inl ⟨0x11e0#u64,by rw [show (0x11e0#u64 : Std.U64).val = 0x11e0 from rfl]; exact owns,t_is,t_at⟩)
  have put1 : GotStores.Put slots (case f) (.TpOff (.Global 0#u32)) 0x11e8 := by
    exact GotStores.put_of (GotStores.left (s := slots) (entry := .TpOff (.Global 0#u32)) rfl) nofun nofun
  have list1 : Listed records (case f) (.TpOff (.Global 0#u32)) 0x11e8 := by
    refine listed_of (TlsRecords.offset (s := records) (entry := .TpOff (.Global 0#u32)) (a := 0#i64) rfl (.inl ⟨_,rfl⟩) (by rfl) t_at) (has_of (by_ (a := 0x11e8) (code := 18) (addend := 8) (by decide)) (by rfl) (by decide +kernel)) nofun
  have put2 : GotStores.Put slots (case f) (.TlsIndex (.Global 0#u32)) 0x11f0 := by
    exact GotStores.put_of (GotStores.pair t_is (x := .Loaded .Module 0#u64) (y := .Stored (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub 0x11e0#u64 0x11d8#u64) 0#u64))
      (by simp [bald_output_content_tables.bald_got_types.words.Module.index,bald_output_content_tables.bald_got_types.words.Module.number,slots,lift])) nofun (by rintro _ ⟨⟩; exact number_)
  have list2 : Listed records (case f) (.TlsIndex (.Global 0#u32)) 0x11f0 := by
    refine listed_of (TlsRecords.pair (s := records) (t := .Global 0#u32) rfl t_at) (has_of (by_ (a := 0x11f0) (code := 16) (addend := 0) (by decide)) (by rfl) (by decide +kernel)) nofun
  have packed : Packed slots (case f) (.Global 1#u32) 0x1200 := by
    refine ⟨fun n rest gives => ?_,?_,fun x other _ => ?_⟩
    · have gives' := GotStores.address (s := slots) (entry := .Addr (.Global 1#u32)) (b := false) (merged := none) trivial (by rfl) rfl x_at rfl (fun h => (h rfl).elim) (fun _ => rfl)
      simp only [Bool.false_eq_true,ite_false,Option.getD_none,GotStores.plus_zero] at gives'
      obtain rfl : (0x1208#u64 : Std.U64) = n := Option.some.inj (GotStores.gives_same gives' gives).1
      unfold Case.number Case.near
      rw [show (case f).bytes = bytes from own,show (case f).view.offset bytes 0x1200 8 = _ from word]
      decide +kernel
    · obtain ⟨_,packed,main,jumps,tables⟩ := FileRows.tables opened
      split at table
      · rename_i t read
        exact ⟨none,packed,main,jumps,t,[0x1200],by rw [show (case f).bytes = bytes from own]; exact tables,by rw [show (case f).bytes = bytes from own]; exact read,by rw [show (case f).bytes = bytes from own]; exact eq_of_beq table,List.mem_cons_self⟩
      · cases table
    · rw [show (case f).view.entries = _ from entries] at other
      simp only [List.mem_cons,List.not_mem_nil,or_false] at other
      rcases other with rfl | rfl | rfl <;> decide
  have x_filled : Spots.holds (case f) .address 1 0x1200 = true :=
    address_filled (s := slots) (o := moving) (t := .Global 1#u32) machine rfl x_moves rfl rfl (fun m run => by
      have run' := GotRecords.recorded (s := moving) (entry := .Addr (.Global 1#u32)) (addend := 0#i64) (merged := none) (size := none) rfl (by rfl) x_moves rfl rfl
      have none_ := run.symm.trans run'
      simp only [Result.ok.injEq,core.result.Result.Ok.injEq] at none_
      cases none_) (fun _ => ⟨rfl,x_at,rfl,packed⟩) (by unfold Case.immobile; rw [show (case f).place 1 = .inside 0 2 0 from rfl]; simp)
      (stands (k := 1) (n := 2) (o := 0) (a := 0x1208) (by decide)) (.inl ⟨0,2,0,rfl⟩)
  exact ⟨case f,by rw [show (case f).bytes = bytes from own]; exact opened,rfl,same,meant,offset_filled same meant put1 list1,pair_filled same meant put2 list2,packed,x_filled⟩

#print axioms example_filled
end GotFilledExample
