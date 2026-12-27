import DriverBindNumberingCalls

/-! A nonempty file with one eligible original occurrence in shard zero. -/
open Aeneas Aeneas.Std Result bald_resolve_names
open bald_resolve_shards.bald_resolve_occ (Occ)
namespace DriverBindNumbering
open bald_resolve_shards
open ShardSymbols.Insts.Bald_resolve_namesNumberSymbols

private def item : Slice Occ := Slice.from [⟨3#u32,2#u32,(12#u64,id)⟩] (by scalar_tac)

private def offsets : Std.Array Std.U32 17#usize :=
  Array.make 17#usize (0#u32 :: List.replicate 16 1#u32) (by simp)

private def examplePhase : Phase1 :=
  ⟨⟨Slice.from [(item,offsets)] (by scalar_tac),
    Slice.from [alloc.vec.Vec.new _] (by scalar_tac), Slice.from [1#u16] (by scalar_tac)⟩,
   none,none⟩

private def seed := symbols examplePhase 0 false
private def opened : Walk := ⟨0#usize,item,0,1,fun _ => none⟩
private def written : Walk := { opened with got := Function.update opened.got (0,0) (some 0) }

private theorem top : bald_resolve_occ.OccNameLength.KEYED = ok 2147483648#u32 := by
  unfold bald_resolve_occ.OccNameLength.KEYED
  rfl

private theorem marker : bald_resolve_occ.OccNameLength.WRAPPED = ok 2147483647#u32 := by
  unfold bald_resolve_occ.OccNameLength.WRAPPED
  rfl

private theorem visit :
    (callbacks seed).enter initial 0#usize = ok ((0#usize,1#usize),opened) := by
  have zero : index 0 = 0#usize := UScalar.eq_of_val_eq (shard_index (by decide))
  simp [callbacks,enter,view,seed,symbols,initial,opened,examplePhase,Slice.index_usize,zero]
  simp [lift,Array.index_usize,offsets,Array.make]
  obtain ⟨z,add,wrap,val⟩ := Straight.plusSize 0#usize 1#usize (by scalar_tac)
  have z1 : z = 1#usize := UScalar.eq_of_val_eq val
  subst z
  obtain ⟨bit,shift,bval,_⟩ := Straight.result (U16.ShiftLeft_spec 1#u16 0#usize (by scalar_tac))
  have b1 : bit = 1#u16 := UScalar.eq_of_val_eq (by rw [bval]; simp [U16.size,U16.numBits])
  subst bit
  have mask : Std.U16.wrapping_shl 1#u16 (UScalar.cast .U32 0#usize) = 1#u16 := by
    apply UScalar.eq_of_val_eq
    simp [Std.U16.wrapping_shl,UScalar.wrapping_shl,UScalar.cast_val_eq]
    rfl
  clear bval val
  have rem : 1 % Std.Usize.size = 1 := by
    rcases System.Platform.numBits_eq with e|e <;> simp [Std.Usize.size,Std.Usize.numBits,e]
  simp [*,core.slice.index.SliceIndexRangeUsizeSlice.index,item,List.slice,UScalar.cast_val_eq]
  exact UScalar.eq_of_val_eq (by simp)

private theorem read :
    (callbacks seed).identity opened 0#usize = ok (some (12#u64,2#u32)) := by
  simp [callbacks,identity,view,seed,symbols,opened,examplePhase,Slice.index_usize,item]
  simp [Occ.keyed,Occ.name,bald_resolve_occ.OccNameLength.original_len,top,marker,lift]
  have small : (2#u32 &&& (⟨2147483647#32⟩ : Std.U32)) = 2#u32 := by decide
  simp [small,core.sync.atomic.AtomicU64Align8U64.load]
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq,UScalar.cast_val_eq]
  rcases System.Platform.numBits_eq with e|e <;> simp [e]

private theorem record :
    (callbacks seed).number opened 0#usize 0#u32 = ok written := by
  simp [callbacks,ShardSymbols.Insts.Bald_resolve_namesNumberSymbols.number,
    view,seed,symbols,opened,examplePhase,Slice.index_usize,item]
  simp [Occ.set_local,bald_resolve_occ.OccNameLength.original_len,top,marker,lift]
  have small : (2#u32 &&& (⟨2147483647#32⟩ : Std.U32)) = 2#u32 := by decide
  have shifted := Straight.shl (core.convert.num.FromU64U32.from 0#u32) 32#i32 (by decide)
  simp [*,core.sync.atomic.AtomicU64Align8U64.store]
  rfl

private def empty := with_capacity_in 0#usize ()
private def inserted : Shard Unit :=
  { empty with entries := Function.update empty.entries (12#u64,2#u32) (some 0#u32) }

private theorem one_name :
    number.number_name (callbacks seed) shardNames opened empty 0#usize 0#u32 0#u32 =
      ok (written,inserted,1#u32) := by
  obtain ⟨a,z,v⟩ := plus 0#u32 0#u32 (by decide)
  obtain ⟨b,o,u⟩ := plus 0#u32 1#u32 (by decide)
  have av : a = 0#u32 := UScalar.eq_of_val_eq v
  have bv : b = 1#u32 := UScalar.eq_of_val_eq u
  rw [av] at z
  rw [bv] at o
  have vacant : empty.entries (12#u64,2#u32) = none := rfl
  simp only [number.number_name,read,bind_ok,shardNames,vacant,z,o,uncurry,record]
  rfl

private theorem one_run :
    number.number_names (callbacks seed) shardNames initial empty 1#usize 0#u32 =
      ok (1#u32,written,inserted) := by
  obtain ⟨j,val,step⟩ := LoopRounds.number 0#usize 1#usize (by decide)
  rw [show j = 1#usize from UScalar.eq_of_val_eq val] at step
  have stop := LoopRounds.noNumber 1#usize 1#usize (by decide)
  have inside : number.number_names_loop0_loop0 (callbacks seed) shardNames
      ⟨0#usize,1#usize⟩ opened empty 0#u32 0#u32 = ok (written,inserted,1#u32) := by
    rw [number.number_names_loop0_loop0,loop.eq_1]
    simp only [number.number_names_loop0_loop0.body,step,bind_ok,one_name,uncurry]
    apply LoopRounds.last
    simp [stop]
  rw [number.number_names,number.number_names_loop0,loop.eq_1]
  simp only [number.number_names_loop0.body,step,bind_ok,visit,uncurry,inside]
  apply LoopRounds.last
  simp [stop]

theorem single :
    number.number_names methods shardNames seed empty 1#usize 0#u32 =
      ok (1#u32,view seed written,inserted) ∧
    written.got (0,0) = some 0 ∧ lookup inserted (12#u64,2#u32) = some 0 := by
  exact ⟨number_names one_run,by simp [written],by simp [lookup,inserted]⟩

#print axioms single
end DriverBindNumbering
