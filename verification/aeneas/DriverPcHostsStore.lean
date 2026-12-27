import StoreInput

/-! Success and the complete updated output record for a byte-aligned
GNU x86-64 input joining a section of the same type and permissions. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_serial
open bald_layout_merge_types (OutputSection)
namespace DriverPcHosts

theorem storeExact (old : OutputSection) (x : StoreInput.Item)
    (flags : x.flags = 3#u64 ∨ x.flags = 6#u64) (same : old.flags = x.flags)
    (oldEnt : old.entsize = 0#u64) (ent : x.entsize = 0#u64)
    (oldAlign : old.align = 1#u64) (align : x.align = 1#u64)
    (kind : old.sh_type = x.kind) (fit : old.size.val + x.room.val < 2^64) :
    store old x.stored 62#u16 false false = ok (.Ok old.size,
      {old with size := Std.U64.wrapping_add old.size x.room, inputs := old.inputs ||| 1#u8}) := by
  let mid := {old with inputs := old.inputs ||| 1#u8}
  obtain ⟨a,w,ex,tls,merge,strings⟩ := StoreInput.flag_values
  have add : bald_layout_bin_types.flags.add old x.flags x.entsize 62#u16 false false = ok mid := by
    unfold bald_layout_bin_types.flags.add mid
    simp only [a,w,ex,tls,lift,bind_ok,Bool.false_eq_true,↓reduceIte,
      bald_output_section_bits.HostedInputs.add_ordinary,same,ent,oldEnt]
    have off : (x.flags &&& 16#u64 != 0#u64) = false := by
      rcases flags with f|f <;> rw [f] <;> decide
    simp only [global_simps,bald_layout_bin_types.flags.add_elements,merge,strings,off,bne_self_eq_false,lift,bind_ok,
      Bool.false_eq_true,↓reduceIte,uncurry_apply_pair]
    rcases flags with f|f <;> rw [f] <;> rfl
  have clear : ((old.flags ^^^ x.flags) &&& 1024#u64 != 0#u64) = false := by
    rw [same]
    rcases flags with f|f <;> rw [f] <;> decide
  obtain ⟨r,new,run,spec⟩ := SectionAppend.append_exact mid x.kind x.align x.room x.power
  have one : x.align.val = 1 := by rw [align]; rfl
  have start : RunPacking.up x.align.val mid.size.val = old.size.val := by
    simp [one,RunPacking.up,mid]
  rw [ite_eq_left ⟨by rw [one]; change old.size.val + (1-1) < _; omega,
    by rw [start]; exact fit⟩] at spec
  obtain ⟨off,rfl,placed⟩ := spec
  have offset : off = old.size := UScalar.eq_of_val_eq (placed.start.trans start)
  obtain ⟨_,_,wrap,sum⟩ := Straight.plus64 old.size x.room (by scalar_tac)
  have size : new.size = Std.U64.wrapping_add old.size x.room :=
    UScalar.eq_of_val_eq (by rw [placed.size,offset,wrap,sum])
  have keep : new.sh_type = old.sh_type := by rw [placed.kind,← kind]; simp [mid]
  have power : new.align = old.align := UScalar.eq_of_val_eq (by
    rw [placed.align]
    change max old.align.val x.align.val = old.align.val
    rw [oldAlign,align,max_self])
  rw [placed.rest,keep,power,size] at run
  simp only [store,StoreInput.Item.stored,tls,lift,bind_ok,clear,Bool.false_eq_true,↓reduceIte,
    add,run,offset,uncurry_apply_pair,core.result.Result.map_err]
  rfl

#print axioms storeExact
end DriverPcHosts
