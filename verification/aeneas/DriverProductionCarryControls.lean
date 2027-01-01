import DriverProductionCarry
import ObjectModel

/-! Controls on the translated decoders, full tables and named slots. -/
open Aeneas Aeneas.Std Result LinkBytes
namespace bald_input_parse.DriverProductionCarry
open bald_elf_abi (Rela)
open bald_reloc_records (Relocations)
open Relr.Elf.Objects (readInfoAs)

private def late : Rela := ⟨16#u64,4294967298#u64,(-4)#i64⟩
private def early : Rela := ⟨0#u64,8589934593#u64,7#i64⟩
private def full : Relocations := .Full (.from [late,early,late] (by simp; scalar_tac))
private def packed : Relocations := .Compact (.from
  [0xfffc000100004002#u64,0x0007000200000001#u64,0xfffc000100004002#u64] (by simp; scalar_tac))

theorem duplicate_order :
    (entries full).map rela = [rela late,rela early,rela late] ∧
    entries packed = entries full ∧
    (entries full).map rela ≠ [rela early,rela late,rela late] ∧
    (entries full).map rela ≠ [rela late,rela early] := by
  refine ⟨rfl,?_,?_,by simp [full,entries]⟩
  · symm
    rw [← listed]
    simp only [Listed,packed,full,entries,Slice.from_val,bald_elf_crel.decode_compact]
    repeat' constructor
  · intro h
    have bad := congrArg (fun rs : List bald_output_apply_types.bald_elf_abi.Rela =>
      rs.map (fun r => r.r_offset.val)) h
    simp [full,entries,rela,late,early] at bad

theorem packed_end :
    bald_output_apply_types.bald_reloc_records.Relocations.get (table packed) 2#usize = ok (some (rela late)) ∧
    bald_output_apply_types.bald_reloc_records.Relocations.get (table packed) 3#usize = ok none := by
  rw [get,get,duplicate_order.2.1]
  simp [full,entries]

/-- A vacant slot cannot accidentally select table zero, even when that
table is nonempty and deferred lookups exist elsewhere. -/
theorem vacant (t : bald_input_relocations.RelaTables) (i : Std.Usize)
    (zero : t.slots.val[i.val]? = some 0#u32) : rows t i.val = [] := by
  have slot : bald_input_relocations.RelaTables.get t i = ok (.Full (Std.Array.empty _).to_slice) := by
    have h : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U32) t.slots i =
        ok (some 0#u32) := congrArg ok zero
    unfold bald_input_relocations.RelaTables.get
    rw [h,bind_ok]
    simp [lift]
  rw [rows_of slot]
  simp [entries,Std.Array.empty]

/-- Use ObjectModel's cast implementation for arbitrary successful parses. -/
theorem ordinary {τ : Type} [bald_output_apply_types.Foreign τ] (v : Views Sample.World τ)
    {par storage options} {nm : Str} {d : Slice Std.U8} {a f}
    (gnu : options.lld = false)
    (validation : bald_input_storage.LinkStorage.lld_input_validation (σ := Sample.World) storage = ok false)
    (unmarked : Relr.Elf.bytes (bytes d.val) 14 ≠ 2 ∧ Relr.Elf.bytes (bytes d.val) 15 ≠ 1)
    (run : object_file (σ := Sample.World) par storage nm d options = ok (.Ok (some a)))
    (read : readInfoAs 8 1 (bytes d.val) = .ok f) :
    BaldStage.Reads (materialize v a) (bytes d.val) f :=
  reads v Sample.layouts Sample.relas gnu validation unmarked run read

#print axioms duplicate_order
#print axioms packed_end
#print axioms vacant
#print axioms ordinary
end bald_input_parse.DriverProductionCarry
