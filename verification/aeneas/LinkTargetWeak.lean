import LinkReserved
import LinkTarget
import RelrOctets

/-! The actual weak zero path also tests reserved linker symbols,
the frame header symbol, and synthesized section boundaries. -/
open Aeneas Aeneas.Std Result
open bald_elf_replace_resolve
namespace LinkReference.Binding
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def Empty (q : Query) : Prop :=
  q.imports.preemptible q.context.imports q.key = ok none ∧
  q.changed.named q.context.changed q.key = ok none ∧
  q.globals.named q.context.globals q.key = ok none ∧
  q.imports.get q.context.imports q.key = ok none

open LinkReserved

def weakResult (s : Sym) (key : Bytes) : Result Reply := do
  if bindOf s = 2#u8 ∧ s.shndx = 0#u32 then
    let reserved ← bald_elf_reserved_symbols.is_linker_defined key
    if reserved || special (key.val.map UScalar.val) then ok (.Err .Missing) else ok (.Ok zero)
  else ok (.Err .Missing)

private theorem neBytes {n : Std.Usize} (s : Bytes) (a : Std.Array Std.U8 n) :
    core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqArray n core.cmp.PartialEqU8)
      s a = ok (!(s.val.map UScalar.val == a.val.map UScalar.val)) := by
  have eq : s.val.map UScalar.val = a.val.map UScalar.val ↔ s.val = a.val := by
    exact List.map_inj_right (fun _ _ h => UScalar.eq_of_val_eq h)
  simp [core.cmp.impls.PartialEqShared.ne,
    core.array.equality.SliceArray.ne,Relr.Extracted.equalBytes]
  apply Bool.eq_iff_iff.mpr
  simp [eq]

private theorem undef_code :
    lift (core.convert.num.FromU32U16.from bald_elf_types.SHN_UNDEF) = ok 0#u32 := by
  rw [bald_elf_types.SHN_UNDEF]
  rfl

theorem fallback {q : Query} {s : Sym} (sym : External s) (empty : Empty q) :
    q.run s = weakResult s q.key := by
  obtain ⟨preempt,own,image,absent⟩ := empty
  enter_lookup sym preempt
  simp only [own,bind_ok,image,absent,bald_elf_types.STB_WEAK,undef_code,weakResult]
  split
  case isFalse h => simp [h]
  rename_i weak
  split
  case isFalse h => simp [h]
  rename_i undef
  rw [ite_eq_left ⟨weak,undef⟩]
  simp only [neBytes,lift,bind_ok,core.slice.Slice.starts_with_u8,defaults]
  congr 1
  funext reserved
  change (if reserved then ok (core.result.Result.Err TargetError.Missing : Reply) else
    if !(q.key.val.map UScalar.val == ascii "__GNU_EH_FRAME_HDR") then
      if (ascii "__start_").isPrefixOf (q.key.val.map UScalar.val) then ok (.Err .Missing)
      else if (ascii "__stop_").isPrefixOf (q.key.val.map UScalar.val) then ok (.Err .Missing)
      else ok (.Ok zero)
    else ok (.Err .Missing)) = _
  unfold special
  cases reserved <;> simp
  split <;> split <;> simp_all

end LinkReference.Binding
