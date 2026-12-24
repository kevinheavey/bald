import LinkReserved
import LinkTarget
import RelrOctets

/-! The actual weak zero path also tests reserved linker symbols, bounds
in GNU ld's scripts, the frame header symbol, and names made from those of
sections. -/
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

/-- A link can define this name itself, so its value is not known here. -/
def refused (key : Bytes) : Result Bool := do
  let reserved ← bald_elf_reserved_symbols.is_linker_defined key
  if reserved then ok true
  else do
    let bound ← bald_elf_reserved_symbols.is_gnu_bound key
    ok (bound || special (key.val.map UScalar.val))

def weakResult (s : Sym) (key : Bytes) : Result Reply := do
  if bindOf s = 2#u8 ∧ s.shndx = 0#u32 then
    let refuse ← refused key
    if refuse then ok (.Err .Missing) else ok (.Ok zero)
  else ok (.Err .Missing)

private theorem eqBytes {n : Std.Usize} (s : Bytes) (a : Std.Array Std.U8 n) :
    core.array.equality.SliceArray.eq core.cmp.PartialEqU8 s a =
      ok (s.val.map UScalar.val == a.val.map UScalar.val) := by
  have eq : s.val.map UScalar.val = a.val.map UScalar.val ↔ s.val = a.val := by
    exact List.map_inj_right (fun _ _ h => UScalar.eq_of_val_eq h)
  simp [Relr.Extracted.equalBytes]
  apply Bool.eq_iff_iff.mpr
  simp [eq]

private theorem undef_code :
    lift (core.convert.num.FromU32U16.from bald_elf_types.SHN_UNDEF) = ok 0#u32 := by
  rw [bald_elf_types.SHN_UNDEF]
  rfl

theorem may_define_exact (key : Bytes) : bald_elf_reserved_symbols.may_define key = refused key := by
  unfold bald_elf_reserved_symbols.may_define refused
  congr 1
  funext reserved
  cases reserved
  case true => rfl
  simp only [Bool.false_eq_true,ite_false]
  congr 1
  funext bound
  cases bound
  case true => rfl
  simp only [eqBytes,Bool.false_eq_true,ite_false,Bool.false_or,lift,bind_ok,core.slice.Slice.starts_with_u8]
  change (if key.val.map UScalar.val == ascii "__GNU_EH_FRAME_HDR" then ok true
    else if (ascii "__start_").isPrefixOf (key.val.map UScalar.val) then ok true
    else if (ascii "__stop_").isPrefixOf (key.val.map UScalar.val) then ok true
    else if (ascii ".startof.").isPrefixOf (key.val.map UScalar.val) then ok true
    else ok ((ascii ".sizeof.").isPrefixOf (key.val.map UScalar.val))) = _
  unfold special
  (repeat' split) <;> simp_all

theorem fallback {q : Query} {s : Sym} (sym : External s) (empty : Empty q) :
    q.run s = weakResult s q.key := by
  obtain ⟨preempt,own,image,absent⟩ := empty
  enter_lookup sym preempt
  simp only [own,bind_ok,image,absent,bald_elf_types.STB_WEAK,undef_code,weakResult,may_define_exact]
  split
  case isFalse h => simp [h]
  rename_i weak
  split
  case isFalse h => simp [h]
  rename_i undef
  rw [ite_eq_left ⟨weak,undef⟩]
  simp only [defaults,bind_ok]
  rfl

end LinkReference.Binding
