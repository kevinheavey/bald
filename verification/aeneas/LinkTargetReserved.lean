import LinkTargetSource
import LoopRounds

/-! The reserved-name exclusions of the Rust, for arbitrary byte strings. The kernel
compares its lists of names with those of the reference. -/
open Aeneas Aeneas.Std Result bald_elf_replace_resolve
namespace LinkReference.Binding
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

/-- A name that is not in a list. -/
private theorem absent {n : Bytes} {names : Slice Bytes} (k : Nat) {i : Nat} (left : names.val.length - i = k)
    (plain : ∀ c ∈ names.val.drop i, n.val.map UScalar.val ≠ c.val.map UScalar.val) :
    bald_elf_reserved_symbols.one_of_loop ⟨names,i⟩ n = ok false := by
  induction k generalizing i with
  | zero =>
    have stop := LoopRounds.noItem names i (List.drop_eq_nil_of_le (by omega))
    rw [bald_elf_reserved_symbols.one_of_loop,LoopRounds.last (y := false) (by
      simp [bald_elf_reserved_symbols.one_of_loop.body,stop])]
  | succ k ih =>
    have inside : i < names.val.length := by omega
    have here := List.drop_eq_getElem_cons inside
    obtain ⟨next,_,_⟩ := LoopRounds.item names i _ _ here
    rw [here] at plain
    have other := plain _ List.mem_cons_self
    rw [bald_elf_reserved_symbols.one_of_loop,LoopRounds.more (y := ⟨names,i+1⟩) (by
      simp [bald_elf_reserved_symbols.one_of_loop.body,next,core.slice.cmp.PartialEqSlice.eq_u8,other])]
    exact ih (by omega) fun c m => plain c (List.mem_cons_of_mem _ m)

private theorem unlisted {n : Bytes} {names : Slice Bytes} {all : List (List Nat)} (plain : n.val.map UScalar.val ∉ all)
    (known : ∀ c ∈ names.val, c.val.map UScalar.val ∈ all) : bald_elf_reserved_symbols.one_of n names = ok false := by
  simp only [bald_elf_reserved_symbols.one_of,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  exact absent _ rfl fun c m eq => plain (eq ▸ known c (by simpa using m))

/-- The quick test never fails. -/
private theorem quick (n : Bytes) : ∃ b, bald_elf_reserved_symbols.may_be_linker_defined n = ok b := by
  unfold bald_elf_reserved_symbols.may_be_linker_defined
  dsimp only
  split
  · exact ⟨_,rfl⟩
  rename_i long
  split
  · exact ⟨_,rfl⟩
  have size : 3 ≤ n.val.length := by scalar_tac
  have at_ (i : Std.Usize) (lt : i.val < 3) : Slice.index_usize n i = ok n.val[i.val] := by
    simp [Slice.index_usize,List.getElem?_eq_getElem (show i.val < n.val.length by omega)]
  rw [at_ _ (by decide),at_ _ (by decide)]
  simp only [bind_ok]
  split
  · exact ⟨_,rfl⟩
  · split <;> exact ⟨_,rfl⟩

theorem not_reserved {s : Bytes} (plain : s.val.map UScalar.val ∉ LinkReserved.names) :
    bald_elf_reserved_symbols.is_linker_defined s = ok false := by
  obtain ⟨b,run⟩ := quick s
  simp only [bald_elf_reserved_symbols.is_linker_defined,run,lift,bind_ok]
  split
  · exact unlisted plain (by decide +kernel)
  · rfl

theorem not_bound {s : Bytes} (plain : s.val.map UScalar.val ∉ LinkReserved.bounds) :
    bald_elf_reserved_symbols.is_gnu_bound s = ok false := by
  simp only [bald_elf_reserved_symbols.is_gnu_bound,lift,bind_ok]
  exact unlisted plain (by decide +kernel)

theorem allowed {s : Bytes} (valid : LinkReserved.ordinary (s.val.map UScalar.val)) :
    IsOrdinaryName s := by
  simp [LinkReserved.ordinary] at valid
  obtain ⟨one,two,three_⟩ := valid
  simp [IsOrdinaryName,refused,not_reserved one,not_bound two,three_]

end LinkReference.Binding
