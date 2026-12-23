import ElfCodeFill
import Straight
import LinkStartupAudit

/-! The padding between the pieces of `.init` and `.fini` on x86-64. Control runs
through it, so it must be whole no-ops. The reference reads it with
`StartupAudit.decode`. -/
open Aeneas Aeneas.Std Result bald_elf_code_fill
open LinkObjects.StartupAudit (nops decode)

namespace CodeFill
set_option linter.unusedSimpArgs false

/-- The longest no-op, which the filler repeats. -/
def long : List Nat := [0x66, 0x2e, 0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0]

/-- The padding of a gap of `n` bytes. -/
def padding (n : Nat) : List Nat := (List.replicate (n / 10) long).flatten ++ (if n % 10 = 0 then [] else nops.getD (n % 10 - 1) [])

theorem decode_nil (n : Nat) : decode n [] = true := by cases n <;> rfl

theorem decode_long (n : Nat) (rest : List Nat) : decode (n + 1) (long ++ rest) = decode n rest := by
  simp [decode, long, nops, List.isPrefixOf]

theorem decode_short (n k : Nat) (h : k < 9) : decode (n + 1) (nops.getD k []) = true := by
  have all : ∀ k < 9, nops.getD k [] ≠ [] ∧ (nops.find? (·.isPrefixOf (nops.getD k []))) = some (nops.getD k []) := by decide
  obtain ⟨some_, first⟩ := all k h
  rw [decode, first]
  simp only [List.drop_length, decode_nil, ite_self]

/-- The reference reads the padding as no-ops to its last byte. -/
theorem padding_decodes (n : Nat) : decode n (padding n) = true := by
  have go (q m : Nat) (tail : List Nat) (last : ∀ k, 0 < k → decode k tail = true) (more : tail = [] ∨ 0 < m) :
      decode (q + m) ((List.replicate q long).flatten ++ tail) = true := by
    induction q with
    | zero =>
      rcases more with rfl | pos
      · simpa using decode_nil _
      · simpa using last m pos
    | succ q ih =>
      rw [List.replicate_succ, List.flatten_cons, List.append_assoc, show q + 1 + m = (q + m) + 1 by omega, decode_long]
      exact ih
  unfold padding
  have split : n = n / 10 + (n - n / 10) := by omega
  conv => lhs; arg 1; rw [split]
  apply go
  · intro k pos
    split
    · exact decode_nil _
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
      exact decode_short k _ (by omega)
  · by_cases whole : n % 10 = 0
    · simp [whole]
    · exact .inr (by omega)

theorem padding_length (n : Nat) : (padding n).length = n := by
  have all : ∀ k < 9, (nops.getD k []).length = k + 1 := by decide
  unfold padding
  rw [List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate]
  split
  · simp [long]; omega
  · rw [all _ (by omega)]
    simp [long]; omega

/-- The filler writes this padding, whatever the gap held. -/
theorem filled (arch : bald_elf_types.Arch) (x86 : arch = .X86_64 ∨ arch = .X32) (dst : Slice Std.U8) (at_ : Std.U64) :
    ∃ out : Slice Std.U8, code_fill_for arch false dst at_ = ok out ∧ out.val.map (·.val) = padding dst.val.length := by
  have same : code_fill_for arch false dst at_ = code_fill_for .X86_64 false dst at_ := by
    rcases x86 with rfl | rfl <;> rfl
  rw [same]
  by_cases empty : dst.val = []
  · refine ⟨dst, ?_, by simp [empty, padding]⟩
    simp [code_fill_for, core.slice.Slice.is_empty, empty]
  obtain ⟨⟨⟨chunks, tail⟩, back⟩, run, count, rest, _, _, _, join⟩ := Straight.result (core.slice.Slice.as_chunks_mut.spec 10#usize dst (by decide))
  let word : Array Std.U8 10#usize := Array.make 10#usize [102#u8, 46#u8, 15#u8, 31#u8, 132#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8]
  obtain ⟨full, fill, length, are⟩ := Straight.result (core.slice.Slice.fill.spec (core.clone.CloneArray 10#usize core.clone.CloneU8) chunks word
    (WP.spec_mono (core.array.CloneArray.clone_spec core.clone.CloneU8 word (by simp)) fun _ h => h.symm))
  simp only [Slice.length] at length are
  dsimp only at count rest join
  have words : (full.val.flatMap (·.val)).map (·.val) = (List.replicate (dst.val.length / 10) long).flatten := by
    rw [are, List.flatMap_replicate, count]
    simp only [List.map_flatten, List.map_replicate]
    rfl
  have some_ : core.slice.Slice.is_empty dst = ok false := by
    simp [core.slice.Slice.is_empty, empty]
  unfold code_fill_for
  simp only [Bool.false_eq_true, ite_false, some_, bind_ok, run]
  by_cases whole : dst.val.length % 10 = 0
  · have none_ : tail.val = [] := List.length_eq_zero_iff.mp (rest.trans whole)
    have done : core.slice.Slice.is_empty tail = ok true := by simp [core.slice.Slice.is_empty, none_]
    refine ⟨back (full, tail), (Straight.pass fill _).trans (by simp only [done, bind_ok, ite_true]), ?_⟩
    rw [join full tail length rfl, List.map_append, words, none_, padding]
    simp [whole]
  · have more : core.slice.Slice.is_empty tail = ok false := by
      have : tail.val ≠ [] := fun e => whole (rest.symm.trans (by simp [e]))
      simp [core.slice.Slice.is_empty, this]
    have small : tail.val.length < 10 := rest ▸ Nat.mod_lt _ (by decide)
    have pos : 0 < tail.val.length := rest ▸ Nat.pos_of_ne_zero whole
    obtain ⟨i, minus, wrap, at_⟩ := Straight.minusSize (Slice.len tail) 1#usize (by simp only [Slice.len_val, Slice.length]; exact pos)
    have at_ : i.val = tail.val.length - 1 := at_
    have table : ∀ k < 9, ∃ s, code_fill_for.NOPS.val[k]? = some s ∧ s.val.length = k + 1 ∧ s.val.map (·.val) = nops.getD k [] := by
      intro k lt
      have lengths : ∀ k < 9, (code_fill_for.NOPS.val[k]?.map fun s => s.val.map (·.val)) = some (nops.getD k []) ∧ (nops.getD k []).length = k + 1 := by
        intro k lt
        interval_cases k <;> exact ⟨by simp [code_fill_for.NOPS, nops], rfl⟩
      obtain ⟨is, size⟩ := lengths k lt
      obtain ⟨s, here, eq⟩ := Option.map_eq_some_iff.mp is
      exact ⟨s, here, by rw [← size, ← eq, List.length_map], eq⟩
    obtain ⟨s, here, size, reads⟩ := table (tail.val.length - 1) (by omega)
    have found : Array.index_usize code_fill_for.NOPS i = ok s := by
      simp only [Array.index_usize, Array.getElem?_Usize_eq, at_, here]
    have copied : core.slice.Slice.copy_from_slice core.marker.CopyU8 tail s = ok s := by
      have : tail.len = s.len := by
        apply UScalar.eq_of_val_eq
        simp only [Slice.len_val, Slice.length]
        omega
      simp [core.slice.Slice.copy_from_slice, this]
    refine ⟨back (full, s), (Straight.pass fill _).trans (by simp only [more, bind_ok, Bool.false_eq_true, ite_false, lift, minus, wrap, found, copied]), ?_⟩
    rw [join full s length (by omega), List.map_append, words, reads, padding, rest]
    simp [whole]

theorem decodes (arch : bald_elf_types.Arch) (x86 : arch = .X86_64 ∨ arch = .X32) (dst : Slice Std.U8) (at_ : Std.U64) :
    ∃ out : Slice Std.U8, code_fill_for arch false dst at_ = ok out ∧ out.val.length = dst.val.length ∧
      decode out.val.length (out.val.map (·.val)) = true := by
  obtain ⟨out, run, is⟩ := filled arch x86 dst at_
  have length : out.val.length = dst.val.length := by
    have := congrArg List.length is
    rw [List.length_map, padding_length] at this
    exact this
  exact ⟨out, run, length, by rw [length, is]; exact padding_decodes _⟩

#print axioms filled
#print axioms decodes

end CodeFill
