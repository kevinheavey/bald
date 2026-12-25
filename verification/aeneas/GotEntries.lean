import GotTypes
import Straight
import GotWords

/-! The words that Bald decides on for a thread-local entry of the GOT (`bald_got_types::words`) hold what the entry is for, once the linker has stored its numbers and the
loader has applied its records. -/
open Aeneas Aeneas.Std Result bald_got_types
open SystemLink SystemLink.Meaning SystemLink.Stages GotWords
namespace GotEntries

variable {c : Case} {k : Key} {row a : Nat}

/-- What a record adds to its addend, as a type of relocation. -/
def code : words.Base → Nat
  | .Thread => 18
  | .Module => 16
  | .Block => 17

/-- The file has this word: the number, for good, or a record with the symbol `row`. -/
def Has (c : Case) (a row : Nat) : words.Word → Prop
  | .Stored n => Stays c a n.val
  | .Loaded base n => By c a (code base) row n.val

/-- The module is the one of the file. -/
structure Of (c : Case) (m : words.Module) : Prop where
  machine : c.view.machine = .x86
  shared : m.shared = c.shared
  /-- In a program, the number of the module is one. -/
  numbered : m.numbered = false → c.shared = false
  start : c.block.1 = m.start.val
  thread : c.block.2 = m.thread.val
  bias : m.bias.val = 0

/-- The variable is the one of the name, and `row` the symbol for a record. -/
def Names (c : Case) (k : Key) (row : Nat) : words.Variable → Prop
  | .Bound => row ≠ 0 ∧ c.finds k row = true
  | .Own address => row = 0 ∧ c.owns k address.val 0 = true
  | .Missing => row = 0 ∧ c.place k = .missing

/-- Addresses count modulo 2^64. -/
theorem owns_wrap {x y : Int} (same : x % 2^64 = y % 2^64) (h : c.owns k x 0 = true) : c.owns k y 0 = true := by
  unfold Case.owns at h ⊢
  simpa only [Int.sub_zero,same] using h

theorem owns_missing {x : Int} (h : c.place k = .missing) : c.owns k x 0 = true := by
  unfold Case.owns
  rw [h]

theorem sub (x y : Std.U64) : (core.num.U64.wrapping_sub x y).val = (x.val+2^64-y.val) % 2^64 := by
  rw [core.num.U64.wrapping_sub_val_eq]
  simp only [UScalar.size,UScalarTy.numBits]
  have : x.val < 2^64 := x.hBounds
  have : y.val < 2^64 := y.hBounds
  omega

/-- **The word for the distance from the thread pointer.** -/
theorem thread_offset {m : words.Module} {v : words.Variable} (of : Of c m) (names : Names c k row v) :
    ∃ w, m.thread_offset v = ok w ∧ (Has c a row w → Spots.holds c .threadOffset k a = true) := by
  have program (h : m.shared = false) : c.shared = false := of.shared.symm.trans h
  unfold words.Module.thread_offset
  cases v with
  | Bound =>
    obtain ⟨some_,finds⟩ := names
    obtain ⟨row,rfl⟩ := Nat.exists_eq_succ_of_ne_zero some_
    exact ⟨_,rfl,fun h => thread_found of.machine h finds⟩
  | Own address =>
    obtain ⟨rfl,owns⟩ := names
    cases h : m.shared <;> simp only [Bool.false_eq_true,ite_true,ite_false,lift,bind_ok]
    · refine ⟨_,rfl,fun has => thread_stored of.machine (program h) has (owns_wrap ?_ owns)⟩
      rw [sub,of.thread]
      have : m.thread.val < 2^64 := m.thread.hBounds
      omega
    · refine ⟨_,rfl,fun has => thread_own of.machine has (owns_wrap ?_ owns)⟩
      rw [sub,of.start]
      have : m.start.val < 2^64 := m.start.hBounds
      omega
  | Missing =>
    obtain ⟨rfl,none_⟩ := names
    cases h : m.shared <;> simp only [Bool.false_eq_true,ite_true,ite_false,lift,bind_ok]
    · exact ⟨_,rfl,fun has => thread_stored of.machine (program h) has (owns_missing none_)⟩
    · exact ⟨_,rfl,fun has => thread_own of.machine has (owns_missing none_)⟩

theorem number {m : words.Module} (of : Of c m) : ∃ w, m.number = ok w ∧ (Has c a 0 w → By c a 16 0 0 ∨ c.shared = false ∧ Stays c a 1) := by
  unfold words.Module.number
  cases h : m.numbered
  · exact ⟨_,rfl,fun has => .inr ⟨of.numbered h,has⟩⟩
  · exact ⟨_,rfl,.inl⟩

/-- **The words for a module and the place in its block.** -/
theorem index {m : words.Module} {v : words.Variable} (of : Of c m) (names : Names c k row v) :
    ∃ x y, m.index v = ok (Array.make 2#usize [x,y]) ∧ (Has c a row x → Has c (a+8) row y → Spots.holds c .general k a = true) := by
  unfold words.Module.index
  have bias := of.bias
  cases v with
  | Bound =>
    obtain ⟨some_,finds⟩ := names
    obtain ⟨row,rfl⟩ := Nat.exists_eq_succ_of_ne_zero some_
    exact ⟨_,_,rfl,fun x y => general_found of.machine x y finds⟩
  | Own address =>
    obtain ⟨rfl,owns⟩ := names
    obtain ⟨w,run,first⟩ := number (a := a) of
    simp only [run,bind_ok,lift]
    refine ⟨_,_,rfl,fun x y => general_own of.machine (first x) y (owns_wrap ?_ owns)⟩
    rw [sub,sub,bias,of.start]
    have : m.start.val < 2^64 := m.start.hBounds
    omega
  | Missing =>
    obtain ⟨rfl,none_⟩ := names
    obtain ⟨w,run,first⟩ := number (a := a) of
    simp only [run,bind_ok,lift]
    exact ⟨_,_,rfl,fun x y => general_own of.machine (first x) y (owns_missing none_)⟩

/-- **The word for this module itself**, whose second word stays zero. -/
theorem own_index {m : words.Module} (of : Of c m) :
    ∃ w, m.number = ok w ∧ (Has c a 0 w → Stays c (a+8) 0 → Spots.holds c .module k a = true) := by
  obtain ⟨w,run,first⟩ := number (a := a) of
  exact ⟨w,run,fun x y => module_own of.machine (first x) y⟩

/-- **The record for a descriptor.** -/
theorem descriptor {m : words.Module} {v : words.Variable} (of : Of c m) (names : Names c k row v) :
    ∃ n, m.descriptor v = ok n ∧ (By c a 36 row n.val → Spots.holds c .descriptor k a = true) := by
  unfold words.Module.descriptor
  cases v with
  | Bound =>
    obtain ⟨some_,finds⟩ := names
    obtain ⟨row,rfl⟩ := Nat.exists_eq_succ_of_ne_zero some_
    exact ⟨_,rfl,fun h => descriptor_found of.machine h finds⟩
  | Own address =>
    obtain ⟨rfl,owns⟩ := names
    refine ⟨_,rfl,fun has => descriptor_own of.machine has (.inr (owns_wrap ?_ owns))⟩
    rw [sub,of.start]
    have : m.start.val < 2^64 := m.start.hBounds
    omega
  | Missing =>
    obtain ⟨rfl,none_⟩ := names
    exact ⟨_,rfl,fun has => descriptor_own of.machine has (.inr (owns_missing none_))⟩

#print axioms thread_offset
#print axioms number
#print axioms index
#print axioms own_index
#print axioms descriptor
end GotEntries
