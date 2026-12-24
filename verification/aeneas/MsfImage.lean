import LeFields

/-! The layout of a PDB file. The writer's theorem ends with an `Image`, and the reader's begins with one, so that together they say that a
reader gets back the streams that were written. Neither depends on the other's code. -/
open Aeneas Aeneas.Std Result
namespace MsfImage
set_option linter.unusedSimpArgs false
export LeFields (word)

/-- The pages that `n` bytes need. -/
def up (n size : Nat) : Nat := (n + size - 1) / size

/-- A number as a 32-bit word. -/
def num (n : Nat) : List Std.U8 := (LeFields.bytes ⟨BitVec.ofNat 32 n⟩).val

/-- `data` is on `pages`: its byte `k` is in page `k / size` of the list, at `k % size`. -/
structure Holds (file : List Std.U8) (size : Nat) (pages : List Std.U32) (data : List Std.U8) : Prop where
  count : pages.length = up data.length size
  bytes : ∀ k p, k < data.length → pages[k / size]? = some p → file[p.val * size + k % size]? = data[k]?

/-- The words of the directory: the number of streams, the size of each, and the pages of each. -/
def words (streams : List (List Std.U8)) (pages : List (List Std.U32)) : List Nat :=
  streams.length :: (streams.map (·.length) ++ pages.flatten.map (·.val))

/-- A PDB file with these streams on these pages, whose directory is on the pages `listed`. -/
structure Image (file : List Std.U8) (size blocks : Nat) (streams : List (List Std.U8)) (pages : List (List Std.U32)) (listed : List Std.U32) : Prop where
  sized : size ∈ [512,1024,2048,4096,8192,16384,32768]
  whole : file.length = blocks * size
  few : 3 < blocks ∧ blocks < 2^32
  mark : file.take 32 = [77#u8,105#u8,99#u8,114#u8,111#u8,115#u8,111#u8,102#u8,116#u8,32#u8,67#u8,47#u8,67#u8,43#u8,43#u8,32#u8,77#u8,83#u8,70#u8,
    32#u8,55#u8,46#u8,48#u8,48#u8,13#u8,10#u8,26#u8,68#u8,83#u8,0#u8,0#u8,0#u8]
  sizeWord : word file 32 = size
  blocksWord : word file 40 = blocks
  directoryWord : word file 44 = 4 * (words streams pages).length
  small : 4 * (words streams pages).length < 2^32
  mapWord : word file 52 = 3
  room : listed.length ≤ size / 4
  map : ∀ i p, listed[i]? = some p → word file (3 * size + 4 * i) = p.val
  listedIn : ∀ p ∈ listed, p.val < blocks
  directory : Holds file size listed ((words streams pages).flatMap num)
  each : List.Forall₂ (fun data ps => Holds file size ps data ∧ ∀ p ∈ ps, p.val < blocks) streams pages
  lengths : ∀ s ∈ streams, s.length < 2^32 - 1
  claimed : pages.flatten.length ≤ blocks

theorem num_length (n : Nat) : (num n).length = 4 := LeFields.bytes_length _

theorem num_value {n : Nat} (h : n < 2^32) : Stub.unsigned (num n) = n := by
  unfold num
  rw [LeFields.bytes_value]
  change (BitVec.ofNat 32 n).toNat = n
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]

theorem flat_length (l : List Nat) : (l.flatMap num).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons n l ih => rw [List.flatMap_cons,List.length_append,ih,num_length,List.length_cons]; omega

theorem flat_drop (l : List Nat) : ∀ i, (l.flatMap num).drop (4*i) = (l.drop i).flatMap num := by
  induction l with
  | nil => simp
  | cons n l ih =>
    intro i
    cases i with
    | zero => rfl
    | succ i =>
      rw [List.flatMap_cons,show 4*(i+1) = (num n).length + 4*i by rw [num_length]; omega,← List.drop_drop,List.drop_left,ih]; rfl

/-- Word `i` of a list of words. -/
theorem flat_word (l : List Nat) (i n : Nat) (h : l[i]? = some n) (small : n < 2^32) : word (l.flatMap num) (4*i) = n := by
  obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp h
  unfold LeFields.word
  rw [flat_drop,List.drop_eq_getElem_cons lt,List.flatMap_cons,List.take_append_of_le_length (by rw [num_length]),
    List.take_of_length_le (by rw [num_length]),e,num_value small]

/-- The part of `data` on page `i` of its list, as a range of the file. -/
theorem Holds.page {file : List Std.U8} {size blocks : Nat} {pages : List Std.U32} {data : List Std.U8} (h : Holds file size pages data) (pos : 0 < size)
    (whole : file.length = blocks * size) (i : Nat) (p : Std.U32) (at_ : pages[i]? = some p) (inside : p.val < blocks) :
    (file.drop (p.val * size)).take (min (data.length - i * size) size) = (data.drop (i * size)).take size := by
  have room : p.val * size + size ≤ file.length := by
    rw [whole,← Nat.succ_mul]; exact Nat.mul_le_mul_right _ inside
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_take,List.getElem?_take]
  by_cases small : k < min (data.length - i*size) size
  · have lt : k < size := by omega
    rw [ite_eq_left small,ite_eq_left lt,List.getElem?_drop,List.getElem?_drop]
    have q : (i*size + k) / size = i := by rw [Nat.mul_comm,Nat.mul_add_div pos,Nat.div_eq_of_lt lt]; rfl
    have r : (i*size + k) % size = k := by rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt lt]
    have := h.bytes (i*size+k) p (by omega) (by rw [q]; exact at_)
    rwa [r] at this
  · rw [ite_eq_right small]
    by_cases lt : k < size
    · rw [ite_eq_left lt,List.getElem?_drop,List.getElem?_eq_none (by omega)]
    · rw [ite_eq_right lt]

end MsfImage
