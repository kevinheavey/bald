import MsfImage

/-! A PDB file of seven pages of 512 bytes with two streams, of 514 bytes and of none. Page 3 lists the directory's page, which is the last. -/
open Aeneas Aeneas.Std Result
namespace MsfImageExample
open MsfImage

def signature : List Std.U8 := [77#u8,105#u8,99#u8,114#u8,111#u8,115#u8,111#u8,102#u8,116#u8,32#u8,67#u8,47#u8,67#u8,43#u8,43#u8,32#u8,77#u8,83#u8,70#u8,
    32#u8,55#u8,46#u8,48#u8,48#u8,13#u8,10#u8,26#u8,68#u8,83#u8,0#u8,0#u8,0#u8]

def zeros (n : Nat) : List Std.U8 := List.replicate n 0#u8
def full : List Std.U8 := List.replicate 512 17#u8
def tail : List Std.U8 := [18#u8,19#u8]
/-- The number of streams, their sizes and the pages of the first. -/
def directory : List Std.U8 := [2,514,0,4,5].flatMap num

def pages : List (List Std.U8) :=
  [signature ++ [512,2,7,20,0,3].flatMap num ++ zeros 456,zeros 512,zeros 512,num 6 ++ zeros 508,full,tail ++ zeros 510,directory ++ zeros 492]
def file : List Std.U8 := pages.flatten
def streams : List (List Std.U8) := [full ++ tail,[]]

private theorem sizes : ∀ p ∈ pages, p.length = 512 := by
  simp [-List.reduceReplicate,pages,zeros,full,tail,directory,signature,num_length]

/-- Byte `k` of page `i`. -/
private theorem at_ : ∀ (l : List (List Std.U8)), (∀ p ∈ l, p.length = 512) → ∀ i p, l[i]? = some p → l.flatten.drop (i*512) = p ++ (l.drop (i+1)).flatten
  | [], _, i, p, h => by simp at h
  | q :: l, sized, 0, p, h => by simp at h; simp [h]
  | q :: l, sized, i+1, p, h => by
    have len := sized q (by simp)
    rw [List.flatten_cons,show (i+1)*512 = q.length + i*512 by omega,← List.drop_drop,List.drop_left]
    exact at_ l (fun p m => sized p (by simp [m])) i p (by simpa using h)

private theorem byte (i k : Nat) (p : List Std.U8) (h : pages[i]? = some p) (lt : k < 512) : file[i*512+k]? = p[k]? := by
  have len := sizes p (List.mem_of_getElem? h)
  rw [← List.getElem?_drop,file,at_ pages sizes i p h,List.getElem?_append_left (by omega)]

private theorem read (i k : Nat) (p : List Std.U8) (h : pages[i]? = some p) (lt : k + 4 ≤ 512) : word file (i*512+k) = word p k := by
  have len := sizes p (List.mem_of_getElem? h)
  unfold LeFields.word
  rw [← List.drop_drop,file,at_ pages sizes i p h,List.drop_append_of_le_length (by omega),List.take_append_of_le_length (by rw [List.length_drop]; omega)]

private theorem front (l : List Nat) (rest : List Std.U8) (i n : Nat) (h : l[i]? = some n) (small : n < 2^32) : word (l.flatMap num ++ rest) (4*i) = n := by
  have lt := (List.getElem?_eq_some_iff.mp h).1
  have len := flat_length l
  rw [← flat_word l i n h small]
  unfold LeFields.word
  rw [List.drop_append_of_le_length (by omega),List.take_append_of_le_length (by rw [List.length_drop]; omega)]

private theorem header (i n : Nat) (h : [512,2,7,20,0,3][i]? = some n) (small : n < 2^32) : word file (32 + 4*i) = n := by
  have lt := (List.getElem?_eq_some_iff.mp h).1
  simp only [List.length_cons,List.length_nil] at lt
  have first := read 0 (32 + 4*i) _ rfl (by omega)
  rw [Nat.zero_mul,Nat.zero_add] at first
  rw [first,← front _ (zeros 456) i n h small]
  unfold LeFields.word
  rw [List.append_assoc,← List.drop_drop,show signature ++ (_ ++ _) = signature ++ _ from rfl,show (32 : Nat) = signature.length from rfl,List.drop_left]

private theorem listing : (words streams [[4#u32,5#u32],[]]) = [2,514,0,4,5] := by simp [-List.reduceReplicate,words,streams,full,tail]

theorem image : Image file 512 7 streams [[4#u32,5#u32],[]] [6#u32] where
  sized := by simp
  whole := by
    have (l : List (List Std.U8)) (h : ∀ p ∈ l, p.length = 512) : l.flatten.length = l.length * 512 := by
      induction l with
      | nil => rfl
      | cons p l ih => rw [List.flatten_cons,List.length_append,h p (by simp),ih (fun q m => h q (by simp [m])),List.length_cons]; omega
    exact this pages sizes
  few := by decide
  mark := by rfl
  sizeWord := header 0 512 rfl (by decide)
  blocksWord := header 2 7 rfl (by decide)
  directoryWord := by rw [listing]; exact header 3 20 rfl (by decide)
  small := by rw [listing]; decide
  mapWord := header 5 3 rfl (by decide)
  room := by decide
  map := by
    intro i p h
    match i, h with
    | 0, h => obtain rfl := Option.some.inj h; exact (read 3 0 _ rfl (by decide)).trans (by have := front [6] (zeros 508) 0 6 rfl (by decide); simpa using this)
  listedIn := by simp
  directory := {
    count := by rw [listing,flat_length]; rfl
    bytes := by
      intro k p lt h
      rw [listing] at lt ⊢
      have lt : k < 20 := by rw [flat_length] at lt; exact lt
      rw [Nat.div_eq_of_lt (by omega)] at h
      obtain rfl := Option.some.inj h
      rw [Nat.mod_eq_of_lt (by omega)]
      refine (byte 6 k _ rfl (by omega)).trans ?_
      exact List.getElem?_append_left (by rw [directory,flat_length]; exact lt) }
  each := by
    refine .cons ⟨⟨by simp [-List.reduceReplicate,full,tail,up],?_⟩,by simp⟩ (.cons ⟨⟨rfl,by simp⟩,by simp⟩ .nil)
    intro k p lt h
    have lt : k < 514 := by simpa [-List.reduceReplicate,full,tail] using lt
    by_cases first : k < 512
    · rw [Nat.div_eq_of_lt first] at h
      obtain rfl := Option.some.inj h
      rw [Nat.mod_eq_of_lt first]
      refine (byte 4 k _ rfl first).trans ?_
      exact (List.getElem?_append_left (by simpa [-List.reduceReplicate,full] using first)).symm
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt first)
      have small : j < 2 := by omega
      rw [show (512 + j) / 512 = 1 by omega] at h
      obtain rfl := Option.some.inj h
      rw [show (512 + j) % 512 = j by omega]
      refine (byte 5 j _ rfl (by omega)).trans ?_
      have len : full.length = 512 := List.length_replicate
      refine (List.getElem?_append_left (l₁ := tail) small).trans ?_
      rw [List.getElem?_append_right (l₁ := full) (by omega),len,Nat.add_sub_cancel_left]
  lengths := by simp [-List.reduceReplicate,streams,full,tail]
  claimed := by decide

#print axioms image
end MsfImageExample
