import DriverSymbolMetadataExtracted

/-! A direct dispatch can be decided before gathering byte counts.
The symbol count includes every record, even with an empty name.
Empty local chunks count towards the first short circuit. -/
open Aeneas Aeneas.Std
namespace DriverSymbolMetadata

/-- The builder's running totals agree with scanning the materialized
records, for every chunk size and all name lengths. -/
theorem selected (xs : List Sym) : indexed xs = (xs.length,localSize xs) := by
  have aux (ys : List Sym) (v : Nat × Nat) :
      ys.foldl pushed v = (v.1 + ys.length, v.2 + localSize ys) := by
    induction ys generalizing v with
    | nil => simp [localSize]
    | cons y ys ih =>
      rw [List.foldl_cons,ih]
      simp only [pushed,List.length_cons,localSize,List.map_cons,List.sum_cons]
      congr 1 <;> omega
  simp [indexed,aux]

#print axioms selected

theorem usize : 2^30 < Std.Usize.max := by
  rw [Usize.max,Usize.numBits,UScalarTy.Usize_numBits_eq]
  rcases System.Platform.numBits_eq with h|h <;> rw [h] <;> decide

theorem room : 16 ≤ Std.Usize.max := by have := usize; omega

/-- checked_add followed by the Option.filter in the production fold. -/
theorem one (n : Nat) (c : List Sym) :
    step n c = if n + c.length ≤ 16 then some (n + c.length) else none := by
  unfold step
  have := room
  split_ifs <;> simp_all [Option.filter]; omega

theorem fold (cs : List (List Sym)) (n : Nat) (small : n ≤ 16) :
    cs.foldlM step n =
      if n + (cs.map List.length).sum ≤ 16 then
        some (n + (cs.map List.length).sum) else none := by
  induction cs generalizing n with
  | nil => simp [small]
  | cons c cs ih =>
    rw [List.foldlM_cons,one]
    by_cases ok : n + c.length ≤ 16
    · simp [ok,ih _ ok,Nat.add_assoc]
    · have big : ¬ n + (c.length + (cs.map List.length).sum) ≤ 16 := by omega
      simp [ok,big]

variable {cs : List (List Sym)} {v : Slice Sym} {workers : Nat}

theorem tiny_iff :
    tiny cs v = true ↔ cs.length ≤ 16 ∧ v.val.length + cs.flatten.length ≤ 16 := by
  by_cases g : v.val.length ≤ 16
  · simp only [tiny,fold cs _ g,List.length_flatten,Bool.and_eq_true,decide_eq_true_eq]
    split <;> simp_all
  · simp [tiny,g]
    omega

theorem width (h : v.val.length ≤ 16) (w : Nat) :
    max (v.val.length / min (max (w * 2) 16) 64) 1024 = 1024 := by
  have := Nat.div_le_self v.val.length (min (max (w * 2) 16) 64)
  omega

theorem pieces (h : v.val.length ≤ 16) :
    bald_par.pieces 1024 v = if v.val = [] then [] else [v] := by
  have len := ParLaws.pieces_length 1024 v
  split
  · rename_i nil
    exact List.length_eq_zero_iff.mp (by rw [len,nil]; rfl)
  · rename_i ne
    have pos := List.length_pos_of_ne_nil ne
    have one_ : (bald_par.pieces 1024 v).length = 1 := by omega
    have flat := ParLaws.pieces_flatten 1024 (by decide) v
    obtain ⟨u,eq⟩ := List.length_eq_one_iff.mp one_
    rw [eq] at flat ⊢
    have same : u = v := Slice.ext _ _ (by simpa using flat)
    rw [same]

/-- One byte for each trailing zero. A name is a byte slice, not a
string length in characters. Local and global lambda bodies are distinct. -/
theorem byteCap (xs : List Sym) (short : ∀ s ∈ xs, s.2.val.length < 2^26) :
    localSize xs ≤ xs.length * 2^26 := by
  induction xs with
  | nil => simp [localSize]
  | cons x xs ih =>
    have := short x (by simp)
    specialize ih fun y m => short y (by simp [m])
    simp only [localSize,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

/-- All partial sums, including intermediate per-name additions. -/
theorem partialBytes {xs ys : List Sym} (sub : xs.Sublist ys) (few : ys.length ≤ 16)
    (short : ∀ s ∈ ys, s.2.val.length < 2^26) : localSize xs ≤ 2^30 := by
  have := byteCap xs (fun s m => short s (sub.subset m))
  have := sub.length_le
  omega

theorem aggregate (few : v.val.length + cs.flatten.length ≤ 16)
    (short : ∀ s ∈ cs.flatten ++ v.val, s.2.val.length < 2^26) :
    (cs.map localSize).sum + globalSize v ≤ 2^30 := by
  have size := byteCap _ short
  have concat : (cs.map localSize).sum = localSize cs.flatten := by
    clear size short few
    induction cs with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons,List.sum_cons,ih]; simp [localSize]
  rw [concat]
  simp only [localSize,globalSize,List.map_append,List.sum_append,List.length_append] at *
  omega

/-- Intermediate local-count sums, checked_add inputs, and any partial
reduction of name contributions. Sublists cover the prefixes as well
as arbitrary disjoint subcollections of the indexed names. -/
theorem noWrap (total : v.val.length + cs.flatten.length ≤ 16)
    (short : ∀ s ∈ cs.flatten ++ v.val, s.2.val.length < 2^26) :
    (∀ ys : List (List Sym), ys.Sublist cs → v.val.length + (ys.map List.length).sum ≤ Std.Usize.max) ∧
    (∀ xs : List Sym, xs.Sublist (cs.flatten ++ v.val) → localSize xs ≤ Std.Usize.max) ∧
    (∀ s ∈ cs.flatten ++ v.val, s.2.val.length + 1 ≤ Std.Usize.max) := by
  have bound := usize
  refine ⟨?_,?_,?_⟩
  · intro ys sub
    have len := sub.flatten.length_le
    rw [← List.length_flatten]
    omega
  · intro xs sub
    exact (partialBytes sub (by rw [List.length_append]; omega) short).trans bound.le
  · intro s m
    have := short s m
    omega

#print axioms noWrap
#print axioms usize
#print axioms room
#print axioms one
#print axioms fold
#print axioms tiny_iff
#print axioms width
#print axioms pieces
#print axioms byteCap
#print axioms partialBytes
#print axioms aggregate
end DriverSymbolMetadata
