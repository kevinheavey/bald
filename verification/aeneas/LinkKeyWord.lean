import LinkKeyByte

/-! Each iteration appends eight bits to the low end already filled.
The induction ends with the exact 64 flags in the source word. -/
open Aeneas Aeneas.Std Result ControlFlow KeyBitmap
namespace LinkReference.Keys
set_option maxHeartbeats 4000000

abbrev Group := Std.Array Chunk 8#usize

def BinaryWord (g : Group) := ∀ c ∈ g.val, Binary c

def flags (g : Group) : List Bool := g.val.flatMap marks

theorem marks_length (xs : List Chunk) : (xs.flatMap marks).length = xs.length * 8 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,mark_count,ih,List.length_cons]
    omega

theorem flags_length (g : Group) : (flags g).length = 64 := by
  rw [flags,marks_length]
  simp

theorem append_bits (xs ys : List Bool) :
    packed xs ||| (packed ys <<< xs.length) = packed (xs ++ ys) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i lt
  rw [BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,bit_of_packed xs _ lt,
    bit_of_packed (xs ++ ys) _ lt,bit_of_packed ys _ (by omega)]
  simp only [List.getD_eq_getElem?_getD]
  by_cases h : i < xs.length
  · rw [List.getElem?_append_left h]
    simp [h]
  · rw [List.getElem?_append_right (Nat.le_of_not_lt h),List.getElem?_eq_none (Nat.le_of_not_lt h)]
    simp [h,lt]

private theorem insert_chunk {xs ys : List Bool} {i : Std.Usize} (lt : i.val < 8)
    (len : xs.length = i.val * 8) :
    ∃ s : Std.Usize, i * 8#usize = ok s ∧
      (⟨packed ys⟩ : Std.U64) <<< s = ok (⟨packed ys <<< xs.length⟩ : Std.U64) := by
  obtain ⟨s,run,val⟩ := returned (UScalar.mul_spec (x := i) (y := 8#usize) (by scalar_tac))
  refine ⟨s,run,?_⟩
  have eq : s.val = xs.length := by simpa [len] using val
  change UScalar.shiftLeft _ s.val = _
  rw [eq,UScalar.shiftLeft,ite_eq_left (show xs.length < UScalarTy.U64.numBits from
    (show xs.length < 64 by omega))]
  rfl

private theorem next {g : Group} (valid : BinaryWord g) {i : Std.Usize} (lt : i.val < 8) :
    ∃ j, pack_word_loop.body g ⟨packed ((g.val.take i.val).flatMap marks)⟩ i =
      ok (cont (⟨packed ((g.val.take (i.val+1)).flatMap marks)⟩,j)) ∧ j.val = i.val + 1 := by
  have inside : i.val < g.val.length := by simpa using lt
  have bytes := compressed (valid _ (List.getElem_mem inside))
  have len : ((g.val.take i.val).flatMap marks).length = i.val * 8 := by
    rw [marks_length,List.length_take,Nat.min_eq_left inside.le]
  obtain ⟨s,mul,shift⟩ := insert_chunk (ys := marks g.val[i.val]) lt len
  obtain ⟨j,add,hj⟩ := returned (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  refine ⟨j,?_,by simpa using hj⟩
  have read : Std.Array.index_usize g i = ok g.val[i.val] := by
    simp [Std.Array.index_usize,lt]
  rw [pack_word_loop.body,ite_eq_left (show i < 8#usize from lt),read,bind_ok,bytes,bind_ok,
    List.take_succ_eq_append_getElem inside]
  simp only [bothMul mul,bothShl shift,bothInc add,bind_ok]
  rw [lift,bind_ok]
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,← append_bits]
  rfl

private theorem finish {g : Group} (valid : BinaryWord g) (i : Std.Usize)
    (remaining : Nat) (count : i.val + remaining = 8) :
    pack_word_loop g ⟨packed ((g.val.take i.val).flatMap marks)⟩ i = ok ⟨packed (flags g)⟩ := by
  induction remaining generalizing i with
  | zero =>
    unfold pack_word_loop
    rw [loop.eq_1]
    simp [pack_word_loop.body,show i.val = 8 by omega,flags,List.take_of_length_le]
  | succ n ih =>
    obtain ⟨j,step,value⟩ := next valid (i := i) (by omega)
    unfold pack_word_loop
    rw [loop.eq_1]
    simp only [step,bind_ok]
    have tail := ih j (by omega)
    rwa [value] at tail

theorem packed_word {g : Group} (valid : BinaryWord g) :
    pack_word g = ok ⟨packed (flags g)⟩ := by
  have call := finish valid 0#usize 8 rfl
  exact call

end LinkReference.Keys
