import LinkReadyBit

/-! Exact tests and updates of the translated vector, including
word boundaries and the padding of the final word. -/
open Aeneas Aeneas.Std Result KeyNumbers.bald_resolve_shard_state
namespace LinkReference.Ready
set_option maxHeartbeats 3300000

def On (z : InitializedGlobals) (i : Nat) : Prop :=
  ∃ word, z.words.val[i/64]? = some word ∧ word.bv.getLsbD (i%64) = true

variable {z : InitializedGlobals} {id : Std.U32} {n : Nat}

theorem clear (size : Std.Usize) :
    ∃ z, InitializedGlobals.impl.new size = ok z ∧ z.words.val.length = span size.val ∧
      z.count.val = 0 ∧ ∀ i, ¬On z i := by
  obtain ⟨a,call,count,words⟩ := create size
  refine ⟨a,call,by rw [words,List.length_replicate],count,?_⟩
  rintro i ⟨word,read,bit⟩
  have eq := List.eq_of_mem_replicate (words ▸ List.mem_of_getElem? read)
  subst word
  change (0#64).getLsbD (i%64) = true at bit
  simp at bit

theorem missing (len : z.words.val.length = span n) (lt : id.val < n) :
    ∃ b, InitializedGlobals.impl.missing z id = ok b ∧ (b = true ↔ ¬On z id.val) := by
  obtain ⟨w,pos,idx⟩ := position id
  have room : id.val/64 < z.words.val.length := by rw [len]; exact inside lt
  have read := List.getElem?_eq_getElem room
  have call : z.words.index_usize w = ok z.words.val[id.val/64] := by
    simp [alloc.vec.Vec.index_usize,idx,room]
  refine ⟨decide (z.words.val[id.val/64] &&& Keys.flag (id.val%64) = 0#u64),?_,?_⟩
  · simp only [InitializedGlobals.impl.missing,pos,bind_ok,alloc.vec.Vec.index_slice_index,lift]
    change (do let v ← z.words.index_usize w
               ok (decide (v &&& Keys.flag (id.val%64) = 0#u64))) = _
    rw [call,bind_tc_ok]
  · rw [decide_eq_true_eq,test]
    simp [On,read]

theorem mark (len : z.words.val.length = span n) (lt : id.val < n)
    (room : z.count.val < Std.Usize.max) :
    ∃ after, InitializedGlobals.impl.mark z id = ok after ∧
      after.words.val.length = span n ∧ after.count.val = z.count.val + 1 ∧
      ∀ j, On after j ↔ On z j ∨ j = id.val := by
  obtain ⟨w,pos,idx⟩ := position id
  have bound : id.val/64 < z.words.val.length := by rw [len]; exact inside lt
  let word := z.words.val[id.val/64]
  have call : z.words.index_usize w = ok word := by
    simp [alloc.vec.Vec.index_usize,idx,bound,word]
  obtain ⟨count,advance,value⟩ := Keys.following _ room
  let bits := z.words.set w (word ||| Keys.flag (id.val%64))
  have change : bits.val = z.words.val.set (id.val/64) (word ||| Keys.flag (id.val%64)) := by
    rw [← idx]
    exact alloc.vec.Vec.set_val_eq ..
  refine ⟨⟨bits,count⟩,?_,?_,value,?_⟩
  · simp only [InitializedGlobals.impl.mark,pos,bind_ok,alloc.vec.Vec.index_mut_slice_index,
      alloc.vec.Vec.index_mut_usize,Keys.bothInc advance]
    simp only [lift,bind_ok]
    change (do let (v,back) ← z.words.index_mut_usize w
               ok (InitializedGlobals.mk (back (v ||| Keys.flag (id.val%64))) count)) = _
    rw [alloc.vec.Vec.index_mut_usize,call,bind_tc_ok,bind_tc_ok]
  · change bits.val.length = _
    rw [change,List.length_set,len]
  · intro j
    change (∃ word, bits.val[j/64]? = some word ∧ _) ↔ _
    rw [change]
    by_cases same : id.val/64 = j/64
    · have eq : j%64 = id.val%64 ↔ j = id.val := by omega
      rw [← same,List.getElem?_set_self bound,On,← same,List.getElem?_eq_getElem bound]
      simp only [Option.some.injEq,exists_eq_left',set,eq]
      rfl
    · rw [List.getElem?_set_ne same,or_iff_left (show j ≠ id.val by omega)]
      rfl

end LinkReference.Ready
