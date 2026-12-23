import MachoOctets
import MachoChainEncoding

/-! The record of a segment's page starts, and appending fields to a buffer. -/
open Aeneas Aeneas.Std Result
open MachoLink.Tables (le record)
open MachoOctets (octets step)
open bald_macho_chain_encoding
namespace MachoChainRecord
set_option linter.unusedSimpArgs false

abbrev Buffer := alloc.vec.Vec Std.U8

theorem append {v r : Buffer} {s : Slice Std.U8} (run : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok r) :
    r.val = v.val ++ s.val := by
  by_cases room : v.val.length + s.val.length ≤ Std.Usize.max
  · obtain ⟨r',run',is⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 v s (fun _ _ => rfl) room)
    rw [run] at run'
    obtain rfl : r = r' := by simpa using run'
    exact is
  · unfold alloc.vec.Vec.extend_from_slice at run
    split at run
    · rename_i h; exact absurd h room
    · simp at run

private theorem same {v r : Buffer} {s : Slice Std.U8} {m n : Nat}
    (run : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok r) (len : s.val.length = n)
    (push : v.val.length + n ≤ Std.Usize.max → ∃ r, alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok r ∧
      octets r.val = octets v.val ++ le n m ∧ r.val.length = v.val.length + n) : octets r.val = octets v.val ++ le n m := by
  have room : v.val.length + n ≤ Std.Usize.max := by
    have := r.property
    rw [append run,List.length_append,len] at this
    exact this
  obtain ⟨q,run',is,_⟩ := push room
  rw [run] at run'
  obtain rfl : r = q := by simpa using run'
  exact is

theorem append32 {v r : Buffer} {x : Std.U32}
    (run : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v (Array.to_slice (core.num.U32.to_le_bytes x)) = ok r) :
    octets r.val = octets v.val ++ le 4 x.val :=
  same run (by simp [Array.to_slice,core.num.U32.to_le_bytes]) (MachoOctets.push32 v x)

theorem append64 {v r : Buffer} {x : Std.U64}
    (run : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v (Array.to_slice (core.num.U64.to_le_bytes x)) = ok r) :
    octets r.val = octets v.val ++ le 8 x.val :=
  same run (by simp [Array.to_slice,core.num.U64.to_le_bytes]) (MachoOctets.push64 v x)

theorem append16 {v r : Buffer} {x : Std.U16}
    (run : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v (Array.to_slice (core.num.U16.to_le_bytes x)) = ok r) :
    octets r.val = octets v.val ++ le 2 x.val :=
  same run (by simp [Array.to_slice,core.num.U16.to_le_bytes]) (MachoOctets.push16 v x)

/-- The fields' bytes, which `record` gives if every number fits. -/
def raw (l : List (Nat × Nat)) : List UInt8 := l.flatMap fun (n,v) => le n v

theorem raw_record : ∀ {l : List (Nat × Nat)}, (∀ x ∈ l, x.2 < 256^x.1) → record l = .ok (raw l)
  | [], _ => rfl
  | (n,v) :: r, h => by
    simp only [record,CoreLink.bind_ok,CoreLink.require_ok,MachoLink.Tables.pure_ok,decide_eq_true_eq]
    exact ⟨(),h _ (List.mem_cons_self ..),_,raw_record fun x hx => h x (List.mem_cons_of_mem _ hx),rfl⟩

private theorem push_starts (s : Slice Std.U16) : ∀ (rest : List Std.U16) (n : Nat) (out r : Buffer),
    s.val.drop n = rest → table.put_segment_loop ⟨s,n⟩ out = ok r →
    octets r.val = octets out.val ++ raw (rest.map fun x => (2,x.val))
  | [], n, out, r, h, run => by
    have last : s.val.length ≤ n := List.drop_eq_nil_iff.mp h
    have next : core.slice.iter.IteratorSliceIter.next (⟨s,n⟩ : core.slice.iter.Iter Std.U16) = ok (none,⟨s,n⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,Nat.not_lt.mpr last]
    rw [table.put_segment_loop,loop.eq_def] at run
    obtain ⟨c,turn,run⟩ := step run
    change table.put_segment_loop.body ⟨s,n⟩ out = _ at turn
    unfold table.put_segment_loop.body at turn
    simp only [next,bind_ok,uncurry_apply_pair,ok.injEq] at turn
    subst turn
    obtain rfl : out = r := by simpa using run
    simp [raw]
  | x :: rest, n, out, r, h, run => by
    have less : n < s.val.length := by
      have := congrArg List.length h
      simp at this; omega
    rw [List.drop_eq_getElem_cons less,List.cons.injEq] at h
    have next : core.slice.iter.IteratorSliceIter.next (⟨s,n⟩ : core.slice.iter.Iter Std.U16) = ok (some x,⟨s,n+1⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,less]; exact h.1
    rw [table.put_segment_loop,loop.eq_def] at run
    obtain ⟨c,turn,run⟩ := step run
    change table.put_segment_loop.body ⟨s,n⟩ out = _ at turn
    unfold table.put_segment_loop.body at turn
    simp only [next,bind_ok,uncurry_apply_pair,lift] at turn
    obtain ⟨o,h1,turn⟩ := step turn
    obtain rfl : .cont (⟨s,n+1⟩,o) = c := by simpa using turn
    have := push_starts s rest (n+1) o r h.2 run
    rw [this,append16 h1]
    simp [raw]

theorem next_multiple {x d n : Std.Usize} (run : core.num.Usize.next_multiple_of x d = ok n) :
    n.val = UScalar.roundUp x.val d.val := by
  have spec := UScalar.checked_next_multiple_of_spec x d
  unfold core.num.Usize.next_multiple_of UScalar.next_multiple_of at run
  split at run
  · rename_i e
    rw [e] at spec
    obtain rfl := by simpa using run
    exact spec.2
  · simp at run

def pad (n : Nat) : List UInt8 := List.replicate ((8-n%8)%8) 0

theorem padded {v r : Buffer} {n : Std.Usize} (h1 : core.num.Usize.next_multiple_of (alloc.vec.Vec.len v) 8#usize = ok n)
    (h2 : alloc.vec.Vec.resize core.clone.CloneU8 v n 0#u8 = ok r) : octets r.val = octets v.val ++ pad v.val.length := by
  obtain ⟨r',run,is⟩ := Straight.result (alloc.vec.Vec.resize_spec core.clone.CloneU8 v n 0#u8 rfl)
  rw [h2] at run
  obtain rfl : r = r' := by simpa using run
  have e := next_multiple h1
  have len : (alloc.vec.Vec.len v).val = v.val.length := by simp
  have eight : (8#usize : Std.Usize).val = 8 := rfl
  rw [len,eight,UScalar.roundUp] at e
  have more : n.val = v.val.length + (8-v.val.length%8)%8 := by omega
  rw [is,List.resize,more,List.take_of_length_le (by omega)]
  simp only [octets,ge_iff_le,Nat.zero_le,ite_true,List.map_append,List.map_replicate,pad,Nat.add_sub_cancel_left]
  rfl

private theorem twice {n : Std.Usize} (few : n.val < 2 ^ 16) :
    (∃ w z, 2#usize * n = ok w ∧ 22#usize + w = ok z ∧ (UScalar.cast .U32 z).val = 22 + 2*n.val) ∧
    (UScalar.cast .U32 (Std.Usize.wrapping_add 22#usize (Std.Usize.wrapping_mul 2#usize n))).val = 22 + 2*n.val := by
  have big : 2 ^ 32 ≤ UScalar.size .Usize := by
    rw [UScalar.size_def]
    exact Nat.pow_le_pow_right (by decide) (by simp only [UScalarTy.numBits]; rcases System.Platform.numBits_eq with h | h <;> omega)
  have two : (2#usize : Std.Usize).val = 2 := rfl
  have more : (22#usize : Std.Usize).val = 22 := rfl
  constructor
  · obtain ⟨w,h1,e1⟩ := Straight.result (Std.Usize.mul_spec (x := 2#usize) (y := n) (by scalar_tac))
    obtain ⟨z,h2,e2⟩ := Straight.result (Std.Usize.add_spec (x := 22#usize) (y := w) (by scalar_tac))
    refine ⟨w,z,h1,h2,?_⟩
    rw [UScalar.cast_val_eq,e2,e1,two,more]
    exact Nat.mod_eq_of_lt (by change _ < 2 ^ 32; omega)
  · have a : 2*n.val < UScalar.size .Usize := by omega
    have b : 22+2*n.val < UScalar.size .Usize := by omega
    rw [UScalar.cast_val_eq,Std.Usize.wrapping_add_val_eq,Std.Usize.wrapping_mul_val_eq,two,more,
      Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b]
    exact Nat.mod_eq_of_lt (by change _ < 2 ^ 32; omega)

theorem put_segment {out r : Buffer} {size format : Std.U16} {o : Std.U64} {starts : Slice Std.U16}
    (few : starts.val.length < 2 ^ 16) (run : table.put_segment out size format o starts = ok r) :
    octets r.val = octets out.val ++ raw ([(4,22+2*starts.val.length),(2,size.val),(2,format.val),(8,o.val),(4,0),
      (2,starts.val.length)] ++ starts.val.map fun x => (2,x.val)) ++ pad (out.val.length + 22 + 2*starts.val.length) := by
  have len : (Slice.len starts).val = starts.val.length := by simp
  unfold table.put_segment at run
  obtain ⟨⟨w,z,twice,plus,checked⟩,unchecked⟩ := twice (n := Slice.len starts) (by omega)
  rw [len] at checked unchecked
  simp only [lift,bind_ok,twice,plus] at run
  obtain ⟨o1,h1,run⟩ := step run
  obtain ⟨o2,h2,run⟩ := step run
  obtain ⟨o3,h3,run⟩ := step run
  obtain ⟨o4,h4,run⟩ := step run
  obtain ⟨o5,h5,run⟩ := step run
  obtain ⟨o6,h6,run⟩ := step run
  have start : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter starts = ok ⟨starts,0⟩ := rfl
  rw [start,bind_ok] at run
  obtain ⟨o7,h7,run⟩ := step run
  obtain ⟨n,h8,h9⟩ := step run
  have count : (UScalar.cast .U16 (Slice.len starts)).val = starts.val.length := by
    rw [UScalar.cast_val_eq,len]; exact Nat.mod_eq_of_lt few
  have all : octets o7.val = octets out.val ++ raw ([(4,22+2*starts.val.length),(2,size.val),(2,format.val),(8,o.val),(4,0),
      (2,starts.val.length)] ++ starts.val.map fun x => (2,x.val)) := by
    rw [push_starts starts starts.val 0 o6 o7 rfl h7,append16 h6,append32 h5,append64 h4,append16 h3,append16 h2,
      append32 h1,count]
    simp only [checked,unchecked]
    simp [raw]
  have long : o7.val.length = out.val.length + 22 + 2*starts.val.length := by
    have := congrArg List.length all
    simp only [octets,List.length_map,List.length_append,raw,List.length_flatMap,List.map_append,List.map_cons,
      List.map_nil,MachoLink.Tables.le_length,List.sum_append,List.sum_cons,List.sum_nil,List.map_map] at this
    rw [show ((fun x : Nat × Nat => x.1) ∘ fun x : Std.U16 => (2,x.val)) = fun _ => 2 from rfl] at this
    simp only [List.map_const',List.sum_replicate,smul_eq_mul] at this
    omega
  rw [padded h8 h9,all,long]

#print axioms put_segment

end MachoChainRecord
