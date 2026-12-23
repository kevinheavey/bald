import LeFields
import MachoLinkTables

/-! The bytes of a translated Rust slice as the reference linker's byte
lists, and the writes of Rust as pieces of one list. -/
open Aeneas Aeneas.Std Result
open MachoLink.Tables (le byte_toNat)
namespace MachoBytes

/-- A slice's bytes in the reference's type. -/
def raw (l : List Std.U8) : List UInt8 := l.map fun b => UInt8.ofBitVec b.bv

@[simp] theorem raw_length (l : List Std.U8) : (raw l).length = l.length := by simp [raw]
@[simp] theorem raw_append (l m : List Std.U8) : raw (l ++ m) = raw l ++ raw m := by simp [raw]
@[simp] theorem raw_nil : raw [] = [] := rfl

theorem raw_inj {l m : List Std.U8} (h : raw l = raw m) : l = m := by
  refine List.map_injective_iff.mpr (fun a b e => ?_) h
  exact (UScalar.eq_equiv_bv_eq _ _).mpr (congrArg UInt8.toBitVec e)

/-- `l` with the bytes `w` at position `k`. -/
def splice (l : List UInt8) (k : Nat) (w : List UInt8) : List UInt8 := l.take k ++ (w ++ l.drop (k + w.length))

theorem splice_length {l : List UInt8} {k : Nat} {w : List UInt8} (room : k + w.length ≤ l.length) :
    (splice l k w).length = l.length := by
  simp [splice]; omega

/-- Two writes, one after the other, make one longer write. -/
theorem splice_next {l : List UInt8} {k j : Nat} {a b : List UInt8} (room : k ≤ l.length)
    (next : j = k + a.length) : splice (splice l k a) j b = splice l k (a ++ b) := by
  subst next
  have len : (l.take k ++ a).length = k + a.length := by simp; omega
  have front : (l.take k ++ (a ++ l.drop (k + a.length))).take (k + a.length) = l.take k ++ a := by
    rw [← List.append_assoc,List.take_append_of_le_length (by omega),List.take_of_length_le (by omega)]
  have back : (l.take k ++ (a ++ l.drop (k + a.length))).drop (k + a.length + b.length) =
      l.drop (k + a.length + b.length) := by
    rw [← List.append_assoc,List.drop_append,len,List.drop_eq_nil_of_le (by omega),List.nil_append,List.drop_drop]
    congr 1; omega
  simp only [splice]
  rw [front,back]
  simp [Nat.add_assoc]

/-- A write that starts the buffer or leaves its end alone. -/
theorem splice_get {l : List UInt8} {k i : Nat} {w : List UInt8} (room : k + w.length ≤ l.length)
    (apart : i < k ∨ k + w.length ≤ i) : (splice l k w)[i]? = l[i]? := by
  simp only [splice]
  rcases apart with a | a
  · rw [List.getElem?_append_left (by simp; omega),List.getElem?_take_of_lt a]
  · rw [← List.append_assoc,List.getElem?_append_right (by simp; omega),List.getElem?_drop]
    congr 1; simp; omega

theorem splice_self {l : List UInt8} {k : Nat} {w : List UInt8} (room : k ≤ l.length) :
    ((splice l k w).drop k).take w.length = w := by
  simp only [splice]
  rw [List.drop_append,List.drop_eq_nil_of_le (by simp),List.nil_append]
  have : k - (l.take k).length = 0 := by simp; omega
  rw [this,List.drop_zero,List.take_append_of_le_length (by simp),List.take_length]

/-- Bytes are the little-endian digits of their value. -/
theorem raw_unsigned : ∀ l : List Std.U8, raw l = le l.length (Stub.unsigned l)
  | [] => rfl
  | b :: l => by
    have small : b.val < 256 := by scalar_tac
    have digit : (Stub.unsigned (b :: l)) % 256 = b.val := by simp only [Stub.unsigned]; omega
    have rest : (Stub.unsigned (b :: l)) / 256 = Stub.unsigned l := by simp only [Stub.unsigned]; omega
    simp only [List.length_cons,le,digit,rest]
    rw [← raw_unsigned l]
    simp only [raw,List.map_cons,List.cons.injEq,and_true]
    apply UInt8.toNat_inj.mp
    change b.bv.toNat = _
    rw [byte_toNat small]; rfl

theorem raw_le (v : Std.U32) : raw (LeFields.bytes v).val = le 4 v.val := by
  rw [raw_unsigned,LeFields.bytes_length,LeFields.bytes_value]

theorem raw_le16 (v : Std.U16) : raw (core.num.U16.to_le_bytes v).val = le 2 v.val := by
  have same : ((core.num.U16.to_le_bytes v).val.map Std.U8.bv) = v.bv.toLEBytes := by
    have made : (core.num.U16.to_le_bytes v).val = v.bv.toLEBytes.map (@UScalar.mk .U8) := by
      simp [core.num.U16.to_le_bytes]
    rw [made,List.map_map]; exact List.map_id _
  rw [raw_unsigned,← Stub.little,same,BitVec.fromLEBytes_toLEBytes (by decide)]
  simp

/-- Copying `v` over the range from `k` on splices it in. -/
theorem store (out v : Slice Std.U8) (k size : Std.Usize) (is : size.val = v.val.length)
    (room : k.val + v.val.length ≤ out.val.length) :
    ∃ n a back r, k + size = ok n ∧ Std.Usize.wrapping_add k size = n ∧
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out
        {start := k, «end» := n} = ok (a,back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 a v = ok v ∧
      back v = r ∧ raw r.val = splice (raw out.val) k.val (raw v.val) ∧ r.val.length = out.val.length := by
  have top : out.val.length ≤ Std.Usize.max := out.property
  obtain ⟨n,add,wadd,sum⟩ := Straight.plusSize k size (by omega)
  obtain ⟨⟨a,back⟩,cut,_,len,put⟩ := Straight.result
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨k,n⟩ out
      (by change k.val ≤ n.val; omega) (by change n.val ≤ out.val.length; omega))
  obtain ⟨c,copy,same⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 a v (by
    change a.val.length = v.val.length
    have : a.val.length = n.val - k.val := len
    omega))
  subst same
  have made : (back c).val = out.val.take k.val ++ (c.val ++ out.val.drop (k.val + c.val.length)) := by
    rw [put,Slice.setSlice!_val]
    have fits : min c.val.length (out.val.length - k.val) = c.val.length := by omega
    change out.val.setSlice! k.val c.val = _
    simp only [List.setSlice!,fits,List.append_assoc]
    rw [List.take_of_length_le (l := c.val) (by omega)]
  refine ⟨n,a,back,_,add,wadd,cut,copy,rfl,?_,by rw [made]; simp; omega⟩
  rw [made]
  simp [splice,raw,List.map_take,List.map_drop]

/-- One byte set in place. -/
theorem raw_put (l : List Std.U8) (k : Nat) (b : Std.U8) (room : k < l.length) :
    raw (l.set k b) = splice (raw l) k [UInt8.ofBitVec b.bv] := by
  rw [List.set_eq_take_append_cons_drop]
  simp [room,splice,raw,List.map_take,List.map_drop]

theorem word_small (l : List Std.U8) (k : Nat) : LeFields.word l k < 2 ^ 32 := by
  have bound : ∀ m : List Std.U8, Stub.unsigned m < 256 ^ m.length := by
    intro m
    induction m with
    | nil => simp [Stub.unsigned]
    | cons b m ih =>
      have : b.val < 256 := by scalar_tac
      simp only [Stub.unsigned,List.length_cons,Nat.pow_succ]; omega
  have := bound ((l.drop k).take 4)
  have : 256 ^ ((l.drop k).take 4).length ≤ 256 ^ 4 := Nat.pow_le_pow_right (by decide) (by simp)
  unfold LeFields.word; omega

private theorem words_run (l : List Std.U8) : ∀ (ws : List Nat) (k : Nat), k + 4 * ws.length ≤ l.length →
    (∀ j (h : j < ws.length), LeFields.word l (k + 4 * j) = ws[j]) →
    raw ((l.drop k).take (4 * ws.length)) = ws.flatMap (le 4)
  | [], _, _, _ => by simp
  | w :: ws, k, room, is => by
    simp only [List.length_cons] at room is
    have first := is 0 (by omega)
    have rest := words_run l ws (k + 4) (by omega) (fun j h => by
      have := is (j + 1) (by omega)
      simpa [show k + 4 + 4 * j = k + 4 * (j + 1) by omega] using this)
    have four : ((l.drop k).take 4).length = 4 := by simp; omega
    have cut : (l.drop k).take (4 * (ws.length + 1)) = (l.drop k).take 4 ++ (l.drop (k + 4)).take (4 * ws.length) := by
      rw [show 4 * (ws.length + 1) = 4 + 4 * ws.length by omega,List.take_add,List.drop_drop]
    rw [List.length_cons,cut,raw_append,rest,raw_unsigned,four]
    simp only [LeFields.word,Nat.mul_zero,Nat.add_zero,List.getElem_cons_zero] at first
    rw [first,List.flatMap_cons]

/-- A buffer whose only changes are the bytes `w` at `k`. -/
theorem spliced {before after : List Std.U8} {k : Nat} {w : List UInt8}
    (same : ∀ i, i < k ∨ k + w.length ≤ i → after[i]? = before[i]?)
    (is : raw ((after.drop k).take w.length) = w) : raw after = splice (raw before) k w := by
  have front : after.take k = before.take k := by
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_take]
    split_ifs with h
    · exact same i (.inl h)
    · rfl
  have back : after.drop (k + w.length) = before.drop (k + w.length) := by
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_drop]
    exact same _ (.inr (by omega))
  have whole : after = after.take k ++ ((after.drop k).take w.length ++ after.drop (k + w.length)) := by
    rw [← List.drop_drop,List.take_append_drop,List.take_append_drop]
  rw [whole,raw_append,raw_append,is,front,back]
  simp [splice,raw,List.map_take,List.map_drop]

/-- The same for whole words. -/
theorem words {before after : List Std.U8} {k : Nat} (ws : List Nat) (room : k + 4 * ws.length ≤ before.length)
    (len : after.length = before.length) (same : ∀ i, i < k ∨ k + 4 * ws.length ≤ i → after[i]? = before[i]?)
    (is : ∀ j (h : j < ws.length), LeFields.word after (k + 4 * j) = ws[j]) :
    raw after = splice (raw before) k (ws.flatMap (le 4)) := by
  have size : (ws.flatMap (le 4)).length = 4 * ws.length := by
    induction ws with
    | nil => rfl
    | cons w ws ih => simp [List.flatMap_cons] at ih ⊢; omega
  refine spliced (by rw [size]; exact same) ?_
  rw [size]
  exact words_run after ws k (by omega) is

end MachoBytes
