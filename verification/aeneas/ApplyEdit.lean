import ApplyRule
import LinkTlsForms

/-! Rewritten instructions, as edits to the section's bytes. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
open LinkReference.TlsLower
set_option linter.unusedSimpArgs false

namespace Apply

/-- The bytes of the reference's code. -/
def codes (l : List Nat) : List Std.U8 := l.map byte

/-- One byte of a list after an edit. -/
theorem edited (l x : List Std.U8) (a n : Nat) :
    (l.setSlice! a x)[n]? = if a ≤ n ∧ n < a + x.length ∧ n < l.length then x[n - a]? else l[n]? := by
  unfold List.setSlice!
  simp only [List.getElem?_append, List.length_append, List.length_take, List.getElem?_take, List.getElem?_drop]
  by_cases inside : n < l.length
  · split_ifs <;> first | omega | rfl | (congr 1; omega)
  · rw [ite_eq_right (by omega), List.getElem?_eq_none (by omega : l.length ≤ n)]
    split_ifs <;> first | omega | (apply List.getElem?_eq_none; omega)

theorem edited_length (l x : List Std.U8) (a : Nat) : (l.setSlice! a x).length = l.length := by
  simp only [List.setSlice!, List.length_append, List.length_take, List.length_drop]; omega

private theorem glue (x y : List Std.U8) (n : Nat) : (x ++ y)[n]? = if n < x.length then x[n]? else y[n - x.length]? := by
  rw [List.getElem?_append]

/-- Two edits next to each other are one. -/
theorem join (l x y : List Std.U8) (a b : Nat) (h : b = a + x.length) :
    (l.setSlice! a x).setSlice! b y = l.setSlice! a (x ++ y) := by
  apply List.ext_getElem?; intro n
  simp only [edited, edited_length, List.length_append, glue]
  split_ifs <;> first | omega | rfl | (congr 1; omega)

theorem join_before (l x y : List Std.U8) (a b : Nat) (h : b = a + x.length) :
    (l.setSlice! b y).setSlice! a x = l.setSlice! a (x ++ y) := by
  apply List.ext_getElem?; intro n
  simp only [edited, edited_length, List.length_append, glue]
  split_ifs <;> first | omega | rfl | (congr 1; omega)

/-- An edit inside an earlier one. -/
theorem overlay (l x y z w : List Std.U8) (a b : Nat) (h : b = a + x.length) (same : w.length = y.length) :
    (l.setSlice! a (x ++ (y ++ z))).setSlice! b w = l.setSlice! a (x ++ (w ++ z)) := by
  apply List.ext_getElem?; intro n
  simp only [edited, edited_length, List.length_append, glue]
  split_ifs <;> first | omega | rfl | (congr 1; omega)

/-- A byte that already has its value. -/
theorem keep (l y : List Std.U8) (a b : Nat) (v : Std.U8) (h : b = a + 1) (is : l[a]? = some v) :
    l.setSlice! b y = l.setSlice! a (v :: y) := by
  apply List.ext_getElem?; intro n
  simp only [edited, List.length_cons]
  have inside : a < l.length := (List.getElem?_eq_some_iff.mp is).1
  by_cases first_ : n = a
  · subst first_; rw [ite_eq_right (by omega), ite_eq_left (by omega), is]; simp
  · split_ifs <;> first | omega | rfl | rw [show n - a = (n - b) + 1 by omega, List.getElem?_cons_succ]

/-- The reference's replacement of an access, whose field gets this value. -/
def replaced (l : List Std.U8) (f : Form) (field : Nat) (v : Int) : List Std.U8 :=
  let out := l.setSlice! (field - f.back) (codes f.code)
  match f.imm with
  | some i => out.setSlice! (field - f.back + i) (little 4 (CoreLink.Patch.word 4 v))
  | none => out

/-- The `n` bytes that end at `p`, and the ones from `p` on. -/
def ahead (l : List Std.U8) (p n : Nat) : List Nat := if n ≤ p then ((l.drop (p - n)).take n).map (·.val) else []
def next (l : List Std.U8) (p n : Nat) : List Nat := ((l.drop p).take n).map (·.val)

theorem view (l : List Std.U8) (a n : Nat) (room : a + n ≤ l.length) :
    (l.drop a).take n = (List.range n).map fun k => l[a + k]?.getD 0#u8 := by
  apply List.ext_getElem?
  intro k
  by_cases h : k < n
  · rw [List.getElem?_take_of_lt h, List.getElem?_drop, List.getElem?_map, List.getElem?_range h]
    simp [List.getElem?_eq_getElem (show a + k < l.length by omega)]
  · rw [List.getElem?_take, ite_eq_right (by omega)]
    symm; simp; omega

theorem next_at (l : List Std.U8) (p n k : Nat) (h : k < n) : (next l p n)[k]? = (l[p + k]?).map (·.val) := by
  simp only [next, List.getElem?_map, List.getElem?_take_of_lt h, List.getElem?_drop]

theorem ahead_at (l : List Std.U8) (p n k : Nat) (le : n ≤ p) (h : k < n) : (ahead l p n)[k]? = (l[p - n + k]?).map (·.val) := by
  simp only [ahead, le, ite_true, List.getElem?_map, List.getElem?_take_of_lt h, List.getElem?_drop]

/-- A byte known by its number. -/
def Has (l : List Std.U8) (k n : Nat) : Prop := l[k]? = some (byte n)

theorem has_of {l : List Std.U8} {k n : Nat} (h : (l[k]?).map (·.val) = some n) : Has l k n := by
  obtain ⟨b, is, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [Has, is, byte_val]

theorem Has.lt {l : List Std.U8} {k n : Nat} (h : Has l k n) : k < l.length := (List.getElem?_eq_some_iff.mp h).1

/-- `src[i]` at a known place. -/
theorem Has.read {s : Slice Std.U8} {k n : Nat} (h : Has s.val k n) (i : Std.Usize) (at_ : i.val = k) :
    Slice.index_usize s i = ok (byte n) := fetch s i _ (by rw [at_]; exact h)

/-- `src[a..b]`, for a range inside the section. -/
theorem range (s : Slice Std.U8) (a b : Std.Usize) (order : a.val ≤ b.val) (room : b.val ≤ s.val.length) :
    ∃ w, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s {start := a, «end» := b} = ok w ∧
      w.val = (s.val.drop a.val).take (b.val - a.val) := Stub.middle s a b order room

theorem look (s : Slice Std.U8) (i : Std.Usize) (room : i.val < s.val.length) :
    Slice.index_usize s i = ok (s.val[i.val]?.getD 0#u8) := by
  apply fetch; simp [List.getElem?_eq_getElem room]

open bald_binary_read.endian in
theorem put32 (s : Slice Std.U8) (k : Std.Usize) (v : Std.U32) (room : k.val + 4 ≤ s.val.length) :
    ∃ t, ByteOrder.put_at.default (Order.Insts.Bald_binary_readEndianByteOrder false)
        U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) s k v = ok t ∧
      t.val = s.val.setSlice! k.val (little 4 v.val) := by
  have val : (Array.to_slice (core.num.U32.to_le_bytes v)).val = (core.num.U32.to_le_bytes v).val := by simp [Array.to_slice]
  have seen : Array.Insts.CoreConvertAsRefSlice.as_ref (core.num.U32.to_le_bytes v) = ok (core.num.U32.to_le_bytes v).to_slice := rfl
  obtain ⟨m, a, back, r, add, wrap, cut, copy, done, is⟩ :=
    LeFields.store s (Array.to_slice (core.num.U32.to_le_bytes v)) k 4#usize
      (by rw [val]; exact (core.num.U32.to_le_bytes v).property) room
  refine ⟨r, ?_, by rw [is, val, bytes32]⟩
  simp only [ByteOrder.put_at.default, U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE,
    Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN, U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.to_bytes,
    Array.Insts.CoreConvertAsRefSlice, seen, core.ops.index.IndexMutSlice, Bool.false_eq_true, ite_false,
    add, wrap, cut, copy, done, lift, bind_ok, bind_tc_ok, uncurry]

end Apply
