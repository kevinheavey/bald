import RelrAuthStore
import RelrAuthWindow

/-! All slots are filled, including unused slots after the last word.
The enumerator writes each borrowed array back after the remaining
iterations, so the proof tracks its backward function explicitly. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_relr
namespace Relr.Extracted.AuthSites
open auth Encoder core.iter.adapters.enumerate core.iter.traits.iterator

abbrev Cursor := Enumerate (core.slice.iter.IterMut Block)

def cursor (s : Slice Block) (i : Std.Usize) : Cursor :=
  ⟨⟨s, i.val⟩, i⟩

def emit (ws : Slice Std.U64) (big : Bool) (n : Nat) : Block :=
  wire big (core.option.Option.unwrap_or ws.val[n]? 1#u64)

def put (i : Nat) (x : Block) (later : Cursor) : Cursor :=
  { later with iter := { later.iter with slice := later.iter.slice.setAtNat i x } }

def sequenceOf (ws : Slice Std.U64) (big : Bool) (i : Nat) : Nat → List Block
  | 0 => []
  | n+1 => emit ws big i :: sequenceOf ws big (i+1) n

private theorem transfer (a b : Block) :
    core.slice.Slice.copy_from_slice core.marker.CopyU8 (Array.to_slice a) (Array.to_slice b) =
      ok (Array.to_slice b) ∧ Array.from_slice a (Array.to_slice b) = b := by
  simp [core.slice.Slice.copy_from_slice, Slice.len, Array.from_slice, Array.to_slice]

private theorem finish (ws : Slice Std.U64) (big : Bool) (s : Slice Block)
    (i : Std.Usize) (back : Cursor → Cursor) (endOf : i.val = s.val.length) :
    write_table_loop.body ws big (cursor s i) back = ok (done (back (cursor s i))) := by
  simp [write_table_loop.body, cursor, IteratorEnumerate.next_mut,
    core.slice.iter.IteratorIterMut.next, endOf]

private theorem advance (ws : Slice Std.U64) (big : Bool) (s : Slice Block)
    (i : Std.Usize) (back : Cursor → Cursor) (inside : i.val < s.val.length) :
    write_table_loop.body ws big (cursor s i) back =
      ok (cont (cursor s (inc i), fun later => back (put i.val (emit ws big i.val) later))) := by
  have bound : s.val.length < UScalar.size .Usize := by simpa using UScalar.hSize (Slice.len s)
  have sum := checkedInc i (by omega)
  have next : (inc i).val = i.val + 1 := by
    rw [inc, Std.Usize.wrapping_add_val_eq, show (1#usize).val = 1 by simp, Nat.mod_eq_of_lt (by omega)]
  simp only [write_table_loop.body, cursor, IteratorEnumerate.next_mut,
    core.slice.iter.IteratorIterMut.next, Slice.len_val, inside, ↓reduceDIte, sum, bind_ok, uncurry,
    Auth.peek, List.head?_drop, core.option.Option.copied, lift, Array.to_slice_mut, next]
  cases big <;> simp [transfer _ _ |>.1, transfer _ _ |>.2, put, emit, wire, inc]

theorem filled (ws : Slice Std.U64) (big : Bool) (s : Slice Block)
    (i : Std.Usize) (back : Cursor → Cursor) (n : Nat) (len : i.val + n = s.val.length) :
    write_table_loop (cursor s i) back ws big ⦃ r =>
      ∃ later, r = back later ∧ later.iter.slice.val =
        s.val.take i.val ++ sequenceOf ws big i.val n ⦄ := by
  induction n generalizing i back with
  | zero =>
    rw [write_table_loop, loop.eq_1]
    simp only [finish _ _ _ _ _ len, bind_ok, WP.spec_ok]
    exact ⟨cursor s i, rfl, by simp [sequenceOf, cursor, show i.val = s.val.length from len]⟩
  | succ n ih =>
    have inside : i.val < s.val.length := by omega
    have bound : s.val.length < UScalar.size .Usize := by simpa using UScalar.hSize (Slice.len s)
    have next : (inc i).val = i.val + 1 := by
      rw [inc, Std.Usize.wrapping_add_val_eq, show (1#usize).val = 1 by simp, Nat.mod_eq_of_lt (by omega)]
    rw [write_table_loop, loop.eq_1]
    simp only [advance ws big s i back inside, bind_ok]
    apply WP.spec_mono (ih (inc i) (fun later => back (put i.val (emit ws big i.val) later)) (by omega))
    rintro _ ⟨later,rfl,h⟩
    refine ⟨_,rfl,?_⟩
    simp only [put, Slice.setAtNat, Slice.from_val]
    rw [h, next, List.take_succ_eq_append_getElem inside, List.append_assoc,
      List.set_append_right _ _ (by simp [inside.le])]
    simp [inside.le, sequenceOf]

#print axioms filled
end Relr.Extracted.AuthSites
