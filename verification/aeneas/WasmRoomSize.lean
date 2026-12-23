import LinkBytes
import OverflowMode
import WasmRoom

/-! A size with room to grow is a padded five-byte number. WasmFive follows the
same loop in the translation of the section proofs. -/
open Aeneas Aeneas.Std Result bald_wasm_room LinkBytes OverflowMode
namespace WasmRoomSize

def piece (v : Std.U32) (i : Nat) (flag : Std.U8) : Std.U8 :=
  UScalar.cast .U8 ((⟨v.bv >>> i⟩ : Std.U32) &&& 127#u32) ||| flag

def bytes5 (v : Std.U32) : List Std.U8 :=
  [piece v 0 128#u8, piece v 7 128#u8, piece v 14 128#u8, piece v 21 128#u8, piece v 28 0#u8]

def field (v : Std.U32) : Std.Array Std.U8 5#usize :=
  Std.Array.from (bytes5 v) (by rfl)

private theorem addIndex (a b : Std.Usize) (h : b.val = a.val + 1) :
    a + 1#usize = ok b := by
  obtain ⟨j,run,hj⟩ := Straight.result
    (UScalar.add_spec (x := a) (y := 1#usize) (by scalar_tac))
  rw [run,show j = b by apply UScalar.eq_of_val_eq; simp_all]

private theorem mulIndex (a b : Std.Usize) (h : b.val = 7 * a.val) :
    7#usize * a = ok b := by
  obtain ⟨j,run,hj⟩ := Straight.result
    (UScalar.mul_spec (x := 7#usize) (y := a) (by scalar_tac))
  rw [run,show j = b by apply UScalar.eq_of_val_eq; simp_all]

private theorem shift (v : Std.U32) (a : Std.Usize) (h : a.val < 32) :
    v >>> a = ok (⟨v.bv >>> a.val⟩ : Std.U32) := by
  change UScalar.shiftRight v a.val = _
  rw [UScalar.shiftRight,ite_eq_left (by simpa)]
  rfl

abbrev Index := core.iter.adapters.enumerate.Enumerate (core.slice.iter.IterMut Std.U8)

def zeros : Std.Array Std.U8 5#usize := Std.Array.repeat 5#usize 0#u8

def index (n : Std.Usize) : Index := ⟨⟨zeros.to_slice,n.val⟩,n⟩

def assign (prev : Index → Index) (i : Nat) (byte : Std.U8) (later : Index) : Index :=
  prev { later with iter := { later.iter with slice := later.iter.slice.setAtNat i byte } }

private theorem write (v : Std.U32) (i j k : Std.Usize) (prev : Index → Index)
    (lt : i.val < 5) (inc : j.val = i.val + 1) (mul : k.val = 7 * i.val) :
    padded_loop.body v (index i) prev = ok (.cont (index j,
      assign prev i.val (piece v k.val (if i.val < 4 then 128#u8 else 0#u8)))) := by
  have count := addIndex _ _ inc
  have times := mulIndex _ _ mul
  have shifted := shift v k (by omega)
  by_cases last : i.val < 4 <;>
    simp [padded_loop.body,index,zeros,Array.repeat,lt,inc,piece,
      core.iter.adapters.enumerate.IteratorEnumerate.next_mut,
      core.slice.iter.IteratorIterMut.next,lift,count,mulSize times,right32 shifted,last] <;> rfl

private theorem stop (v : Std.U32) (prev : Index → Index) :
    padded_loop.body v (index 5#usize) prev = ok (.done (prev (index 5#usize))) := by
  simp [padded_loop.body,index,zeros,Array.repeat,
    core.iter.adapters.enumerate.IteratorEnumerate.next_mut,
    core.slice.iter.IteratorIterMut.next]

private theorem five (v : Std.U32) :
    padded_loop (index 0#usize) (fun x => x) v = ok
      (assign (assign (assign (assign (assign (fun x => x)
        0 (piece v 0 128#u8)) 1 (piece v 7 128#u8)) 2 (piece v 14 128#u8))
        3 (piece v 21 128#u8)) 4 (piece v 28 0#u8) (index 5#usize)) := by
  unfold padded_loop
  rw [loop.eq_def]
  simp only [write v 0#usize 1#usize 0#usize _ (by simp) (by simp) (by simp),bind_ok]
  rw [loop.eq_def]
  simp only [write v 1#usize 2#usize 7#usize _ (by simp) (by simp) (by simp),bind_ok]
  rw [loop.eq_def]
  simp only [write v 2#usize 3#usize 14#usize _ (by simp) (by simp) (by simp),bind_ok]
  rw [loop.eq_def]
  simp only [write v 3#usize 4#usize 21#usize _ (by simp) (by simp) (by simp),bind_ok]
  rw [loop.eq_def]
  simp only [write v 4#usize 5#usize 28#usize _ (by simp) (by simp) (by simp),bind_ok]
  rw [loop.eq_def]
  simp [stop]

private theorem encoded (v : Std.U32) : padded v = ok (field v) := by
  simp only [padded,core.slice.Slice.iter_mut,core.iter.traits.iterator.Iterator.enumerate.trait_default_mut,
    lift,bind_ok,uncurry,Array.to_slice_mut]
  change Aeneas.Std.bind (padded_loop (index 0#usize) (fun x => x) v)
    (fun it => ok (zeros.from_slice it.iter.slice)) = _
  rw [five,bind_ok]
  apply congrArg Result.ok
  apply Std.Array.ext
  simp [assign,index,zeros,Array.repeat,field,bytes5,Slice.setAtNat]

private theorem low (v : Std.U32) (i : Nat) :
    (UScalar.cast .U8 ((⟨v.bv >>> i⟩ : Std.U32) &&& 127#u32)).val =
      v.val / 2^i % 128 := by
  have shift : (⟨v.bv >>> i⟩ : Std.U32).val = v.val >>> i := BitVec.toNat_ushiftRight v.bv i
  rw [UScalar.cast_val_eq,UScalar.val_and,shift,Nat.shiftRight_eq_div_pow]
  have mod : (v.val / 2^i &&& (127#u32).val) = v.val / 2^i % 128 :=
    Nat.and_two_pow_sub_one_eq_mod _ 7
  rw [mod,Nat.mod_eq_of_lt]
  · rw [UScalarTy.U8_numBits_eq]
    omega

private theorem marked (v : Std.U32) (i : Nat) :
    (piece v i 128#u8).val = 128 + v.val / 2^i % 128 := by
  rw [piece,UScalar.val_or,low,Nat.or_comm]
  exact (Nat.two_pow_add_eq_or_of_lt (i := 7) (by omega : v.val / 2^i % 128 < 2^7) 1).symm

private theorem bare (v : Std.U32) :
    (piece v 28 0#u8).val = v.val / 2^28 := by
  have bound : v.val < 2^32 := v.bv.isLt
  rw [piece,UScalar.val_or,low]
  change (v.val / 2^28 % 128) ||| 0 = _
  rw [Nat.or_zero,Nat.mod_eq_of_lt (by omega)]

private theorem raw_of (b : Std.U8) (n : Nat) (h : b.val = n % 256) : raw b = UInt8.ofNat n := by
  apply UInt8.toNat_inj.mp
  simp [raw,h]

theorem padded_ok (v : Std.U32) : ∃ r, padded v = ok r ∧ r.val.map raw = CoreLink.padded 5 v.val := by
  have bound : v.val < 2^32 := v.bv.isLt
  refine ⟨field v,encoded v,?_⟩
  change [raw _,raw _,raw _,raw _,raw _] = _
  simp only [CoreLink.padded]
  rw [raw_of _ (v.val % 128 + 128) (by rw [marked]; omega),raw_of _ (v.val / 128 % 128 + 128) (by rw [marked]; omega),
    raw_of _ (v.val / 128 / 128 % 128 + 128) (by rw [marked]; omega),
    raw_of _ (v.val / 128 / 128 / 128 % 128 + 128) (by rw [marked]; omega),
    raw_of _ (v.val / 128 / 128 / 128 / 128) (by rw [bare]; omega)]

#print axioms padded_ok

end WasmRoomSize
