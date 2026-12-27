import KeyBitmap
import LinkKeyRank

/-! One little-endian load and a wrapping multiply compress eight
individual presence bytes into a byte of the occurrence bitmap. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Keys
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

abbrev Chunk := Std.Array Std.U8 8#usize

def presentByte (b : Bool) : BitVec 8 := if b then 1 else 0

def loaded (bs : List Bool) : BitVec 64 :=
  (BitVec.fromLEBytes (bs.map presentByte)).setWidth 64

def compress (w : BitVec 64) := (w * 0x0102040810204080#64) >>> 56

def packed (bs : List Bool) := (BitVec.ofBoolListLE bs).setWidth 64

private theorem eight : ∀ a b c d e f g h : Bool,
    compress (loaded [a,b,c,d,e,f,g,h]) = packed [a,b,c,d,e,f,g,h] := by
  decide +kernel

theorem byte_eq (bs : List Bool) (len : bs.length = 8) :
    compress (loaded bs) = packed bs := by
  obtain ⟨a,t₁,h₁,l₁⟩ := List.length_eq_succ_iff.mp len
  obtain ⟨b,t₂,h₂,l₂⟩ := List.length_eq_succ_iff.mp l₁
  obtain ⟨c,t₃,h₃,l₃⟩ := List.length_eq_succ_iff.mp l₂
  obtain ⟨d,t₄,h₄,l₄⟩ := List.length_eq_succ_iff.mp l₃
  obtain ⟨e,t₅,h₅,l₅⟩ := List.length_eq_succ_iff.mp l₄
  obtain ⟨f,t₆,h₆,l₆⟩ := List.length_eq_succ_iff.mp l₅
  obtain ⟨g,t₇,h₇,l₇⟩ := List.length_eq_succ_iff.mp l₆
  obtain ⟨h,t₈,h₈,l₈⟩ := List.length_eq_succ_iff.mp l₇
  rw [← h₁,← h₂,← h₃,← h₄,← h₅,← h₆,← h₇,← h₈,List.length_eq_zero_iff.mp l₈]
  exact eight a b c d e f g h

def marks (chunk : Chunk) : List Bool := chunk.val.map (· == 1#u8)

theorem mark_count (chunk : Chunk) : (marks chunk).length = 8 := by simp [marks]

def Binary (chunk : Chunk) : Prop := ∀ x ∈ chunk.val, x = 0#u8 ∨ x = 1#u8

theorem read_chunk {chunk : Chunk} (valid : Binary chunk) :
    (core.num.U64.from_le_bytes chunk).bv = loaded (marks chunk) := by
  have bytes : (marks chunk).map presentByte = chunk.val.map Std.U8.bv := by
    rw [marks,List.map_map]
    apply List.map_congr_left
    intro x m
    rcases valid x m with rfl | rfl <;> rfl
  change (BitVec.fromLEBytes (chunk.val.map Std.U8.bv)).cast (by simp) = _
  rw [loaded,bytes]
  rw [← BitVec.setWidth_eq ((BitVec.fromLEBytes (chunk.val.map Std.U8.bv)).cast
    (show 8 * (chunk.val.map Std.U8.bv).length = 64 by simp)),BitVec.setWidth_cast]

private theorem multiply (w : Std.U64) :
    core.num.U64.wrapping_mul w 0x0102040810204080#u64 >>> 56#i32 =
      ok (⟨compress w.bv⟩ : Std.U64) := by
  rw [core.num.U64.wrapping_mul,UScalar.wrapping_mul]
  rfl

theorem compressed {chunk : Chunk} (valid : Binary chunk) :
    KeyBitmap.pack_byte chunk = ok ⟨packed (marks chunk)⟩ := by
  rw [KeyBitmap.pack_byte,lift,bind_ok,lift,bind_ok]
  -- The shift is by 56 in both translations, since 56 % 64 = 56.
  change core.num.U64.wrapping_mul (core.num.U64.from_le_bytes chunk) 0x0102040810204080#u64 >>> 56#i32 = _
  rw [multiply,read_chunk valid,byte_eq _ (mark_count chunk)]

theorem bit_of_packed (bs : List Bool) (i : Nat) (small : i < 64) :
    (packed bs).getLsbD i = bs.getD i false := by
  simp [packed,small]

end LinkReference.Keys
