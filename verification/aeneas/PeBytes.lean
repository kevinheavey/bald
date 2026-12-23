import PeLinkTablesMemory
import StubBytes

/-! Bytes of a translated Rust buffer as the PE reference sees them: `raw`
turns them into the reference's bytes, and a part of the buffer that is
known gives the memory an image has there. -/
open Aeneas Aeneas.Std Result
namespace PeBytes

def raw (l : List Std.U8) : List UInt8 := l.map fun b => ⟨b.bv⟩

@[simp] theorem raw_length (l : List Std.U8) : (raw l).length = l.length := by simp [raw]
@[simp] theorem raw_append (x y : List Std.U8) : raw (x ++ y) = raw x ++ raw y := by simp [raw]
@[simp] theorem raw_nil : raw [] = [] := rfl

theorem raw_flatMap (l : List α) (f : α → List Std.U8) : raw (l.flatMap f) = l.flatMap fun x => raw (f x) := by
  simp [raw,List.map_flatMap]

theorem raw_zeros (n : Nat) : raw (List.replicate n 0#u8) = PeLink.Tables.leBytes n 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [raw,List.replicate_succ,PeLink.Tables.leBytes] using ih

/-- A list of bytes is the little-endian form of the number it spells. -/
theorem raw_spells (l : List Std.U8) : raw l = PeLink.Tables.leBytes l.length (Stub.unsigned l) := by
  induction l with
  | nil => rfl
  | cons b r ih =>
    have small : b.val < 256 := by scalar_tac
    simp only [raw,List.map_cons,List.length_cons,PeLink.Tables.leBytes,Stub.unsigned] at ih ⊢
    rw [ih,show (b.val+256*Stub.unsigned r)/256 = Stub.unsigned r by omega]
    congr 1
    apply UInt8.toNat_inj.mp
    simp only [Nat.toUInt8_eq,UInt8.toNat_ofNat']
    change b.val = _
    omega

private theorem spelled {n : Nat} (v : BitVec (8*n)) :
    Stub.unsigned (v.toLEBytes.map (@UScalar.mk .U8)) = v.toNat := by
  rw [← Stub.little]
  have same : (v.toLEBytes.map (@UScalar.mk .U8)).map Std.U8.bv = v.toLEBytes := by
    rw [List.map_map]; exact List.map_id _
  rw [same,BitVec.fromLEBytes_toLEBytes (by omega)]
  simp

theorem raw16 (v : Std.U16) : raw (core.num.U16.to_le_bytes v).val = PeLink.Tables.leBytes 2 v.val := by
  rw [raw_spells]; congr 1
  · simp
  · have := spelled (n := 2) v.bv
    simpa [core.num.U16.to_le_bytes] using this

theorem raw32 (v : Std.U32) : raw (core.num.U32.to_le_bytes v).val = PeLink.Tables.leBytes 4 v.val := by
  rw [raw_spells]; congr 1
  · simp
  · have := spelled (n := 4) v.bv
    simpa [core.num.U32.to_le_bytes] using this

theorem raw64 (v : Std.U64) : raw (core.num.U64.to_le_bytes v).val = PeLink.Tables.leBytes 8 v.val := by
  rw [raw_spells]; congr 1
  · simp
  · have := spelled (n := 8) v.bv
    simpa [core.num.U64.to_le_bytes] using this

theorem extend (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8) (room : v.val.length+s.val.length ≤ Std.Usize.max) :
    ∃ w, alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok w ∧ w.val = v.val ++ s.val :=
  Straight.result (alloc.vec.Vec.extend_from_slice_spec _ _ _ (fun _ _ => rfl) room)

theorem whole {n : Std.Usize} (a : Array α n) : a.to_slice.val = a.val := by simp [Array.to_slice]

theorem viewed (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]

/-- `?` passes an error on unchanged. -/
theorem fails {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T (core.convert.FromSame E) (.Err e) =
      ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

/-- An image that holds the whole buffer holds each known part of it. -/
theorem held {m : PeLink.Tables.Memory} {a : Nat} {l x : List UInt8} (k : Nat)
    (h : m.Holds a l) (part : (l.drop k).take x.length = x) (room : k ≤ l.length) :
    m.Holds (a+k) x := by
  have split : l = l.take k ++ (x ++ (l.drop k).drop x.length) := by
    conv_lhs => rw [← List.take_append_drop k l,← List.take_append_drop x.length (l.drop k)]
    rw [part]
  rw [split,PeLink.Tables.Memory.holds_append,PeLink.Tables.Memory.holds_append] at h
  simpa [Nat.min_eq_left room] using h.2.1

end PeBytes
