import Straight
import CoreLinkCodec

/-! Rust's byte vectors as the byte arrays of the reference linkers. `Puts`
says that a translated writer appends exactly the bytes a codec writes. -/
open Aeneas Aeneas.Std Result
namespace LinkBytes

abbrev Buffer := alloc.vec.Vec Std.U8

def raw (b : Std.U8) : UInt8 := ⟨b.bv⟩

def bytes (l : List Std.U8) : ByteArray := (l.map raw).toByteArray

@[simp] theorem bytes_nil : bytes [] = .empty := rfl

@[simp] theorem bytes_append (a b : List Std.U8) : bytes (a ++ b) = bytes a ++ bytes b := by
  simp [bytes]

@[simp] theorem bytes_size (l : List Std.U8) : (bytes l).size = l.length := by
  simp [bytes]

theorem bytes_cons (b : Std.U8) (l : List Std.U8) : bytes (b :: l) = CoreLink.single (raw b) ++ bytes l :=
  bytes_append [b] l

theorem raw_ofNat (b : Std.U8) (n : Nat) (h : b.val = n) : raw b = .ofNat n := by
  subst h
  apply UInt8.toNat.inj
  simp [raw]

/-- If there is room, the writer succeeds and appends `s`. -/
def Puts (out : Buffer) (s : ByteArray) (action : Result Buffer) : Prop :=
  out.val.length + s.size ≤ Std.Usize.max → ∃ w, action = ok w ∧ bytes w.val = bytes out.val ++ s

theorem Puts.done (out : Buffer) : Puts out .empty (ok out) := fun _ => ⟨out,rfl,by simp⟩

theorem Puts.as {out : Buffer} {s : ByteArray} {r q : Result Buffer} (h : Puts out s r) (e : q = r) : Puts out s q := e ▸ h

theorem grown {out w : Buffer} {s : ByteArray} (h : bytes w.val = bytes out.val ++ s) :
    w.val.length = out.val.length + s.size := by
  simpa using congrArg ByteArray.size h

theorem Puts.bind {out : Buffer} {s t : ByteArray} {r : Result Buffer} {f : Buffer → Result Buffer}
    (h : Puts out s r) (k : ∀ w : Buffer, Puts w t (f w)) : Puts out (s ++ t) (Std.bind r f) := by
  intro room
  rw [ByteArray.size_append] at room
  obtain ⟨w,run,wrote⟩ := h (by omega)
  obtain ⟨z,more,rest⟩ := k w (by have := grown wrote; omega)
  exact ⟨z,by rw [run]; simpa using more,by rw [rest,wrote,ByteArray.append_assoc]⟩

/-- The last step of a writer. -/
theorem Puts.last {out : Buffer} {s : ByteArray} {r : Result Buffer} {f : Buffer → Result Buffer}
    (h : Puts out s r) (k : ∀ w : Buffer, f w = ok w) : Puts out s (Std.bind r f) := by
  have := h.bind (t := .empty) (f := f) fun w => by rw [k w]; exact .done w
  simpa using this

theorem Puts.push (out : Buffer) (b : Std.U8) : Puts out (CoreLink.single (raw b)) (alloc.vec.Vec.push out b) := by
  intro room
  obtain ⟨w,run,wrote⟩ := Straight.result (alloc.vec.Vec.push_spec out b (by simpa using room))
  exact ⟨w,run,by rw [wrote,bytes_append]; rfl⟩

theorem Puts.extend (out : Buffer) (s : Slice Std.U8) :
    Puts out (bytes s.val) (alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s) := by
  intro room
  obtain ⟨w,run,wrote⟩ := Straight.result
    (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 out s (fun _ _ => rfl) (by simpa using room))
  exact ⟨w,run,by rw [wrote,bytes_append]⟩

end LinkBytes
