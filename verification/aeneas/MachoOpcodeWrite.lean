import MachoDyld
import LebPut

/-! The bytes of the opcodes that tell dyld which pointers to slide and bind. -/
open Aeneas Aeneas.Std Result bald_macho_dyld bald_macho_dyld.bald_macho_opcodes SharedTypes.bald_macho_opcodes LinkBytes
open CoreLink (single putUnsigned putSigned)
open _root_.Aeneas.Std.core.result.Result (Ok Err)
namespace MachoOpcodeWrite
set_option linter.unusedSimpArgs false

theorem deref_val {α} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]

/-- If there is room, a writer that can refuse succeeds and appends `s`. -/
def Takes (out : Buffer) (s : ByteArray) (action : Result (core.result.Result Unit Unencodable × Buffer)) : Prop :=
  out.val.length + s.size ≤ Std.Usize.max → ∃ w, action = ok (Ok (),w) ∧ bytes w.val = bytes out.val ++ s

theorem Takes.after {out : Buffer} {s t : ByteArray} {r : Result Buffer}
    {f : Buffer → Result (core.result.Result Unit Unencodable × Buffer)}
    (h : Puts out s r) (k : ∀ w : Buffer, Takes w t (f w)) : Takes out (s ++ t) (Std.bind r f) := by
  intro room
  rw [ByteArray.size_append] at room
  obtain ⟨w,run,wrote⟩ := h (by omega)
  obtain ⟨z,more,rest⟩ := k w (by have := grown wrote; omega)
  exact ⟨z,by rw [run]; simpa using more,by rw [rest,wrote,ByteArray.append_assoc]⟩

theorem Takes.then {out : Buffer} {s t : ByteArray} {r : Result (core.result.Result Unit Unencodable × Buffer)}
    {f : core.result.Result Unit Unencodable × Buffer → Result (core.result.Result Unit Unencodable × Buffer)}
    (h : Takes out s r) (k : ∀ w : Buffer, Takes w t (f (Ok (),w))) : Takes out (s ++ t) (Std.bind r f) := by
  intro room
  rw [ByteArray.size_append] at room
  obtain ⟨w,run,wrote⟩ := h (by omega)
  obtain ⟨z,more,rest⟩ := k w (by have := grown wrote; omega)
  exact ⟨z,by rw [run]; simpa using more,by rw [rest,wrote,ByteArray.append_assoc]⟩

theorem Takes.done (out : Buffer) : Takes out .empty (ok (Ok (),out)) := fun _ => ⟨out,rfl,by simp⟩

theorem Takes.end {out : Buffer} {s : ByteArray} {r : Result Buffer} (h : Puts out s r) :
    Takes out s (Std.bind r fun w => ok (Ok (),w)) := by
  simpa using Takes.after h Takes.done

private theorem leb_same : @bald_macho_dyld.bald_binary_write.write_uleb128 = @_root_.bald_binary_write.write_uleb128 := rfl
private theorem sleb_same : @bald_macho_dyld.bald_binary_write.write_sleb128 = @_root_.bald_binary_write.write_sleb128 := rfl

theorem number (w : Buffer) (n : Std.U64) : Puts w (putUnsigned n.val) (bald_macho_dyld.bald_binary_write.write_uleb128 w n) := by
  rw [leb_same]; exact LebPut.write_uleb128_put w n

theorem addend (w : Buffer) (n : Std.I64) : Puts w (putSigned n.val) (bald_macho_dyld.bald_binary_write.write_sleb128 w n) := by
  rw [sleb_same]; exact LebPut.write_sleb128_put w n

/-- An opcode with a number in its four low bits. -/
def op (code low : Nat) : ByteArray := single (.ofNat (16*code+low))

theorem put (w : Buffer) {b : Std.U8} (code low : Nat) (h : b.val = 16*code+low) :
    Puts w (op code low) (alloc.vec.Vec.push w b) := by
  have := Puts.push w b
  rwa [raw_ofNat b _ h] at this

@[simp] theorem op_size (code low : Nat) : (op code low).size = 1 := CoreLink.size_single

/-- The place that the next opcode acts on. -/
def place (code segment offset : Nat) : ByteArray := op code segment ++ putUnsigned offset

theorem low_bits (b c : Std.U8) (code : Nat) (high : b.val = 16*code) (low : c.val ≤ 15) :
    (b ||| c).val = 16*code+c.val := by
  have all : ∀ x y : BitVec 8, x.toNat % 16 = 0 → y.toNat ≤ 15 → (x ||| y).toNat = x.toNat + y.toNat := by decide +revert
  have := all b.bv c.bv (by change b.val % 16 = 0; omega) low
  change (b.bv ||| c.bv).toNat = _
  rw [this]; change b.val + c.val = _; omega

theorem put_place {out : Buffer} {b seg : Std.U8} {offset : Std.U64} {code : Nat} (high : b.val = 16*code)
    (few : seg.val ≤ 15) : Takes out (place code seg.val offset.val) (bald_macho_opcodes.put_place out b seg offset) := by
  unfold bald_macho_opcodes.put_place bald_macho_ids.OutputSegmentId.raw
  simp only [bind_ok,lift]
  rw [ite_eq_right (by scalar_tac)]
  exact Takes.after (put out code seg.val (low_bits b seg code high few)) fun w => Takes.end (number w offset)

/-- A segment that does not fit in the opcode is refused. -/
theorem refuses {out : Buffer} {b seg : Std.U8} {offset : Std.U64} (many : 15 < seg.val) :
    bald_macho_opcodes.put_place out b seg offset = ok (Err (.Segment seg),out) := by
  unfold bald_macho_opcodes.put_place bald_macho_ids.OutputSegmentId.raw
  simp only [bind_ok]
  rw [ite_eq_left (by scalar_tac)]

#print axioms put_place
#print axioms refuses

end MachoOpcodeWrite
