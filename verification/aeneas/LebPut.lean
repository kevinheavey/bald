import WireBits
import SignedLeb
import LinkBytes

/-! Bald's LEB128 writers append the bytes of the reference linkers' `putUnsigned`
and `putSigned`, for every 64-bit value. -/
open Aeneas Aeneas.Std Result bald_binary_write LinkBytes
namespace LebPut

theorem unsigned (n : Nat) : bytes (Wasm.Wire.leb n) = CoreLink.putUnsigned n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Wasm.Wire.leb,CoreLink.putUnsigned]
    split
    · exact congrArg CoreLink.single (raw_ofNat _ n (by simp; omega))
    · rw [bytes_cons,ih (n / 128) (by omega),raw_ofNat _ (n % 128 + 128) (by simp)]

theorem signed (v : Int) : bytes (SignedLeb.encode v) = CoreLink.putSigned v := by
  generalize size : v.natAbs = m
  induction m using Nat.strongRecOn generalizing v with
  | ind m ih =>
    rw [SignedLeb.encode,CoreLink.putSigned]
    split
    · exact congrArg CoreLink.single (raw_ofNat _ _ (SignedLeb.last_val v))
    · rw [bytes_cons,ih (v / 128).natAbs (by omega) _ rfl,raw_ofNat _ _ (SignedLeb.more_val v)]

private theorem pending (v : Buffer) (n : Std.U64) (room : v.val.length + (Wasm.Wire.leb n.val).length ≤ Std.Usize.max) :
    ∃ w r, write_uleb128_loop v n = ok (w,r) ∧ r.val < 16384 ∧
      w.val ++ Wasm.Wire.leb r.val = v.val ++ Wasm.Wire.leb n.val := by
  rw [write_uleb128_loop,loop.eq_def]
  by_cases large : n ≥ 16384#u64
  · have big : 16384 ≤ n.val := large
    have pair := Wasm.Wire.pair n.val big
    rw [pair,List.length_cons,List.length_cons] at room
    obtain ⟨u,add,data⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 v
      (Std.Array.make 2#usize [Wasm.Wire.part n.val true,Wasm.Wire.part (n.val / 128) true]).to_slice
      (fun _ _ => rfl) (by simp [Array.to_slice]; omega))
    have rest : (Wasm.Wire.shift n 14).val = n.val / 16384 := Wasm.Wire.shiftVal n 14
    obtain ⟨w,r,next,lo,eq⟩ := pending u (Wasm.Wire.shift n 14) (by
      rw [rest,data,List.length_append]; simp [Array.to_slice]; omega)
    unfold write_uleb128_loop at next
    refine ⟨w,r,?_,lo,?_⟩
    · have seven : (Wasm.Wire.shift n 7).val = n.val / 128 := Wasm.Wire.shiftVal n 7
      simpa only [write_uleb128_loop.body,Wasm.Wire.threshold,bind_ok,ite_eq_left large,Wasm.Wire.cut,
        Wasm.Wire.advance,lift,Wasm.Wire.marked,seven,add] using next
    · rw [eq,rest,data,pair,List.append_assoc]
      rfl
  · refine ⟨v,n,?_,by simp at large; exact large,rfl⟩
    simp only [write_uleb128_loop.body,Wasm.Wire.liftedThreshold,bind_ok,ite_eq_right large]
termination_by n.val
decreasing_by omega

theorem write_uleb128_put (out : Buffer) (n : Std.U64) :
    Puts out (CoreLink.putUnsigned n.val) (write_uleb128 out n) := by
  intro room
  rw [← unsigned] at room ⊢
  rw [bytes_size] at room
  suffices ∃ w, write_uleb128 out n = ok w ∧ w.val = out.val ++ Wasm.Wire.leb n.val by
    obtain ⟨w,run,data⟩ := this
    exact ⟨w,run,by rw [data,bytes_append]⟩
  obtain ⟨w,r,step,lo,eq⟩ := pending out n room
  have left := congrArg List.length eq
  rw [List.length_append,List.length_append] at left
  by_cases long : r ≥ 128#u64
  · have big : 128 ≤ r.val := long
    have last : (Wasm.Wire.shift r 7).val < 128 := by rw [Wasm.Wire.shiftVal]; omega
    have digits : Wasm.Wire.leb r.val = [Wasm.Wire.part r.val true,Wasm.Wire.part (Wasm.Wire.shift r 7).val false] := by
      rw [Wasm.Wire.leb,ite_eq_right (by omega),Wasm.Wire.leb,ite_eq_left (by omega),Wasm.Wire.shiftVal]
      rfl
    rw [digits] at eq left
    obtain ⟨u,add,data⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 w
      (Std.Array.make 2#usize [Wasm.Wire.part r.val true,Wasm.Wire.part (Wasm.Wire.shift r 7).val false]).to_slice
      (fun _ _ => rfl) (by simp [Array.to_slice]; simp at left; omega))
    refine ⟨u,?_,data.trans eq⟩
    simp only [write_uleb128,step,bind_ok,uncurry,ite_eq_left long,Wasm.Wire.cut,lift,
      Wasm.Wire.marked,Wasm.Wire.bare _ last,add]
  · have small : r.val < 128 := by simpa using long
    have digits : Wasm.Wire.leb r.val = [Wasm.Wire.part r.val false] := by rw [Wasm.Wire.leb,ite_eq_left small]
    rw [digits] at eq left
    obtain ⟨u,add,data⟩ := Straight.result (alloc.vec.Vec.push_spec w (Wasm.Wire.part r.val false)
      (by simp at left; omega))
    refine ⟨u,?_,data.trans eq⟩
    simp only [write_uleb128,step,bind_ok,uncurry,ite_eq_right long,lift,Wasm.Wire.bare _ small,add]

theorem write_sleb128_put (out : Buffer) (v : Std.I64) :
    Puts out (CoreLink.putSigned v.val) (write_sleb128 out v) := by
  intro room
  rw [← signed] at room ⊢
  rw [bytes_size] at room
  obtain ⟨w,run,data⟩ := SignedLeb.write_sleb128_encodes out v room
  exact ⟨w,run,by rw [data,bytes_append]⟩

#print axioms write_uleb128_put
#print axioms write_sleb128_put

end LebPut
