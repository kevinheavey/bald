import WireEnd
import WasmIndex

/-! Command wrappers forward each parameter once, in index order. -/
open Aeneas Aeneas.Std Result wire
namespace Wasm.Wire

def operand (opcode : Std.U8) (n : Nat) : Bytes := opcode :: leb n

def emit (v : Buffer) (opcode : Std.U8) (n : Std.U32) := do
  let w ← alloc.vec.Vec.push v opcode
  uint w n

theorem instruction (v : Buffer) (opcode : Std.U8) (n : Std.U32)
    (room : v.val.length + (operand opcode n.val).length ≤ Std.Usize.max) :
    Appends v (operand opcode n.val) (emit v opcode n) := by
  simp only [operand,List.length_cons] at room
  obtain ⟨w,add,data⟩ := push v opcode (by omega)
  obtain ⟨u,write,bytes⟩ := index w n (by simp [data]; omega)
  exact ⟨u,by simp [emit,add,write],by simp [operand,bytes,data]⟩

def locals (start count : Nat) : Bytes :=
  (List.range' start count).flatMap (operand 32#u8)

theorem more (start count : Nat) :
    locals start (count+1) = operand 32#u8 start ++ locals (start+1) count := by
  simp [locals,List.range'_succ]

theorem extent (start count : Nat) (fits : start + count ≤ 2^32) :
    (locals start count).length ≤ 6 * count := by
  induction count generalizing start with
  | zero => simp [locals]
  | succ count ih =>
    have short : (leb start).length ≤ 5 := (width _ _).mpr ⟨by decide,by omega⟩
    rw [more,List.length_append,operand,List.length_cons]
    have := ih (start+1) (by omega)
    omega

theorem forward (count : Nat) (i n : Std.U32) (v : Buffer)
    (tail : i.val + count = n.val)
    (room : v.val.length + (locals i.val count).length ≤ Std.Usize.max) :
    Appends v (locals i.val count) (wrapper_body_loop ⟨i,n⟩ v) := by
  induction count generalizing i v with
  | zero =>
    have eq : i = n := UScalar.eq_of_val_eq (by simpa using tail)
    subst i
    rw [wrapper_body_loop,loop.eq_def]
    exact ⟨v,by simp [wrapper_body_loop.body,endIndex,uncurry],by simp [locals]⟩
  | succ count ih =>
    obtain ⟨j,step,next⟩ := nextIndex i n (by omega)
    rw [more,List.length_append] at room
    obtain ⟨w,add,bytes⟩ := instruction v 32#u8 i (by omega)
    obtain ⟨u,done,rest⟩ := ih j w (by omega) (by
      rw [bytes,List.length_append,step]; omega)
    have run : wrapper_body_loop.body ⟨i,n⟩ v = ok (.cont (⟨j,n⟩,w)) := by
      obtain ⟨x,put,_⟩ := push v 32#u8 (by simp only [operand,List.length_cons] at room; omega)
      simp [emit,put] at add
      simp only [wrapper_body_loop.body,next,bind_ok,uncurry,put,add]
    refine ⟨u,?_,?_⟩
    · rw [wrapper_body_loop,loop.eq_def]
      simp only [run,bind_ok]
      exact done
    · rw [rest,bytes,step,List.append_assoc,more]

#print axioms instruction
#print axioms extent
#print axioms forward

end Wasm.Wire
