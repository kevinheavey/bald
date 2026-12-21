import WireLocals

/-! A command adapter declares no new locals. Constructor and destructor
calls bracket the forwarded arguments and target call when present. -/
open Aeneas Aeneas.Std Result wire
namespace Wasm.Wire

def call : Option Std.U32 → Bytes
  | none => []
  | some n => operand 16#u8 n.val

def dispatch (v : Buffer) : Option Std.U32 → Result Buffer
  | none => ok v
  | some n => emit v 16#u8 n

theorem bracket (v : Buffer) (f : Option Std.U32)
    (room : v.val.length + (call f).length ≤ Std.Usize.max) :
    Appends v (call f) (dispatch v f) := by
  cases f with
  | none => exact ⟨v,rfl,by simp [call]⟩
  | some n => exact instruction v 16#u8 n room

def body (before : Option Std.U32) (arity target : Std.U32) (after : Option Std.U32) : Bytes :=
  [0#u8] ++ call before ++ locals 0 arity.val ++ operand 16#u8 target.val ++ call after ++ [11#u8]

def start : Buffer :=
  alloc.slice.Slice.into_vec (Std.Array.make 1#usize [0#u8]).to_slice

theorem shape (before : Option Std.U32) (arity target : Std.U32) (after : Option Std.U32)
    (room : (body before arity target after).length ≤ Std.Usize.max) :
    ∃ w, wrapper_body before arity target after = ok w ∧ w.val = body before arity target after := by
  simp only [body,List.length_append,operand,List.length_cons,List.length_nil] at room
  have z : start.val = [0#u8] := rfl
  obtain ⟨v,first,head⟩ := bracket start before (by simp [z]; omega)
  obtain ⟨u,args,mid⟩ := forward arity.val 0#u32 arity v (by simp) (by simp [head,z]; omega)
  have argsData : u.val = [0#u8] ++ call before ++ locals 0 arity.val := by
    simp only [mid,head,z]; rfl
  obtain ⟨p,op,opcode⟩ := push u 16#u8 (by simp [argsData]; omega)
  obtain ⟨q,code,number⟩ := index p target (by simp [opcode,argsData]; omega)
  obtain ⟨r,last,tail⟩ := bracket q after (by simp [number,opcode,argsData]; omega)
  obtain ⟨w,stop,data⟩ := push r 11#u8 (by simp [tail,number,opcode,argsData]; omega)
  refine ⟨w,?_,?_⟩
  · unfold wrapper_body
    simp only [lift,bind_ok]
    change (do
      let a ← dispatch start before
      let b ← wrapper_body_loop ⟨0#u32,arity⟩ a
      let c ← alloc.vec.Vec.push b 16#u8
      let d ← uint c target
      let e ← dispatch d after
      alloc.vec.Vec.push e 11#u8) = _
    simp [first,args,op,code,last,stop]
  · simp [data,tail,number,opcode,argsData,body,operand]

theorem callBound (f : Option Std.U32) : (call f).length ≤ 6 := by
  cases f with
  | none => decide
  | some i => simp [call,operand]; have := short32 i; omega

/-- On a 64-bit host even the largest parameter count fits the vector model. -/
theorem wrapper (before : Option Std.U32) (arity target : Std.U32) (after : Option Std.U32)
    (host : Std.Usize.max = 2^64 - 1) :
    ∃ w, wrapper_body before arity target after = ok w ∧
      w.val = body before arity target after ∧ w.val.length ≤ 6 * arity.val + 20 := by
  have n : arity.val < 2^32 := arity.bv.isLt
  have bound : (body before arity target after).length ≤ 6 * arity.val + 20 := by
    have := callBound before
    have := callBound after
    have := short32 target
    have := extent 0 arity.val (by omega)
    simp only [body,List.length_append,List.length_cons,operand,List.length_nil]; omega
  obtain ⟨w,run,eq⟩ := shape before arity target after (by omega)
  exact ⟨w,run,eq,eq.symm ▸ bound⟩

#print axioms bracket
#print axioms shape
#print axioms wrapper

end Wasm.Wire
