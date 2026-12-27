import PatchJumps

/-! Execute a forwarding jump from its bytes. The destination is not a
parameter of the reader. Both the guarded and bare encodings are admitted. -/
open Aeneas Aeneas.Std Result bald_elf_replace_arch
namespace IncrementalElfLeads

private theorem signedCast {m n : Nat} (h : m = n) (x : BitVec m) :
    (x.cast h).toInt = x.toInt := by subst n; rfl

private theorem displacement (d : Std.I32) : Stub.signed (disp d) = d.val := by
  rw [disp,← Stub.offset32]
  change ((BitVec.fromLEBytes ((core.num.I32.to_le_bytes d).val.map Std.U8.bv)).cast
    (by simp) : BitVec 32).toInt = _
  rw [signedCast,core.num.I32.to_le_bytes,Array.from_val,List.map_map]
  change (BitVec.fromLEBytes (d.bv.toLEBytes.map id)).toInt = _
  rw [List.map_id,BitVec.fromLEBytes_toLEBytes (by decide),signedCast]
  rfl

def jump (pc : Nat) (bytes : List Std.U8) : Option Nat :=
  let op := if bytes.length = 9 then [0xf3#u8,0x0f#u8,0x1e#u8,0xfa#u8,0xe9#u8] else [0xe9#u8]
  if bytes.length = op.length + 4 ∧ bytes.take op.length = op then
    some ((((pc + bytes.length : Nat) : Int) + Stub.signed (bytes.drop op.length)) % 2^64).toNat
  else none

theorem forwarded {guarded pc body code}
    (run : Machine.thunk .X86_64 guarded pc body = ok (.Ok code)) :
    jump pc.val code.val = some body.val := by
  obtain ⟨r,eq,spec⟩ := thunk_exact guarded pc body
  rw [run,ok.injEq] at eq
  subst r
  obtain ⟨d,bytes,_,hit⟩ := spec
  have size : (disp d).length = 4 := by simp [disp]
  unfold Reaches at hit
  rw [bytes] at hit ⊢
  cases guarded <;> simp [jump,size,displacement] at hit ⊢ <;> omega

/-- A short jump cannot stand in for an out-of-range destination. -/
theorem refused (guarded : Bool) (pc body : Std.U64)
    (far : ∀ d : Std.I32, ¬Reaches (pc.val + if guarded then 9 else 5) d.val body.val) :
    ∃ msg, Machine.thunk .X86_64 guarded pc body = ok (.Err msg) := by
  obtain ⟨r,eq,spec⟩ := thunk_exact guarded pc body
  cases r with
  | Err msg => exact ⟨msg,eq⟩
  | Ok code =>
    obtain ⟨d,bytes,_,hit⟩ := spec
    apply False.elim
    apply far d
    have size : code.val.length = if guarded then 9 else 5 := by
      rw [bytes]; cases guarded <;> simp [disp]
    rw [size] at hit
    exact hit

#print axioms forwarded
#print axioms refused
end IncrementalElfLeads
