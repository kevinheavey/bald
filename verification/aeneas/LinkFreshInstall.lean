import LinkFreshStore

/-! Interpret the stores of the static portion of basic::apply with the
generated Rust functions. A failed guard has no successful write.
Diagnostic formatting and inspection mode are outside this projection. -/
open Aeneas Aeneas.Std Result bald_output_apply_util
open LinkLayout LinkRepair.Extracted
open Relr.Store (Write)
namespace LinkReference.Fresh
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def transfer (s : Buffer) (loc i : Nat) (w : Option Write) (out : Result (Option Buffer)) : Prop :=
  match w with
  | none => out = ok none
  | some w => ∃ t, out = ok (some t) ∧ w.offset = loc + i ∧
      t.val.map UScalar.val = (s.val.take i).map UScalar.val ++ w.bytes ++
        (s.val.drop (i + w.bytes.length)).map UScalar.val

def put32 (s : Buffer) (i : Std.Usize) (y : Std.U32) : Result (Option Buffer) := do
  let t ← write32_at_off s i y
  ok (some t)

def put64 (s : Buffer) (i : Std.Usize) (x : Std.I64) : Result (Option Buffer) := do
  let t ← write64_at_off s i (IScalar.hcast .U64 x)
  ok (some t)

theorem put32_eq (s : Buffer) (i : Std.Usize) (y : Std.U32) (loc : Nat) (z : Int)
    (val : y.val = (z % (256^4 : Int)).toNat) (room : i.val + 4 ≤ s.val.length) :
    transfer s loc i.val (LinkRepair.Extracted.emit loc i.val s.val.length 4 true z) (put32 s i y) := by
  obtain ⟨t,run,post⟩ := returns (narrow s i y room)
  simp [LinkRepair.Extracted.emit,room,transfer,put32,run,post,Relr.FileHistory.word,Relr.order,val,Relr.octets]

theorem put64_eq (s : Buffer) (i : Std.Usize) (x : Std.I64) (loc : Nat) (z : Int)
    (val : x.val = signed64 z) (room : i.val + 8 ≤ s.val.length) :
    transfer s loc i.val (LinkRepair.Extracted.emit loc i.val s.val.length 8 true z) (put64 s i x) := by
  obtain ⟨t,run,post⟩ := returns (wide s i (IScalar.hcast .U64 x) room)
  have y : (IScalar.hcast .U64 x).val = (z % (256^8 : Int)).toNat := by
    simp [val]
    exact signedWide z
  simp [LinkRepair.Extracted.emit,room,transfer,put64,run,post,Relr.FileHistory.word,Relr.order,y,Relr.octets]

def absGuard (x : Std.I64) (signed : Bool) : Result Bool := do
  if signed then
    let test ← check_i32 x
    match test with
    | .Ok _ => ok true
    | .Err _ => ok false
  else
    ok (decide ((IScalar.hcast .U64 x).val ≤ 4294967295))

theorem guard_eq (x : Std.I64) (z : Int) (val : x.val = signed64 z) (signed : Bool) :
    absGuard x signed = ok (fits32 (!signed) z) := by
  cases signed
  · simp [absGuard,fits32,LinkRepair.Mir.fitsUnsigned,val,signed64,modulus]
    apply Bool.eq_iff_iff.mpr
    simp
    split <;> omega
  · have h := check x z val true
    simp only [check_word32,ite_true] at h
    cases test : LinkRepair.Mir.fitsSigned z <;> simp [absGuard,h,fits32,test]

def absolute (s : Buffer) (i : Std.Usize) (x : Std.I64) (signed : Bool) : Result (Option Buffer) := do
  let permit ← absGuard x signed
  if permit then put32 s i (IScalar.hcast .U32 x) else ok none

theorem absolute_eq (s : Buffer) (i : Std.Usize) (x : Std.I64) (loc : Nat) (z : Int)
    (signed : Bool) (val : x.val = signed64 z) (room : i.val + 4 ≤ s.val.length) :
    transfer s loc i.val (LinkRepair.Extracted.emit loc i.val s.val.length 4 (fits32 (!signed) z) z)
      (absolute s i x signed) := by
  unfold absolute
  rw [guard_eq _ _ val,bind_ok]
  cases guard : fits32 (!signed) z
  · simp [LinkRepair.Extracted.emit,transfer]
  · apply put32_eq
    · simp [val]
      exact signed32 z
    · exact room

/-- The 32-bit SIZE arm calls check_word32 even in unsigned mode. -/
def size32 (s : Buffer) (i : Std.Usize) (x : Std.I64) : Result (Option Buffer) := do
  let r ← check_word32 x false
  match r with
  | .Err _ => ok none
  | .Ok _ => put32 s i (IScalar.hcast .U32 x)

theorem size32_eq (s : Buffer) (i : Std.Usize) (x : Std.I64) (loc : Nat) (z : Int)
    (val : x.val = signed64 z) (room : i.val + 4 ≤ s.val.length) :
    transfer s loc i.val (LinkRepair.Extracted.emit loc i.val s.val.length 4
      (LinkRepair.Mir.fitsUnsigned z) z) (size32 s i x) := by
  rw [size32,check _ _ val false,bind_ok]
  cases fit : LinkRepair.Mir.fitsUnsigned z
  · simp [LinkRepair.Extracted.emit,transfer]
  · apply put32_eq
    · simp [val]
      exact signed32 z
    · exact room

def size64 (s : Buffer) (i : Std.Usize) (sz : Std.U64) (a : Std.I64) : Result (Option Buffer) := do
  let v := Std.U64.wrapping_add_signed sz a
  let t ← write64_at_off s i v
  ok (some t)

theorem size64_eq (s : Buffer) (i : Std.Usize) (sz : Std.U64) (a : Std.I64) (loc : Nat)
    (room : i.val + 8 ≤ s.val.length) :
    transfer s loc i.val (LinkRepair.Extracted.emit loc i.val s.val.length 8 true
      (((sz.val : Int) + a.val) % modulus)) (size64 s i sz a) := by
  let y := Std.U64.wrapping_add_signed sz a
  have bits : y.val = ((((sz.val : Int) + a.val) % modulus) % (256^8 : Int)).toNat := by
    simp [y,Std.U64.wrapping_add_signed,modulus,Std.U64.size,Std.U64.numBits]
  obtain ⟨t,run,post⟩ := returns (wide s i y room)
  simp only [size64, show write64_at_off s i (Std.U64.wrapping_add_signed sz a) = ok t from run,bind_ok]
  simp [LinkRepair.Extracted.emit,room,transfer,post,Relr.FileHistory.word,Relr.order,bits,Relr.octets]

def relative32 (s : Buffer) (i : Std.Usize) (symbol : Std.U64) (a : Std.I64)
    (base off : Std.U64) : Result (Option Buffer) := do
  let rel ← pc32_value (UScalar.hcast .I64 symbol) a
    (UScalar.hcast .I64 (core.num.U64.wrapping_add base off))
  match rel with
  | .Ok y => put32 s i y
  | .Err _ => ok none

theorem relative_eq (s : Buffer) (i : Std.Usize) (symbol : Std.U64) (a : Std.I64)
    (base off : Std.U64) (loc : Nat) (room : i.val + 4 ≤ s.val.length) :
    let z := (((symbol.val : Int) + a.val) % modulus - ((base.val : Int) + off.val) % modulus) % modulus
    transfer s loc i.val (LinkRepair.Extracted.emit loc i.val s.val.length 4 (LinkRepair.Mir.fitsSigned z) z)
      (relative32 s i symbol a base off) := by
  intro z
  obtain ⟨r,run,post⟩ := returns (relative symbol a base off)
  rw [relative32,run,bind_ok]
  split at post <;> rename_i test
  · obtain ⟨y,rfl,val⟩ := post
    rw [test]
    exact put32_eq _ _ _ _ _ val room
  · rw [post,Bool.eq_false_iff.mpr test]
    simp [LinkRepair.Extracted.emit,transfer]

end LinkReference.Fresh
