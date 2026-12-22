import LinkRepairMath

open Aeneas Aeneas.Std Result bald_elf_replace_reloc
open LinkLayout Relr.Store Relr.Extracted

namespace LinkRepair.Extracted

def effect (s : Buffer) (loc i : Nat) (w : Option Write) (r : Reply) : Prop :=
  match w with
  | none => (∃ msg, r.1 = .Err msg) ∧ r.2 = s
  | some w => r.1 = .Ok none ∧ w.offset = loc + i ∧
      r.2.val.map UScalar.val =
        (s.val.take i).map UScalar.val ++ w.bytes ++ (s.val.drop (i + w.bytes.length)).map UScalar.val

def emit (loc i len w : Nat) (fits : Bool) (x : Int) : Option Write :=
  if fits && decide (i + w ≤ len) then
    some (Relr.FileHistory.word w false (loc + i) (x % (256 ^ w : Int)).toNat)
  else none

def finish (op : Result (Rust Unit × Buffer)) : Result Reply := do
  let (r, t) ← op
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ => ok (.Ok none, t)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r' ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (Option bald_elf_replace_reloc.Dynamic) (core.convert.FromSame String) residual
    ok (r', t)

theorem finish32 (loc : Nat) (s : Buffer) (i : Std.Usize) (y : Std.U32) (z : Int)
    (val : y.val = (z % (256^4 : Int)).toNat) :
    finish (write32 s i y) ⦃ r => effect s loc i.val (emit loc i.val s.val.length 4 true z) r ⦄ := by
  obtain ⟨⟨r,t⟩, run, spec⟩ := returns (narrow s i y)
  split at spec <;> rename_i cond <;> obtain ⟨rfl, ht⟩ := spec
  · simp [finish, run, core.result.Result.Insts.CoreOpsTry.branch, emit, cond, effect, ht,
      Relr.FileHistory.word, Relr.order, octets32, val]
    simp [Relr.octets]
    omega
  · simp [finish, run, core.result.Result.Insts.CoreOpsTry.branch, emit, cond, effect, ht,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem finish64 (loc : Nat) (s : Buffer) (i : Std.Usize) (y : Std.U64) (z : Int)
    (val : y.val = (z % (256^8 : Int)).toNat) :
    finish (write64 s i y) ⦃ r => effect s loc i.val (emit loc i.val s.val.length 8 true z) r ⦄ := by
  obtain ⟨⟨r,t⟩, run, spec⟩ := returns (wide s i y)
  split at spec <;> rename_i cond <;> obtain ⟨rfl, ht⟩ := spec
  · simp [finish, run, core.result.Result.Insts.CoreOpsTry.branch, emit, cond, effect, ht,
      Relr.FileHistory.word, Relr.order, Edit.unsigned, val]
    simp [Relr.octets]
    omega
  · simp [finish, run, core.result.Result.Insts.CoreOpsTry.branch, emit, cond, effect, ht,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

def rel32 (s : Buffer) (i : Std.Usize) (x : Std.I64) : Result Reply := do
  let r ← pc32 x
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val => finish (write32 s i val)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r' ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (Option bald_elf_replace_reloc.Dynamic) (core.convert.FromSame String) residual
    ok (r', s)

theorem rel32Eq (loc : Nat) (s : Buffer) (i : Std.Usize) (x : Std.I64) (z : Int)
    (val : x.val = signed64 z) :
    rel32 s i x ⦃ r => effect s loc i.val (emit loc i.val s.val.length 4 (Mir.fitsSigned z) z) r ⦄ := by
  obtain ⟨r, run, spec⟩ := returns (relative x z val)
  split at spec <;> rename_i cond
  · obtain ⟨y, rfl, hy⟩ := spec
    simp [rel32, run, core.result.Result.Insts.CoreOpsTry.branch, cond]
    exact finish32 loc s i y z hy
  · obtain ⟨msg, rfl⟩ := spec
    simp [rel32, run, core.result.Result.Insts.CoreOpsTry.branch, emit, cond, effect,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

def check32 (unsigned : Bool) (x : Std.I64) : Result Bool :=
  if unsigned then do
    let r ← core.convert.num.TryFromU32I64.try_from x
    core.result.Result.is_ok r
  else do
    let r ← core.convert.num.TryFromI32I64.try_from x
    core.result.Result.is_ok r

def fits32 (unsigned : Bool) (z : Int) :=
  if unsigned then Mir.fitsUnsigned z else Mir.fitsSigned z

theorem check32Eq (u : Bool) (x : Std.I64) (z : Int) (val : x.val = signed64 z) :
    check32 u x = ok (fits32 u z) := by
  cases u <;>
    simp only [check32, fits32, Mir.fitsUnsigned, Mir.fitsSigned, core.convert.num.TryFromU32I64.try_from,
      core.convert.num.TryFromI32I64.try_from, ← val, Bool.false_eq_true, ↓reduceIte] <;>
    split <;> simp [core.result.Result.is_ok] <;> omega

set_option maxRecDepth 4096 in
private theorem absMessage :
    alloc.string.String.Insts.CoreConvertFromShared0Str.from
      (toStr "a 32-bit absolute relocation is out of range") = ok "a 32-bit absolute relocation is out of range" := by
  unfold alloc.string.String.Insts.CoreConvertFromShared0Str.from
  generalize he : String.fromUTF8? _ = out
  have h : out = some "a 32-bit absolute relocation is out of range" := by rw [← he]; decide +kernel
  rw [h]

def abs32 (u : Bool) (s : Buffer) (i : Std.Usize) (x : Std.I64) : Result Reply := do
  let fits ← check32 u x
  if fits then
    finish (write32 s i (IScalar.hcast .U32 x))
  else
    let msg ← core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str
      (toStr "a 32-bit absolute relocation is out of range")
    ok (.Err msg, s)

theorem abs32Eq (loc : Nat) (s : Buffer) (i : Std.Usize) (x : Std.I64) (z : Int)
    (val : x.val = signed64 z) (u : Bool) :
    abs32 u s i x ⦃ r => effect s loc i.val (emit loc i.val s.val.length 4 (fits32 u z) z) r ⦄ := by
  unfold abs32
  rw [check32Eq u x z val]
  cases h : fits32 u z
  · simp [emit, effect, core.convert.IntoFrom.into, absMessage]
  · simp
    apply finish32
    simp [val]
    exact signed32 z

theorem wideEq (loc : Nat) (s : Buffer) (i : Std.Usize) (x : Std.I64) (z : Int)
    (val : x.val = signed64 z) :
    finish (write64 s i (IScalar.hcast .U64 x))
      ⦃ r => effect s loc i.val (emit loc i.val s.val.length 8 true z) r ⦄ := by
  apply finish64
  simp [val]
  exact signedWide z

def code : Kind → Std.U32
  | .pc32 => 2#u32
  | .plt32 => 4#u32
  | .abs64 => 1#u32
  | .abs32 => 10#u32
  | .signed32 => 11#u32
  | .pc64 => 24#u32
  | .size32 => 32#u32
  | .size64 => 33#u32
  | .abs16 => 12#u32
  | .pc16 => 13#u32
  | .abs8 => 14#u32
  | .pc8 => 15#u32
  | .literal => 0#u32

/-- Scalar fields shared by the two translated writers. The replacement
writer declines byte and halfword relocations. The Rust input reader
and the fresh dispatch and bounds checks also cover those codes. -/
def WordField (k : Kind) : Prop := k ≠ .literal ∧ 4 ≤ k.form.width

theorem castPos (p : Std.U64) (fits : p.val ≤ Std.Usize.max) :
    ∃ i, core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from p = ok (.Ok i) ∧
      i.val = p.val := by
  have spec := core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec p
  cases e : core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from p <;>
    rw [e] at spec <;> simp at spec
  obtain ⟨i, rfl, eq⟩ := spec.1 fits
  exact ⟨i, rfl, eq⟩


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem writer (k : Kind) (other : WordField k) (addr : k.isSize = false)
    (loc : Nat) (s : Buffer) (base off : Std.U64)
    (exec : Bool) (a : Std.I64) (t : Target) (c : Context) (weak : t.weak_undefined → t.address.val = 0)
    (plain : t.import = none) (fixed : c.pie = false) (host : off.val ≤ Std.Usize.max) :
    bald_elf_replace_reloc.apply s base exec (code k, off, a) t c ⦃ r =>
      effect s loc off.val (Mir.run k loc s.val.length base.val off.val t.address.val a.val) r ⦄ := by
  obtain ⟨i, cast, pos⟩ := castPos off host
  unfold bald_elf_replace_reloc.apply
  dsimp only [Aeneas.Std.uncurry]
  simp only [cast, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    lift, bind_ok]
  have diff := pcEq t.address a base off
  rw [← pos] at diff ⊢
  cases k <;> try contradiction
  all_goals try exact False.elim (by revert other; unfold WordField; decide)
  all_goals simp only [code, plain, fixed, core.option.Option.is_some, ite_self,
    Bool.false_eq_true, ↓reduceIte]
  case pc32 => exact rel32Eq loc s i _ _ diff
  case plt32 => exact rel32Eq loc s i _ _ diff
  case pc64 => exact wideEq loc s i _ _ diff
  case abs32 =>
    simp only [bald_elf_types.R_X86_64_32, ↓reduceIte]
    exact abs32Eq loc s i _ _ (wordEq t.address a) true
  case signed32 =>
    simp only [bald_elf_types.R_X86_64_32, show 11#u32 ≠ 10#u32 by decide, ↓reduceIte]
    exact abs32Eq loc s i _ _ (wordEq t.address a) false
  case abs64 =>
    cases w : t.weak_undefined <;> simp only [absolute64, w, plain, Bool.false_eq_true,
      ↓reduceIte, core.bool.Bool.then_some, lift, bind_ok]
    · exact wideEq loc s i _ _ (wordEq t.address a)
    · have zero := weak w
      have val : a.val = signed64 ((t.address.val + a.val) % modulus) := by
        have lo := a.hmin
        have hi := a.hmax
        simp [zero,signed64,modulus] at lo hi ⊢
        split_ifs <;> omega
      exact wideEq loc s i a _ val

#print axioms writer
end LinkRepair.Extracted
