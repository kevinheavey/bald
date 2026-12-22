import LinkFreshInstall
import LinkReferenceRefines

/-! Successful writes of the full linker and replacement linker agree at
every shared word or doubleword site. This file relates the scalar operations
to writes. LinkDispatch relates these operations to the translated Rust
dispatcher and its handler. -/
open Aeneas Aeneas.Std Result bald_output_apply_util
open LinkLayout LinkResolve LinkRepair.Extracted LinkReference.Extracted
namespace LinkReference.Fresh
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- The result before the outer bounds test, in terms of the generated
numeric operations. -/
def operation (k : Kind) (s : Buffer) (i : Std.Usize) (base off : Std.U64)
    (t : bald_elf_replace_reloc.Target) (a : Std.I64) : Result (Option Buffer) :=
  match k with
  | .pc32 | .plt32 => relative32 s i t.address a base off
  | .abs64 => put64 s i (word t.address a)
  | .pc64 => put64 s i (pc t.address a base off)
  | .signed32 => absolute s i (word t.address a) true
  | .abs32 => absolute s i (word t.address a) false
  | .size32 => size32 s i (word t.size a)
  | .size64 => size64 s i t.size a
  | .literal | .abs8 | .abs16 | .pc8 | .pc16 => ok none

/-- A successful write produces the entire updated buffer. Bounds and
range errors produce no write. -/
def project (k : Kind) (s : Buffer) (i : Std.Usize) (base off : Std.U64) (t : bald_elf_replace_reloc.Target)
    (a : Std.I64) : Result (Option Buffer) := do
  let fits ← field_fits s i (code k)
  if fits then operation k s i base off t a else ok none

theorem writer (k : Kind) (ordinary : WordField k) (loc : Nat) (s : Buffer)
    (i : Std.Usize) (base off : Std.U64) (t : bald_elf_replace_reloc.Target) (a : Std.I64)
    (idx : i.val = off.val) (small : s.val.length + 8 ≤ Std.Usize.max) :
    transfer s loc off.val
      (LinkRepair.Mir.run k loc s.val.length base.val off.val (operandValue k t).val a.val)
      (project k s i base off t a) := by
  obtain ⟨b,checked,hb⟩ := returns (bounds k ordinary.1 s i small)
  rw [project,checked,bind_ok,hb]
  by_cases room : i.val + k.form.width ≤ s.val.length
  · rw [decide_eq_true room,ite_eq_left rfl]
    cases k with
    | literal | abs8 | abs16 | pc8 | pc16 => exact False.elim (by revert ordinary; unfold WordField; decide)
    | pc32 | plt32 =>
      have h := relative_eq s i t.address a base off loc room
      rw [idx] at h
      exact h
    | abs64 =>
      have h := put64_eq s i _ loc _ (wordEq t.address a) room
      rw [idx] at h
      exact h
    | pc64 =>
      have h := put64_eq s i _ loc _ (pcEq t.address a base off) room
      rw [idx] at h
      exact h
    | abs32 =>
      have h := absolute_eq s i _ loc _ false (wordEq t.address a) room
      rw [idx] at h
      exact h
    | size32 =>
      have h := size32_eq s i _ loc _ (wordEq t.size a) room
      rw [idx] at h
      exact h
    | size64 =>
      have h := size64_eq s i t.size a loc room
      rw [idx] at h
      exact h
    | signed32 =>
      have h := absolute_eq s i _ loc _ true (wordEq t.address a) room
      rw [idx] at h
      exact h
  · rw [decide_eq_false room,ite_eq_right (by decide)]
    rw [idx] at room
    cases k <;> try exact False.elim (by revert ordinary; unfold WordField; decide)
    all_goals
      simp [Kind.form,Form.width] at room
      simp [LinkRepair.Mir.run,transfer,Nat.not_le.mpr room]

end LinkReference.Fresh
#print axioms LinkReference.Fresh.writer
