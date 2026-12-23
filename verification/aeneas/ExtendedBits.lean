import PeWriteTypes
import Straight

/-! The extended DLL characteristics in the PE debug directory. Every switch on the command line decides one bit, and the
last one for a bit counts. `/CETCOMPAT` decides bit zero, which no switch can touch. -/
open Aeneas Aeneas.Std Result bald_pe_write_types characteristics
namespace ExtendedBits
set_option linter.unusedSimpArgs false

deriving instance DecidableEq for ExtendedFlag

/-- The switches on a command line, the last one first. -/
abbrev Switches := List (ExtendedFlag × Bool)

/-- What the last switch for a flag asks. A flag without a switch is off. -/
def wanted (l : Switches) (f : ExtendedFlag) : Bool := ((l.find? (·.1 = f)).map (·.2)).getD false

/-- The word that the PE format gives a set of flags, with `/CETCOMPAT` as bit zero. -/
def word (cet : Bool) (on : ExtendedFlag → Bool) : Nat :=
  (if cet then 0x1 else 0) + (if on .CetCompatStrict then 0x2 else 0) + (if on .CetIpValidationRelaxed then 0x4 else 0) +
    (if on .CetDynamicApisInProc then 0x8 else 0) + (if on .HotpatchCompatible then 0x80 else 0)

/-- Apply every switch to the default, which is zero. -/
def request : Switches → Result ExtendedCharacteristics
  | [] => ok 0#u32
  | (f,on) :: before => do
    let x ← request before
    ExtendedCharacteristics.set x f on

private def packed (a b c d : Bool) : Std.U32 := ⟨BitVec.ofNat 32 (word false fun
  | .CetCompatStrict => a | .CetIpValidationRelaxed => b | .CetDynamicApisInProc => c | .HotpatchCompatible => d)⟩

private theorem unpack (on : ExtendedFlag → Bool) : packed (on .CetCompatStrict) (on .CetIpValidationRelaxed)
    (on .CetDynamicApisInProc) (on .HotpatchCompatible) = ⟨BitVec.ofNat 32 (word false on)⟩ := rfl

private theorem one (a b c d : Bool) (f : ExtendedFlag) (on : Bool) : ExtendedCharacteristics.set (packed a b c d) f on =
    ok (packed (if .CetCompatStrict = f then on else a) (if .CetIpValidationRelaxed = f then on else b)
      (if .CetDynamicApisInProc = f then on else c) (if .HotpatchCompatible = f then on else d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> cases on <;>
    (simp only [ExtendedCharacteristics.set,Bool.false_eq_true,ite_true,ite_false,lift,bind_ok]; apply congrArg ok; decide +kernel)

private theorem later (f g : ExtendedFlag) (on : Bool) (l : Switches) :
    wanted ((f,on) :: l) g = if g = f then on else wanted l g := by
  by_cases h : g = f
  · subst h; simp [wanted]
  · simp [wanted,h,Ne.symm h]

theorem set_exact (l : Switches) : request l = ok ⟨BitVec.ofNat 32 (word false (wanted l))⟩ := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    obtain ⟨f,on⟩ := s
    simp only [request,ih,bind_ok]
    rw [← unpack,one,← unpack]
    simp only [later]

/-- The record holds exactly the bits that were asked for. -/
theorem encoded_exact (l : Switches) (cet : Bool) :
    ∃ r, (do let x ← request l; ExtendedCharacteristics.encoded x cet) = ok r ∧ r.val = word cet (wanted l) := by
  simp only [set_exact,bind_ok]
  rw [← unpack]
  simp only [word]
  generalize wanted l .CetCompatStrict = a
  generalize wanted l .CetIpValidationRelaxed = b
  generalize wanted l .CetDynamicApisInProc = c
  generalize wanted l .HotpatchCompatible = d
  refine ⟨_,by simp only [ExtendedCharacteristics.encoded,lift,bind_ok]; rfl,?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases cet <;> decide +kernel

/-- An image that can be patched while it runs needs six bytes before each function. -/
theorem padding_exact (l : Switches) (bytes : Std.U32) :
    (do let x ← request l; ExtendedCharacteristics.accepts_function_padding x bytes) =
      ok (!wanted l .HotpatchCompatible || decide (6 ≤ bytes.val)) := by
  simp only [set_exact,bind_ok]
  rw [← unpack]
  generalize wanted l .CetCompatStrict = a
  generalize wanted l .CetIpValidationRelaxed = b
  generalize wanted l .CetDynamicApisInProc = c
  generalize wanted l .HotpatchCompatible = d
  have hot : (128#u32 + 0#u32 : Result Std.U32) = ok 128#u32 := (Straight.add _ _ (by simp [UScalar.max,U32.max_eq])).trans (congrArg ok (by decide +kernel))
  have hot' : Std.U32.wrapping_add 128#u32 0#u32 = 128#u32 := by decide +kernel
  simp only [ExtendedCharacteristics.accepts_function_padding,hot,hot',lift,bind_ok]
  have off : packed a b c d &&& UScalar.cast .U32 128#u32 = 0#u32 ↔ d = false := by
    cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel
  cases d
  · rw [ite_eq_left (off.mpr rfl)]; rfl
  · rw [ite_eq_right (fun h => by simpa using off.mp h)]; rfl

#print axioms set_exact
#print axioms encoded_exact
#print axioms padding_exact
end ExtendedBits
