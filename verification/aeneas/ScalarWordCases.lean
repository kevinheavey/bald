import ElfIncrEndbrScalar

/-! Observations on single relocation fields. -/
open Aeneas Aeneas.Std Result bald_elf_incr_endbr_scalar
namespace ScalarWordCases

open bald_elf_incr_endbr_scalar.numeric (Scalar)

def answer {α β} (r : Result α) (f : α → Option β) : Option β :=
  match r.match with
  | .ok a => f a
  | _ => none

def ScalarPlace : Option Nat := answer (Scalar.encode .Relative32 100#u64 40#u64) fun o => o.map (·.val)

/-- The field holds 16 and the target moves by 4. -/
def moved : Option (Nat × Bool) :=
  answer (Scalar.adjust .Relative32 (.from [16#u8, 0#u8, 0#u8, 0#u8] (by have := Std.Usize.max_def; simp; scalar_tac)) 4#i128) fun o =>
    o.map fun (w, c) => (w.val, c)

def ScalarDelta := moved
def ScalarFlag := moved

/-- A call through the PLT becomes a plain one. -/
def ScalarPlt : Option Bool := answer (Scalar.transition 4#u32 2#u32) fun o => some o.isSome

def ScalarBetween : Option Int :=
  answer (numeric.TargetDelta.between ⟨10#u64, 0#i64⟩ ⟨15#u64, 0#i64⟩) fun d => some d.val

/-- An eight-byte field at offset 16. -/
def ScalarField : Option (Nat × Nat) :=
  answer (coverage.field (Array.make 24#usize [16#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8,
    0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8])) fun o => o.map fun (a, b) => (a.val, b.val)

end ScalarWordCases
