import StringTail

/-! `lay_out` on six names, with and without threads. -/
open Aeneas Aeneas.Std Result bald_string_tail
namespace EndShareCases

/-- For the lengths of the lists below. -/
macro "small" : tactic => `(tactic| first | (simp; done) | (simp; scalar_tac))

def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by small) : Slice α := .from l h

instance foreign : Foreign Unit where

/-- Where the names start. The writer has to say what its slots hold in the end. -/
def answers : List Std.U64 := [5#u64, 6#u64, 7#u64, 4#u64, 6#u64, 2#u64]

/-- Only offsets are ever written. -/
unsafe def told {T : Type} (_ : Slice (Option T)) : Result ((Std.Usize → T → Bool) × ((Std.Usize → T → Bool) → Slice (Option T))) :=
  ok (fun slot x => answers[slot.val]? == some (unsafeCast x), fun _ => unsafeCast (slice (answers.map some) (by simp [answers]; scalar_tac)))

@[implemented_by told]
def writer {T : Type} (v : Slice (Option T)) : Result ((Std.Usize → T → Bool) × ((Std.Usize → T → Bool) → Slice (Option T))) :=
  ok (fun _ _ => false, fun _ => v)

instance calls : Calls Unit where
  function0 := writer

/-- `ab`, `b`, an empty one, `xab`, `b` again and `c`. -/
def names : Slice (Slice Std.U8) :=
  slice [slice [97#u8, 98#u8], slice [98#u8], slice [], slice [120#u8, 97#u8, 98#u8], slice [98#u8], slice [99#u8]]

def table (par : Option bald_par.Par) : Option (List Nat × List Nat) :=
  match (lay_out par names 2#usize).match with
  | .ok (bytes, offsets) => some (bytes.val.map (·.val), offsets.val.map (·.val))
  | _ => none

/-- Two bytes of room, then `c` and `xab`, which has all others at its end. -/
def tables := (table none, table (some default))

def TailPlace := tables
def TailShare := tables
def TailZero := tables
def TailBase := tables
def TailRow := tables

end EndShareCases
