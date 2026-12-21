import CliClusterParse
import CliClusterWarning

/-! Couple recognition to the actual vector of switches and to the
decision to issue a grouping warning. Diagnostic formatting is separate. -/
open Aeneas Aeneas.Std Result CliText alloc.vec
namespace CliCluster
set_option maxHeartbeats 1800000
attribute [local implicit_reducible] Str

def suffixValid (w : Str) (quiet : Bool) (flags : List Std.U8) : Option Nat → Prop
  | none => (bytes w).length = flags.length + 1
  | some i => i = flags.length + 1 ∧ (quiet ∨ 119#u8 ∈ flags) ∧
      ∃ b ∈ valued, (bytes w)[i]? = some b

theorem success (w : Str) (quiet : Bool) (flags : List Std.U8) (tail : Option Nat)
    (found : expected w quiet = .Ok (some (flags,tail))) :
    flags ≠ [] ∧ (∀ b ∈ flags, b ∈ switches) ∧
      (bytes w).take (flags.length+1) = 45#u8 :: flags ∧
      suffixValid w quiet flags tail := by
  unfold expected at found
  split at found
  · rename_i d b c bs word
    split at found
    · rename_i eligible
      obtain ⟨rfl,okFlag,_⟩ := eligible
      cases h : analyze 0 quiet (b::c::bs) with
      | Err => simp [h,finish] at found
      | Ok count =>
        cases count with
        | none => simp [h,finish] at found
        | some n =>
          obtain ⟨pos,valid⟩ := nonempty _ _ _ okFlag h
          have len : ((b :: c :: bs).take n).length = n := by
            rw [List.length_take, Nat.min_eq_left valid.bound]
          simp only [h, finish, core.result.Result.Ok.injEq, Option.some.injEq, Prod.mk.injEq] at found
          obtain ⟨rfl,rfl⟩ := found
          rw [word, len]
          refine ⟨fun eq => by simp [eq] at len; omega, valid.flags, rfl, ?_⟩
          by_cases stop : n = (b :: c :: bs).length
          · rw [ite_eq_left stop, suffixValid, word, len, stop]
            rfl
          · rw [ite_eq_right stop, suffixValid, word, len]
            exact ⟨rfl, valid.tail (Nat.lt_of_le_of_ne valid.bound stop)⟩
    · simp at found
  · simp at found

/-- The index passed to slicing points directly at an ASCII option
letter. No suffix data, even a multibyte operand, affects this test. -/
theorem boundary (w : Str) (quiet : Bool) (flags : List Std.U8) (i : Nat)
    (found : expected w quiet = .Ok (some (flags,some i))) :
    i = flags.length + 1 ∧ i < (bytes w).length ∧ Str.boundary w i := by
  obtain ⟨idx,_,b,allowed,at_i⟩ := (success w quiet flags (some i) found).2.2.2
  have ascii : ∀ c ∈ valued, c.val < 128 := by decide +kernel
  refine ⟨idx, (List.getElem?_eq_some_iff.mp at_i).choose, ?_⟩
  unfold bytes at at_i
  simp [Str.boundary, at_i, ascii _ allowed]

abbrev Output := List Str × Option Nat × Bool

def expand (w : Str) (quiet : Bool) : Result (Verdict Output) := do
  let r ← parse w quiet
  match r with
  | .Err e => ok (.Err e)
  | .Ok none => ok (.Ok none)
  | .Ok (some (s,tail)) =>
    let v ← spell s
    let report ← warn v.slice tail.isSome
    ok (.Ok (some (v.val,tail.map UScalar.val,report)))

def expansion (w : Str) (quiet : Bool) : Verdict Output :=
  match expected w quiet with
  | .Err e => .Err e
  | .Ok none => .Ok none
  | .Ok (some (flags,tail)) =>
    let words := flags.map short
    .Ok (some (words,tail,warning words tail.isSome))

theorem decision (w : Str) (quiet : Bool) : expand w quiet = ok (expansion w quiet) := by
  obtain ⟨r,run,spec⟩ := parse_eq w quiet
  rw [expand, run, bind_ok, expansion, ← spec]
  rcases r with (_ | ⟨s,tail⟩) | e
  · rfl
  · have valid := (success w quiet s.val (tail.map UScalar.val) spec.symm).2.1
    obtain ⟨v,call,eq⟩ := commands s valid
    have names : Slice.val v.slice = s.val.map short := eq
    simp [call, eq, grouped, names, view]
  · rfl

end CliCluster
