import CliSeparatorRun
import CliRouteRefines
import CliRoleRefines

/-! A separator must occur at an option head. A mandatory operand
can be the same spelling, in which case the next head remains visible. -/
open Aeneas Aeneas.Std Result core.iter.traits.iterator IteratorStream
open Aeneas.Std.alloc.vec CliWords.Extracted CliHead.Extracted CliOperand
open bald_args_spelling bald_args_plain.bald_args_state.operand bald_args_plain.link_mode
open bald_args_parser (next_option word_role)
open bald_args_parser.bald_driver_options (Driver)

namespace CliTail

attribute [local implicit_reducible] Str
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

variable {I T : Type} (it : Iterator I Str)

theorem asOperand (w : Str) (i : I) (llvm lld ld64 : Bool) (slot : Slot)
    (required : need w llvm ld64 = .value slot)
    (shorts : Vec (Head T)) (empty : shorts.val = [])
    (x : Str) (xs : List Str) (input : Reads it.next i (toStr "--" :: x :: xs)) :
    ∃ j k, Operand.take it w i llvm lld ld64 =
        ok (some (supply lld slot (toStr "--")), j) ∧
      next_option it none shorts j = ok (some (none, x), none, shorts, k) ∧
      Reads it.next k xs := by
  obtain ⟨j, used, tail⟩ := separate it w i llvm lld ld64 slot _ _ required input
  cases tail with
  | @cons _ k _ _ read rest =>
    exact ⟨j, k, used, fresh it shorts j k _ empty read, rest⟩

theorem atHead (d : Driver) (skipEmpty coffOnly : Bool) :
    word_role d (toStr "--") skipEmpty coffOnly = ok .Switch := by
  rw [CliPath.classify]
  have first : (CliText.bytes (toStr "--")).head? = some 45#u8 := by decide +kernel
  have full : (CliText.bytes (toStr "--")).isEmpty = false := by decide +kernel
  have two : CliText.bytes (toStr "--") ≠ [45#u8] := by decide +kernel
  have help : CliPath.help (toStr "--") = false := by decide +kernel
  have version : CliPath.version (toStr "--") = false := by decide +kernel
  simp [CliPath.role, full, two, help, version, CliPath.ordinary, first]

theorem handoff (llvm lld : Bool) (hist : List CliMode.Kind) (i : I) :
    let mode := CliMode.Extracted.encode (CliMode.describe lld hist)
    route it mode (toStr "--") i llvm false false = ok (none, mode, i) := by
  have neither : need (toStr "--") llvm false = .pass := by
    have diff : toStr "--" ≠ toStr "--threads" := by decide +kernel
    simp (disch := decide +kernel) [need, diff, ite_eq_right]
  have unrecognized : CliRoute.spelling (toStr "--") = none := by
    rw [← Option.isNone_iff_eq_none]
    decide +kernel
  dsimp only
  rw [CliRoute.fallback it lld llvm hist _ _ unrecognized, neither]
  simp [consume]

variable {σ : Type} [Platform σ]

/-- Without transport, every word denotes exactly its literal spelling,
including another separator, an empty word, or a switch. -/
theorem plain (s : State) (xs : List Str)
    (inactive : ∀ w, Platform.decode s.native_argv w = (.Ok none, s.native_argv)) :
    scan s s.native_argv xs =
      ⟨none, s.native_argv, xs.map (fun w => file s w none), []⟩ := by
  induction xs with
  | nil => rfl
  | cons w ws ih => simp [scan, inactive, ih]

theorem fromCursor (s : State) (keep : Bool) (c : ArgumentCursor I)
    (shorts : Vec (Head T)) (empty : shorts.val = []) (xs : List Str)
    (input : Reads (cursor it).next c (toStr "--" :: xs))
    (inactive : ∀ w, Platform.decode s.native_argv w = (.Ok none, s.native_argv))
    (room : keep → s.inputs.val.length + xs.length ≤ Std.Usize.max) :
    ∃ i j u, next_option (cursor it) none shorts c =
        ok (some (none, toStr "--"), none, shorts, i) ∧
      joined.separator (cursor it) (toStr "--") i s keep =
        ok (.Ok true, state s s.native_argv u, j) ∧
      u.val = s.inputs.val ++ (if keep then xs.map (fun w => file s w none) else []) ∧
      Calls (cursor it).next i (xs.length+1) j := by
  cases input with
  | @cons _ i _ _ read rest =>
    have tail := separator (cursor it) s keep i xs rest room
    rw [plain s xs inactive] at tail
    obtain ⟨j, u, run, files, done⟩ := tail
    exact ⟨i, j, u, fresh _ shorts _ _ _ empty read, run, files, by simpa using done.1⟩

end CliTail
