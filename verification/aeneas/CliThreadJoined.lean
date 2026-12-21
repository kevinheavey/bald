import CliThreadRequest
import CliJoinedRoute
import CliSlotGrammar

/-! The attached count is neither a mode switch nor a separate
operand option. Its entire suffix belongs to the thread request. -/
open Aeneas Aeneas.Std Result core.iter.traits.iterator
open bald_args_threads bald_args_spelling CliText CliRoute CliOperand
namespace CliThreads

attribute [local implicit_reducible] Str
set_option maxHeartbeats 2300000
set_option maxRecDepth 4096

def attached (arg v : Str) : Prop := bytes arg = bytes (toStr "--threads=") ++ bytes v

theorem prefixBytes : bytes (toStr "--threads=") =
    [45#u8,45#u8,116#u8,104#u8,114#u8,101#u8,97#u8,100#u8,115#u8,61#u8] := by decide +kernel

private def exclude := CliSwitch.Extracted.catalogue.map Prod.fst ++
  [toStr "-o", toStr "--output", toStr "-e", toStr "--entry", toStr "-L",
    toStr "--library-path", toStr "-l", toStr "--library", toStr "--threads", toStr "--no-threads"]

private theorem apart (arg v : Str) (h : attached arg v) : arg ∉ exclude := by
  have disjoint : exclude.any (fun w => (bytes (toStr "--threads=")).isPrefixOf (bytes w)) = false := by
    decide +kernel
  intro mem
  have yes : exclude.any (fun w => (bytes (toStr "--threads=")).isPrefixOf (bytes w)) = true :=
    List.any_eq_true.mpr ⟨arg, mem, by rw [show bytes arg = _ from h]; simp⟩
  simp [disjoint] at yes

theorem owned (arg v : Str) (h : attached arg v) (llvm : Bool) :
    spelling arg = none ∧ need arg llvm false = .pass ∧
      arg ≠ toStr "--threads" ∧ arg ≠ toStr "--no-threads" := by
  have facts := apart arg v h
  simp only [exclude, List.mem_append, not_or, List.mem_cons, List.not_mem_nil, not_false_eq_true] at facts
  have miss := (CliSwitch.Extracted.unrecognized arg).mpr facts.1
  rw [CliSwitch.Extracted.classify] at miss
  simp only [Result.ok.injEq] at miss
  refine ⟨miss, ?_⟩
  simp_all [need]

theorem attached_eq {I : Type} (it : Iterator I Str) (c : ArgumentCursor I)
    (arg v : Str) (h : attached arg v) :
    Request.remaining it arg c = ok (some (.Count v), c) := by
  obtain ⟨_, _, on, off⟩ := owned arg v h true
  rw [other it c arg on off]
  simp [joined, bytes, Str.dropBytes, show Slice.val arg = _ from h]

theorem attachedSlot (arg v : Str) (h : attached arg v) :
    (CliSlot.eligible (.Elf false) arg).bind (CliSlot.lookup arg) = some (toStr "threads") := by
  have eligible : CliSlot.eligible (.Elf false) arg = some .ElfLld := by
    simp [CliSlot.eligible, CliSlot.policy, show bytes arg = _ from h, prefixBytes]
  rw [eligible, Option.bind_some, CliSlot.lookup, show bytes arg = _ from h, prefixBytes]
  have raw : ∀ k : List Std.U8, CliSlot.unix
      ([45#u8,45#u8,116#u8,104#u8,114#u8,101#u8,97#u8,100#u8,115#u8,61#u8] ++ k) false =
      some (toStr "threads") := by
    intro k
    simp only [CliSlot.unix, List.cons_append, List.nil_append]
    have pre : bytes (toStr "-O") = [45#u8,79#u8] := by decide +kernel
    have lto : bytes (toStr "lto-O") = [108#u8,116#u8,111#u8,45#u8,79#u8] := by decide +kernel
    have cgo : bytes (toStr "--lto-CGO") =
        [45#u8,45#u8,108#u8,116#u8,111#u8,45#u8,67#u8,71#u8,79#u8] := by decide +kernel
    have hd : (116#u8 == 45#u8) = false := by decide +kernel
    simp [CliSlot.begins, pre, lto, cgo, List.dropWhile, List.isPrefixOf, beq_iff_eq, hd]
    decide +kernel
  exact raw _

end CliThreads
