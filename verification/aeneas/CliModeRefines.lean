import ElfMode
import CliMode

/-! Repeated calls to the extracted ELF output selector, including its
writeback and exact error. No bound on the number of requests. -/
open Aeneas Aeneas.Std Result
open bald_args_parse_a.bald_args_output_mode bald_args_parse_a.bald_args_elf
namespace CliMode.Extracted

set_option maxHeartbeats 2000000

def kind : Kind → OutputKind
  | .exe => .Executable
  | .pie => .Pie
  | .shared => .Shared
  | .reloc => .Relocatable

def message : Conflict → Str
  | .relocShared => toStr "-r and -shared may not be used together"
  | .relocPie => toStr "-r and -pie may not be used together"
  | .sharedPie => toStr "-shared and -pie may not be used together"
  | .relocDynamic => toStr "-r cannot be combined with -shared or -pie"

def encode : Summary → OutputMode
  | .gnu .exe s => .Gnu (.Executable s)
  | .gnu .pie s => .Gnu (.Pie s)
  | .gnu .reloc s => .Gnu (.Relocatable s)
  | .gnu .shared _ => .Gnu .Shared
  | .lld s p r => .Lld ⟨s, p, r⟩

theorem new (lld : Bool) : OutputMode.new lld = ok (encode (initial lld)) := by
  cases lld <;> simp [OutputMode.new, Requests.Insts.CoreDefaultDefault.default,
    core.default.DefaultBool.default, encode, initial]

private def Valid : Summary → Prop
  | .gnu .shared false => False
  | _ => True

private theorem valid (lld : Bool) (h : List Kind) : Valid (describe lld h) := by
  cases lld
  · cases h with
    | nil => exact True.intro
    | cons k t =>
      cases k <;> simp [Valid, describe, List.headD]
  · exact True.intro

def selected (s : Summary) :
    Except Conflict Summary → core.result.Result Unit Str × OutputMode
  | .error e => (.Err (message e), encode s)
  | .ok t => (.Ok (), encode t)

private theorem transition (s : Summary) (k : Kind) (h : Valid s) :
    OutputMode.select (encode s) (kind k) false = ok (selected s (step s k)) := by
  cases s with
  | gnu old seen =>
    cases old <;> cases seen <;> cases k <;>
      first | exact False.elim h
            | simp [OutputMode.select, Gnu.select, Gnu.kind, Gnu.was_shared, selected, encode,
                kind, step, incompatible, message]
  | lld s p r =>
    cases k <;> simp [OutputMode.select, OutputKind.is_pie, selected, encode, kind,
      step]

theorem select_history (lld : Bool) (h : List Kind) (k : Kind) :
    OutputMode.select (encode (describe lld h)) (kind k) false =
      ok (selected (describe lld h) (match check lld h k with
        | some e => .error e
        | none => .ok (describe lld (k :: h)))) := by
  rw [transition _ k (valid lld h), CliMode.next]
  cases check lld h k <;> rfl

theorem shared (lld : Bool) (h : List Kind) :
    OutputMode.saw_shared (encode (describe lld h)) = ok (h.contains .shared) := by
  cases lld
  · cases h with
    | nil => rfl
    | cons k t =>
      cases k <;> simp [OutputMode.saw_shared, Gnu.was_shared, encode, describe, List.headD]
  · rfl

def resolved : Except Conflict Kind → core.result.Result OutputKind Str
  | .ok k => .Ok (kind k)
  | .error e => .Err (message e)

theorem resolve (s : Summary) :
    OutputMode.resolve (encode s) false = ok (resolved (finish s)) := by
  cases s with
  | gnu old seen =>
    cases old <;> simp [OutputMode.resolve, Gnu.kind, encode, resolved, finish, kind]
  | lld s p r =>
    cases s <;> cases p <;> cases r <;>
      simp [OutputMode.resolve, OutputMode.check_shared_pie, OutputMode.lld,
        OutputMode.shared, OutputMode.pie, OutputMode.requests, OutputKind.resolve,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.option.Option.ok_or, encode, resolved, finish,
        message, kind]

def applyAll (s : OutputMode) : List Kind → Result (core.result.Result OutputKind Str)
  | [] => OutputMode.resolve s false
  | k :: ks => do
    let (outcome, next) ← OutputMode.select s (kind k) false
    match outcome with
    | .Err e => ok (.Err e)
    | .Ok () => applyAll next ks

theorem history (lld : Bool) (h ks : List Kind) :
    applyAll (encode (describe lld h)) ks =
      ok (match firstConflict lld h ks with
        | some e => .Err (message e)
        | none => resolved (finish (describe lld (ks.reverse ++ h)))) := by
  induction ks generalizing h with
  | nil => exact resolve _
  | cons k ks ih =>
    rw [applyAll, transition _ _ (valid lld h), next, firstConflict]
    cases check lld h k <;> simp [selected, ih]

theorem from_requests (lld : Bool) (ks : List Kind) :
    (do let s ← OutputMode.new lld
        applyAll s ks) =
      ok (match firstConflict lld [] ks with
        | some e => .Err (message e)
        | none => resolved (finish (describe lld ks.reverse))) := by
  rw [new, show initial lld = describe lld [] by cases lld <;> rfl]
  simp [history]

end CliMode.Extracted
