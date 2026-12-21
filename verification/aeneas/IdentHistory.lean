import IdentStyle

/-! Only the last switch is parsed. Earlier invalid choices can be
repaired and the previous target survives failure or no selection. -/
open Aeneas Aeneas.Std Result ident
namespace Wasm.Identifier

abbrev Switch := Option Str
abbrev Target := Option BuildId
abbrev Change := core.result.Result Unit StyleError × Target

def record (s : Switch) : Str := s.getD (toStr "fast")

def commit (old : Target) : Selection → Change
  | .Ok newValue => (.Ok (),newValue)
  | .Err e => (.Err e,old)

def Action (old : Target) (r : Change) : Option Switch → Prop
  | none => r = (.Ok (),old)
  | some s => ∃ choice, Meaning (record s) choice ∧ r = commit old choice

def switches : List Switch → Request → Result Request
  | [], q => ok q
  | s::ss, q => ident.choose q s >>= switches ss

theorem select (q : Request) (s : Switch) :
    ident.choose q s = ok (some (record s)) := by
  cases s <;> simp [ident.choose,Request.select,record,core.option.Option.unwrap_or,lift]

theorem finalSwitch (ss : List Switch) (q : Request) :
    switches ss q = ok ((ss.getLast?.map record).or q) := by
  induction ss generalizing q with
  | nil => simp [switches]
  | cons s ss ih =>
    rw [switches,select,bind_tc_ok,ih]
    cases ss <;> simp [List.getLast?_cons]

theorem install (s : Str) (old : Target) :
    ∃ choice, Meaning s choice ∧ ident.apply (some s) old = ok (commit old choice) := by
  obtain ⟨choice,run,out⟩ := style s
  refine ⟨choice,out,?_⟩
  cases choice <;> simp [ident.apply,Request.apply_to,run,commit,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

def execute (ss : List Switch) (old : Target) : Result Change := do
  let q ← ident.empty
  let q ← switches ss q
  ident.apply q old

theorem history (ss : List Switch) (old : Target) :
    ∃ r, execute ss old = ok r ∧ Action old r ss.getLast? := by
  have fresh : ident.empty = ok none := by
    simp [ident.empty,Request.Insts.CoreDefaultDefault.default]
  simp only [execute,fresh,bind_ok,finalSwitch]
  cases ss.getLast? with
  | none => exact ⟨_,rfl,rfl⟩
  | some s =>
    obtain ⟨choice,meaning,run⟩ := install (record s) old
    exact ⟨_,run,⟨choice,meaning,rfl⟩⟩

#print axioms select
#print axioms install
#print axioms history

end Wasm.Identifier
