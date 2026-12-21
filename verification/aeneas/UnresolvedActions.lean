import Unresolved

/-! The backend consults the reporting action independently of the
permission to import an undefined function. -/
open Aeneas Aeneas.Std Result unresolved alloc.vec
namespace Wasm.Undefined

def switches : Action → Bool × Bool × Bool × Bool × Bool
  | .Error => (true,false,true,false,false)
  | .Warn => (true,true,false,false,false)
  | .Ignore => (false,false,false,true,false)
  | .ImportDynamic => (false,false,false,false,true)

theorem access (p : Policy) : flags p = ok (switches p.action) := by
  obtain ⟨a,i⟩ := p
  cases a <;> simp [flags,switches,Options.reports_unresolved,Options.warns_unresolved,
    Options.errors_unresolved,Options.ignore_undefined,Options.import_dynamic,
    Action.Insts.CoreCmpPartialEqAction.eq,Discriminant.read_discriminant,Action.read_discriminant]

def severe (f q : Bool) : Action → Bool
  | .Error => true
  | .Warn => f && !q
  | _ => false

def notify (f q : Bool) : Action → Bool
  | .Warn => !f || q
  | _ => false

def report (s : Str) : Report := ⟨toStr "symbol exported via --export not found: ",s⟩
abbrev Errors := Vec Report

def escalate (b : Std.Usize) (s : Str) (xs : Errors) :
    Result (Errors × Option Report) := do
  if b = 0#usize then
    let ys ← xs.push (report s)
    ok (ys,none)
  else if xs.len ≤ b then
    let ys ← xs.push (report s)
    ok (ys,none)
  else ok (xs,none)

theorem promote (p : Policy) (b : Std.Usize) (f q : Bool) (s : Str) (xs : Errors) :
    route p b f q s xs =
      if severe f q p.action then escalate b s xs
      else ok (xs,if notify f q p.action then some (report s) else none) := by
  obtain ⟨a,i⟩ := p
  cases a <;> cases f <;> cases q <;>
    simp [route,missing_export,Options.errors_unresolved,Options.warns_unresolved,
      Action.Insts.CoreCmpPartialEqAction.eq,Discriminant.read_discriminant,Action.read_discriminant,
      bald_args_diagnostics.Diagnostics.warnings_are_errors,bald_args_diagnostics.Diagnostics.silenced,
      bald_args_diagnostics.Flag.load,bald_args_diagnostics.Diagnostics.warn,core.option.Option.is_none,
      severe,notify,escalate,report]
  all_goals split_ifs <;> simp [Aeneas.Std.bind_assoc]

#print axioms access
#print axioms promote
end Wasm.Undefined
