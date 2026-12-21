import KindFlags

/-! Configuration checks forced imports immediately. An explicit
import/export conflict survives until the link check. -/
open Aeneas Aeneas.Std Result kind kind.policy_input
namespace Wasm.Kind

def forceImport (q : Requests) := q.relocatable || prefer q

def conflicts (t : table.Requests) (q : Requests) : table.Conflicts :=
  ⟨prefer q && t.export, q.relocatable && t.export, q.relocatable && t.growable⟩

def invalid (t : table.Requests) (q : Requests) :=
  (t.export && forceImport q) || (q.relocatable && t.growable)

def chosen (t : table.Requests) (q : Requests) (coop : Bool) : table.Policy :=
  if t.import || forceImport q then .Imported else .Defined (t.export || coop) t.growable

def configured (t : table.Requests) (q : Requests) (coop : Bool) :
    core.result.Result table.Configured table.Conflicts :=
  if invalid t q then .Err (conflicts t q)
  else if t.export && t.import then .Ok .ImportAndExport
  else .Ok (.Ready (chosen t q coop))

theorem configure (t : table.Requests) (q : Requests) (coop : Bool) :
    setup t q coop = ok (configured t q coop) := by
  obtain ⟨i,e,g⟩ := t
  obtain ⟨r,s,p⟩ := q
  cases e <;> cases r <;> cases s <;> cases p <;> cases i <;> cases g <;>
    simp [setup,table.Requests.configure,configured,invalid,conflicts,forceImport,prefer,chosen]

theorem linkCheck (t : table.Requests) (q : Requests) (coop : Bool) (c : table.Configured)
    (success : setup t q coop = ok (.Ok c)) :
    validate c = ok (if t.export && t.import then
      .Err (toStr "--import-table and --export-table may not be used together")
      else .Ok (chosen t q coop)) := by
  rw [configure,configured] at success
  split at success
  · simp at success
  split at success <;> simp only [ok.injEq,core.result.Result.Ok.injEq] at success <;>
    subst c <;> simp_all [validate,table.Configured.for_link]

theorem policyFields (t : table.Requests) (q : Requests) (coop all : Bool) (n : Std.U64) :
    let imported := t.import || forceImport q
    policy (chosen t q coop) all n = ok
      (imported, !imported && (t.export || coop || all),
        if !imported && !t.growable then some n else none) := by
  simp only [chosen]
  cases h : t.import || forceImport q <;> cases e : t.export <;>
    cases g : t.growable <;> cases coop <;> cases all <;>
    simp [policy,table.Policy.imported,table.Policy.exported,table.Policy.maximum,
      table.Policy.Insts.CoreCmpPartialEqPolicy.eq,Discriminant.read_discriminant,
      table.Policy.read_discriminant,core.bool.Bool.then_some]

#print axioms configure
#print axioms linkCheck
#print axioms policyFields

end Wasm.Kind
