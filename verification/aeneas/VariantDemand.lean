import VariantPolicy

/-! A lazy member is demanded when the name is strongly undefined.
A weak offer can make that true again by selecting a saved variant
while leaving its binding untouched. -/
open Aeneas Aeneas.Std Result variants Binding
namespace Wasm.Signature

def selected (old prior : Option Entry) (e : Entry) : Entry :=
  match old with
  | none => e
  | some p =>
    match e.2 with
    | Defined weak => if weak && defined p.2 then prior.getD e else e
    | Undefined weak called =>
      match p.2 with
      | Defined _ => p
      | Undefined w d =>
        if !d && called && e.1 != p.1 then e
        else (p.1,Undefined (w && weak) (d || called))

def grows (old prior : Option Entry) (e : Entry) :=
  old.isNone || (old.any fun p => retained p.2) && retained e.2 && prior.isNone

def demandAfter (old prior : Option Entry) (e : Entry) : Bool :=
  match e.2 with
  | Defined weak =>
    weak && (old.any fun p => defined p.2) && (prior.any fun p => demanded p.2)
  | Undefined weak called =>
    match old with
    | none => !weak
    | some p =>
      if !retained p.2 && called && e.1 != p.1 then !weak
      else demanded p.2 || (!weak && !defined p.2)

theorem demand_rule (old prior : Option Entry) (e : Entry) :
    demanded (selected old prior e).2 = demandAfter old prior e := by
  obtain ⟨c,b⟩ := e
  cases old with
  | none => cases b <;> simp [selected,demandAfter,demanded]
  | some p =>
    obtain ⟨a,x⟩ := p
    cases b with
    | Defined weak =>
      cases weak <;> cases x <;> cases prior <;> simp [selected,demandAfter,defined,demanded]
    | Undefined weak called =>
      cases x with
      | Defined _ => simp [selected,demandAfter,defined,demanded,retained]
      | Undefined w d =>
        cases w <;> cases d <;> cases called <;>
          simp [selected,demandAfter,defined,demanded,retained]
        all_goals by_cases eq : c.val = a.val <;> simp [eq]

#print axioms demand_rule

end Wasm.Signature
