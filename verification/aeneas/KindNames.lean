import KindFlags

/-! Explicit memory names, including the empty name, survive any later
unnamed switches. Import and export histories are independent. -/
open Aeneas Aeneas.Std Result kind kind.policy_input
namespace Wasm.Kind

abbrev Label := memory.Name Str
abbrev Naming := Option Label
abbrev Edits := List (Bool × Option Str)

def select (old : Naming) (arg : Option Str) : Naming :=
  some (match arg with
    | some s => .Named s
    | none => old.getD .Standard)

theorem selection (old : Naming) (arg : Option Str) :
    memory.select old arg = ok (select old arg) := by
  cases old <;> cases arg <;> rfl

def finalName (xs : List (Option Str)) (old : Naming) : Naming :=
  match xs.reverse.findSome? id with
  | some value => some (.Named value)
  | none => if xs.isEmpty then old else some (old.getD .Standard)

theorem more (xs : List (Option Str)) (arg : Option Str) (old : Naming) :
    finalName (arg::xs) old = finalName xs (select old arg) := by
  simp only [finalName,List.reverse_cons,List.findSome?_append]
  cases xs.reverse.findSome? id with
  | some v => rfl
  | none =>
    cases arg <;> simp [select]

def names (flag : Bool) (xs : Edits) :=
  xs.filterMap fun (b,x) => if b = flag then some x else none

def applyNames : Edits → memory.Requests → Result memory.Requests
  | [], m => ok m
  | (b,x)::xs, m => offer m b x >>= applyNames xs

theorem nameHistory (xs : Edits) (m : memory.Requests) :
    applyNames xs m = ok ⟨finalName (names true xs) m.import,finalName (names false xs) m.export⟩ := by
  induction xs generalizing m with
  | nil => rfl
  | cons head xs ih =>
    obtain ⟨b,x⟩ := head
    cases b <;> simp [applyNames,offer,memory.Requests.impl.import,memory.Requests.impl.export,
      selection,ih,names,more]

def binding (m : memory.Requests) (q : Requests) : Option (memory.Interface Str) :=
  if q.shared && m.export.isSome then none
  else if q.shared then some (.Imported (m.import.getD .Standard) none)
  else match m.import with
    | some src => some (.Imported src (if q.relocatable then none else m.export))
    | none => if q.relocatable then some .PrivateDefinition
              else some (.ExportedDefinition (m.export.getD .Standard))

theorem memoryKind (m : memory.Requests) (q : Requests) :
    memory.Requests.resolve m q = ok (binding m q) := by
  obtain ⟨i,e⟩ := m
  obtain ⟨r,s,p⟩ := q
  cases r <;> cases s <;> cases i <;> cases e <;>
    simp [memory.Requests.resolve,core.bool.Bool.then_some,core.option.Option.or,
      core.option.Option.is_some,core.option.Option.unwrap_or,lift,binding]

#print axioms selection
#print axioms nameHistory
#print axioms memoryKind
end Wasm.Kind
