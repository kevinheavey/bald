import LinkHistoryRelayAgreement
import SystemLinkRun

/-! A call can go through functions that only pass it on, in several libraries. Both files lead each call of
the inputs through the same such functions to the same last one. -/
namespace SystemLink.Compare
open LinkHistoryDynamic (Relay.Routes Relay.Agreement Relay.At Relay.Reached Relay.Exits Relay.Nested)

variable {x : Image} {one two : ByteArray} {f : Option Folding} {status : Nat}

/-- The type of a symbol, from the shared object that defines it or from the dynamic symbol table. -/
def _root_.SystemLink.Image.typeOf (x : Image) (k : Key) : Nat :=
  match x.plan.place k with
  | .shared l i => x.plan.link.source.libraries[l]!.symbols[i]!.kind
  | _ => ((x.tables.rowOf[k]?).bind fun r => (x.tables.rows[r]?).map (·.kind)).getD 0

/-- All references to functions through the GOT or PLT, from any section. A shared object has no entry point. -/
@[reducible] def Agreement.everywhere {b : ByteArray} {f : Option Folding} (a : Agreement x b f) (files : List Relr.Dynamic.Source) :
    LinkReference.Dynamic.Compare.Code.Caller a.source files where
  Op := Reference x a.view b
  operands := a.report.references.toList.filter fun r => r.use == .address && r.field != r.site && x.typeOf r.key == 2
  locate _ _ := return 0
  decode := (a.caller files).decode
  entry := throw "a shared object has no entry point"
  calls _ _ _ := false

section
attribute [-instance] Agreement.caller
attribute [local instance] Agreement.everywhere

structure SameRoutes (x : Image) (one two : ByteArray) (folding : Option Folding) where
  first : Agreement x one none
  second : Agreement x two folding
  files : List Relr.Dynamic.Source
  others : List Relr.Dynamic.Source
  left : LinkReference.Dynamic.Compare.Loaded first.source files
  right : LinkReference.Dynamic.Compare.Loaded second.source others
  routes : Relay.Routes (c := first.everywhere files) (d := second.everywhere others) left right

def sameRoutes (x : Image) (one two : ByteArray) (files others : List Relr.Dynamic.Source) (freedom : Freedom) :
    Result (SameRoutes x one two freedom.folds) := do
  let first ← run x one
  let second ← run x two freedom
  let left ← Relr.Dynamic.Lazy.verify first.source files LinkReference.Dynamic.policy
  let right ← Relr.Dynamic.Lazy.verify second.source others LinkReference.Dynamic.policy
  return ⟨first,second,files,others,left,right,
    ← LinkHistoryDynamic.Relay.compareRoutes (c := first.everywhere files) (d := second.everywhere others) left right⟩

/-- The same call of the inputs goes through the same functions in both files, after any first calls. -/
theorem SameRoutes.at_operand (r : SameRoutes x one two f) {i : Nat} {op other}
    (row : (r.first.everywhere r.files).operands[i]? = some op) (match_ : (r.second.everywhere r.others).operands[i]? = some other) :
    ∃ t, r.routes.all[i]? = some t ∧ Relay.At (c := r.first.everywhere r.files) r.left op t ∧ Relay.At (c := r.second.everywhere r.others) r.right other t :=
  Relay.Routes.atOperand (c := r.first.everywhere r.files) (d := r.second.everywhere r.others) r.routes row match_

end

/-- Two programs that stop with this status after calls through the same functions. -/
structure SameNested (x : Image) (one two : ByteArray) (folding : Option Folding) (status : Nat) where
  first : Agreement x one none
  second : Agreement x two folding
  files : List Relr.Dynamic.Source
  others : List Relr.Dynamic.Source
  left : LinkReference.Dynamic.Compare.Loaded first.source files
  right : LinkReference.Dynamic.Compare.Loaded second.source others
  nested : Relay.Agreement left right status

def sameNested (x : Image) (one two : ByteArray) (files others : List Relr.Dynamic.Source) (freedom : Freedom) (status : Nat) :
    Result (SameNested x one two freedom.folds status) := do
  let first ← run x one
  let second ← run x two freedom
  let left ← Relr.Dynamic.Lazy.verify first.source files LinkReference.Dynamic.policy
  let right ← Relr.Dynamic.Lazy.verify second.source others LinkReference.Dynamic.policy
  return ⟨first,second,files,others,left,right,← LinkHistoryDynamic.Relay.compare left right status⟩

theorem SameNested.exits (r : SameNested x one two f status) :
    Relay.Nested r.nested.trace ∧ Relay.Exits r.left r.nested.trace status ∧ Relay.Exits r.right r.nested.trace status :=
  ⟨r.nested.used,r.nested.first,r.nested.second⟩

/-- Each call of the run, with every function on its way, is in both. -/
theorem SameNested.same_path (r : SameNested x one two f status) {t} (mem : t ∈ r.nested.trace) :
    Relay.Reached r.left t ∧ Relay.Reached r.right t :=
  r.nested.samePath mem

end SystemLink.Compare
