import LinkHistoryDynamicExports
import LinkHistoryRelayAgreement
import LinkHistoryMutation
import LinkReferenceDynamicExitProofs
import LinkReferenceDynamicComparePointersProofs
import LinkReferenceDynamicCompareScopeProofs

/-! All roles compare the reachable graph and bindings. For a consumer
also compare the functions selected by each actual caller operand. For
a provider compare every public function, even when currently unused. -/
namespace LinkHistoryDynamic
open LinkReference.Dynamic LinkReference.Dynamic.Compare

inductive Role where
  | scope
  | consumer
  | entry (status : Nat)
  | relay
  | nested (status : Nat)
  | scalars
  | reading (status : Nat)
  | writing (status : Nat)
  | pointers
  | provider
  deriving DecidableEq

variable {j : Job} {b : ByteArray} {libs : List InputFile}

structure Calls (a : Scope.Agreement j b libs) where
  values : List Code.Function
  left : Code.observe a.left = .ok values
  right : Code.observe a.right = .ok values

def checkCalls (a : Scope.Agreement j b libs) : Except String (Calls a) := do
  match l : Code.observe a.left, r : Code.observe a.right with
  | .error e,_ | _,.error e => throw e
  | .ok xs,.ok ys =>
    if eq : xs = ys then return ⟨xs,l,eq.symm ▸ r⟩
    throw "selected functions differ"

structure Execution (a : Scope.Agreement j b libs) (status : Nat) where
  calls : Calls a
  trace : List Code.Function
  invoked : trace ≠ []
  first : Exit.observe a.left calls.values 1024 = .ok (trace,status)
  second : Exit.observe a.right calls.values 1024 = .ok (trace,status)

def checkExit (a : Scope.Agreement j b libs) (status : Nat) :
    Except String (Execution a status) := do
  let c ← checkCalls a
  match l : Exit.observe a.left c.values 1024, r : Exit.observe a.right c.values 1024 with
  | .error e,_ | _,.error e => throw e
  | .ok (xs,m),.ok (ys,n) =>
    if used : xs ≠ [] then
      if ok : xs = ys ∧ m = status ∧ n = status then
        return ⟨c,xs,used,ok.2.1 ▸ l,by rw [r,ok.1,ok.2.2]⟩
      throw "different call trace or exit status"
    throw "expected an executed imported call"

structure Data (a : Scope.Agreement j b libs) : Prop where
  used : Pointers.sources j ≠ []
  same : ∀ label ∈ Pointers.sources j, Pointers.Same j a.left a.right label

def checkData (a : Scope.Agreement j b libs) : Except String (PLift (Data a)) := do
  if used : Pointers.sources j ≠ [] then
    if ok : ∀ label ∈ Pointers.sources j, Pointers.Same j a.left a.right label then
      return ⟨used,ok⟩
    throw "different data, pointer target or placement"
  throw "expected data pointers"

def Extra (a : Scope.Agreement j b libs) : Role → Type
  | .scope => Unit
  | .consumer => Calls a
  | .entry n => Execution a n
  | .relay => Relay.Routes a
  | .nested n => Relay.Agreement a n
  | .scalars => Read.Scalars a
  | .reading n => Read.Observation a n
  | .writing n => Mutation.Observation a n
  | .pointers => PLift (Data a)
  | .provider => ExportAgreement a.left a.right

/-- These properties do not depend on file offsets. Enforce them even
if both loader scopes happen to select exactly the same definitions. -/
def Settings (j : Job) (o : Relr.Dynamic.Dso) :=
  Relr.Dynamic.Lazy.eager policy o.dir.ts = j.now ∧
  (o.dir.ts.lookup 4).isSome = (j.output.hashStyle != .gnu) ∧
  (o.dir.ts.lookup 0x6ffffef5).isSome = (j.output.hashStyle != .sysv) ∧
  (Relr.Dynamic.Dir.headers o.src.bytes).any (·.kind == 0x6474e552) = j.output.relro

instance (j o) : Decidable (Settings j o) := by
  unfold Settings
  infer_instance

structure Agreement (j : Job) (b : ByteArray) (libs : List InputFile) (role : Role)
    extends Scope.Agreement j b libs where
  settings : Settings j left.main ∧ Settings j right.main ∧
    (left.main.dir.ts.lookup 36).isSome = (right.main.dir.ts.lookup 36).isSome
  extra : Extra toAgreement role

def compare (j : Job) (b : ByteArray) (libs : List InputFile) (role : Role) :
    Except String (Agreement j b libs role) := do
  let a ← Scope.compare j b libs
  let extra ← (match role with
    | .scope => pure ()
    | .consumer => checkCalls a
    | .entry n => checkExit a n
    | .relay => Relay.compareRoutes a
    | .nested n => Relay.compare a n
    | .scalars => Read.scalars a
    | .reading n => Read.check a n
    | .writing n => Mutation.check a n
    | .pointers => checkData a
    | .provider => compareExports a.left a.right : Except String (Extra a role))
  if ok : Settings j a.left.main ∧ Settings j a.right.main ∧
      (a.left.main.dir.ts.lookup 36).isSome = (a.right.main.dir.ts.lookup 36).isSome then
    return ⟨a,ok,extra⟩
  throw "binding, hash, RELRO or RELR settings differ"

theorem Agreement.bindings {role} (a : Agreement j b libs role) :
    Scope.Covers a.left a.right ∧ Scope.Covers a.right a.left :=
  Scope.equivalent a.toAgreement

theorem Agreement.advertised (a : Agreement j b libs .provider) :
    Includes a.left a.right ∧ Includes a.right a.left :=
  ExportAgreement.bodies a.extra

/-- The field theorem for this exact pair includes each local pointer
under any bias and write order, each symbolic pointer and all plain
bytes under arbitrary prior lazy calls. -/
def Agreement.pointers (a : Agreement j b libs .pointers) : Pointers.Agreement j b libs :=
  let e : PLift (Data a.toAgreement) := a.extra
  ⟨a.toAgreement,e.down.used,e.down.same⟩

theorem Agreement.exits {status} (a : Agreement j b libs (.entry status)) :
    ∃ fs, fs ≠ [] ∧ Exit.Exits a.left fs status ∧ Exit.Exits a.right fs status := by
  have e : Execution a.toAgreement status := a.extra
  let code : Code.Agreement j b libs :=
    ⟨a.toIndependent,e.calls.values,e.calls.left,e.calls.right⟩
  let run : Exit.Agreement j b libs status := ⟨code,e.trace,e.invoked,e.first,e.second⟩
  exact ⟨e.trace,Exit.sameExit run⟩

theorem Agreement.scalars (a : Agreement j b libs .scalars) :
    ∃ xs, xs ≠ [] ∧ Payload a.left xs ∧ Payload a.right xs := by
  have h : Read.Scalars a.toAgreement := a.extra
  exact ⟨h.data,h.used,h.loaded⟩

theorem Agreement.reading {n} (a : Agreement j b libs (.reading n)) :
    ∃ trace, (∃ r p o w x, Chain.Event.load r p o w x ∈ trace) ∧
      trace.any Chain.Event.called ∧ Chain.Exits a.left trace n ∧ Chain.Exits a.right trace n ∧
      ∀ e ∈ trace, Read.Seen a.left e ∧ Read.Seen a.right e := by
  have h : Read.Observation a.toAgreement n := a.extra
  obtain ⟨loads,calls,l,r⟩ := h.exits
  exact ⟨h.trace,loads,calls,l,r,fun _ mem => h.each mem⟩

theorem Agreement.written {n} (a : Agreement j b libs (.writing n)) :
    ∃ trace, Mutation.Aliased trace ∧ trace.any Chain.Event.called ∧ trace.any Read.isRead ∧
      Mutation.SameState a.toAgreement trace n ∧
      ∀ e ∈ trace, Read.Seen a.left e ∧ Read.Seen a.right e := by
  have h : Mutation.Observation a.toAgreement n := a.extra
  exact ⟨h.trace,h.written,h.called,h.read,Mutation.state h.toObservation,fun _ mem => h.each mem⟩

theorem Agreement.nested {status} (a : Agreement j b libs (.nested status)) :
    ∃ fs, Relay.Nested fs ∧ Relay.Exits a.left fs status ∧ Relay.Exits a.right fs status ∧
      ∀ r ∈ fs, Relay.Reached a.left r ∧ Relay.Reached a.right r := by
  have e : Relay.Agreement a.toAgreement status := a.extra
  exact ⟨e.trace,e.used,e.left,e.right,fun _ mem => e.samePath mem⟩

theorem Agreement.functions (a : Agreement j b libs .consumer) {op : Operand} {i : Nat}
    (row : (operands j)[i]? = some op) :
    ∃ (f : Code.Function) (p q : Nat), 0 < f.body.length ∧
      Code.Transfer a.left p op f ∧ Code.Transfer a.right q op f := by
  have calls : Calls a.toAgreement := a.extra
  let code : Code.Agreement j b libs :=
    ⟨a.toIndependent,calls.values,calls.left,calls.right⟩
  obtain ⟨f,left,right⟩ := Code.sameFunction code row
  obtain ⟨nonempty,p,_,atP⟩ := Code.loadedBody left
  obtain ⟨_,q,_,atQ⟩ := Code.loadedBody right
  exact ⟨f,p,q,nonempty,atP,atQ⟩

end LinkHistoryDynamic
