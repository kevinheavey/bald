import SystemLinkCompare
import LinkReferenceDynamicCompareScopeProofs
import LinkReferenceDynamicChainStartupProofs
import LinkReferenceDynamicChainEffects

/-! Run two files that compare equal to one plan, each with its own libraries. Both call the
same functions, read and write the same values and stop with the same status, wherever the
linkers and loaders put things and whenever functions are bound. The interpreter knows the
integer instructions of a freestanding program and its libraries, and gives up on others. -/
namespace SystemLink.Compare
open Std
open LinkReference.Dynamic.Compare (Binding)
open LinkReference.Dynamic.Compare.Chain (Program Twin Exits Final Label locate catalog certifyTwin)
open LinkReference.Dynamic.Compare.Chain.Startup (Started)

/-- The program itself, at address zero of its own. -/
def Agreement.source {x : Image} {b : ByteArray} {f : Option Folding} (_ : Agreement x b f) : Relr.Dynamic.Source :=
  ⟨b,0,some (LinkReference.Dynamic.ascii "<main>")⟩

/-- The comparison has found the section that the program starts in, and the symbol of each
reference. A call or load through another word, or for another name, is an error. -/
instance Agreement.program {x : Image} {b : ByteArray} {f : Option Folding} (a : Agreement x b f) (files : List Relr.Dynamic.Source) :
    Program a.source files where
  locate _ _ := do
    let some k := x.plan.link.source.index[x.plan.options.entry.getD "_start"]? | throw "missing entry point"
    let .inside file n off := x.plan.place k | throw "missing entry point"
    let at_ := fun i => (x.plan.atoms[i]?).any fun (s : Atom) => s.file == file && s.data.index == n
    let some s := a.report.contents.find? (at_ ·.atom) | throw "missing entry point"
    return (s.base,(origin x s.atom).size,off)
  check _ _ base pc width e := do
    let some r := a.report.references.find? (·.field == base+pc+width-4) | throw "missing input operand"
    let want := x.wantedSymbol r.key
    require (r.use == .address && r.site == e.site && want.name == e.sym.name && want.version.map (·.2) == e.sym.versionName)
      "redirected input operand"

/-- Two files of one command that ran in the same way. -/
structure SameRun (x : Image) (one two : ByteArray) (folding : Option Folding) (status fuel : Nat) where
  first : Agreement x one none
  second : Agreement x two folding
  files : List Relr.Dynamic.Source
  others : List Relr.Dynamic.Source
  left : LinkReference.Dynamic.Compare.Loaded first.source files
  right : LinkReference.Dynamic.Compare.Loaded second.source others
  scope : LinkReference.Dynamic.Compare.Scope.Twin left right
  twin : Twin left right status fuel

def sameRun (x : Image) (one two : ByteArray) (files others : List Relr.Dynamic.Source) (freedom : Freedom) (status fuel : Nat) :
    Result (SameRun x one two freedom.folds status fuel) := do
  let first ← run x one
  let second ← run x two freedom
  let left ← Relr.Dynamic.Lazy.verify first.source files LinkReference.Dynamic.policy
  let right ← Relr.Dynamic.Lazy.verify second.source others LinkReference.Dynamic.policy
  let ready ← CoreLink.need _ "unbound runtime dependency"
  let same ← CoreLink.need _ "dynamic scope bindings differ"
  let twin ← certifyTwin left right status fuel
  return ⟨first,second,files,others,left,right,⟨ready.down,same.down⟩,twin⟩

variable {x : Image} {one two : ByteArray} {f : Option Folding} {status fuel : Nat}

/-- Each reference of the program and its libraries finds the same definition in both, by the
loader's own search: the first module that has the name and version, breadth first. The word at
each site then holds its address in that load, whichever functions have been bound. -/
theorem SameRun.found (r : SameRun x one two f status fuel) :
    LinkReference.Dynamic.Compare.Scope.Covers r.left r.right ∧
      LinkReference.Dynamic.Compare.Scope.Covers r.right r.left :=
  r.scope.equivalent

/-- Both programs stop with this status after the same calls, loads and stores, whatever
functions each has bound at every instruction. -/
theorem SameRun.exits (r : SameRun x one two f status fuel) :
    r.twin.trace.any LinkReference.Dynamic.Compare.Chain.Event.called ∧
      Exits r.left r.twin.trace status ∧
      Exits r.right r.twin.trace status :=
  r.twin.exits

/-- Nothing else can happen: each terminating run has this trace and status. -/
theorem SameRun.unique (r : SameRun x one two f status fuel) {es n}
    (other : Exits r.left es n ∨ Exits r.right es n) :
    es = r.twin.trace ∧ n = status :=
  other.elim
    (fun h => LinkReference.Dynamic.Compare.Chain.unique h r.exits.2.1)
    (fun h => LinkReference.Dynamic.Compare.Chain.unique h r.exits.2.2)

/-- In the end, each byte that has a public name holds the same value in both. -/
theorem SameRun.final (r : SameRun x one two f status fuel) :
    ∃ s t, Final r.left r.twin.trace status s ∧
      Final r.right r.twin.trace status t ∧
      ∀ k : Label, (locate (catalog r.left) k).bind (fun p => s.heap.lookup p) =
        (locate (catalog r.right) k).bind (fun p => t.heap.lookup p) :=
  r.twin.state

/-- The same when the constructors have run and the program itself starts. -/
theorem SameRun.startup (r : SameRun x one two f status fuel) :
    ∃ s t, Started r.left r.twin.trace status s ∧
      Started r.right r.twin.trace status t ∧
      ∀ k : Label, (locate (catalog r.left) k).bind (fun p => s.heap.lookup p) =
        (locate (catalog r.right) k).bind (fun p => t.heap.lookup p) :=
  r.twin.startup

end SystemLink.Compare
