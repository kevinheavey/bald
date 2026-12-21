import LinkReferenceBoundaries
import LinkReferenceScriptAudit

/-! An input relocation can use a symbol assigned by SECTIONS. Reserve the
names before the first lazy archive search. Only the final values take part
in relocation. Re-execution must reproduce the file choices and bindings. -/
namespace LinkReference.ScriptSymbols
open LinkObjects LinkResolve Relr.Elf Relr.Dynamic Packing

structure Declaration where
  spelling : String
  name : SymbolName
  dot : Bool

private def names (c : Script.Command) : List (String × Script.Tree) :=
  match c.assignment with
  | some t => [(c.name,t)]
  | none => c.body.filterMap fun
    | .assign n t => some (n,t)
    | _ => none

/-- An assignment to the same name replaces the earlier value. -/
def declarations (opt : LinkOptions) : ResultOf (List Declaration) := do
  let some src := opt.script | return []
  let some cs := Script.script src | throw "unsupported script"
  let mut seen := []
  let mut ds := []
  for (s,t) in (cs.flatMap names).reverse do
    if s == "." || seen.contains s then continue
    let xs := s.toList.map Char.toNat
    need (s.toList.all Script.ident && (Script.literal false s).isNone &&
      s != "SIZEOF_HEADERS") "unsupported script symbol name"
    if h : xs ≠ [] ∧ 0 ∉ xs ∧ ∀ x ∈ xs, x < 256 then
      let dot := match t with
        | .atom "." => true
        | _ => false
      ds := Declaration.mk s ⟨xs,h.1,h.2.1,h.2.2⟩ dot :: ds
      seen := s :: seen
    else throw "invalid script symbol name"
  return ds

def placeholder (d : Declaration) : Assignment := ⟨d.name,0,none⟩

def owners (gs : List Packing.Group) (name : Option String) (v : Nat) : List AssignmentOwner :=
  gs.indexed.filterMap fun (i,g) => do
    let a ← g.requested
    match name with
    | some n => guard (g.name == n.toList.map Char.toNat)
    | none => guard (a ≤ v && v ≤ finish a g.parts g.padding)
    return ⟨i,g.name,a⟩

/-- A body-relative value identifies its output directly. For a plain
top-level capture of dot, prefer the output starting at that address. -/
def owner (gs : List Packing.Group) (d : Declaration) (name : Option String) (v : Nat) :
    ResultOf (Option AssignmentOwner) := do
  if name.isSome then
    let [o] := owners gs name v | throw "ambiguous script symbol section"
    return some o
  if !d.dot then return none
  let candidates := owners gs none v
  return (candidates.find? (·.addr == v)).orElse fun _ => candidates.head?

def read (p : Plan ps) (d : Declaration) : ResultOf Assignment := do
  let some (v,k) := p.symbols.lookup d.spelling | throw "script did not define symbol"
  return ⟨d.name,v,← owner p.groups d k v⟩

/-- The alternate-layout audit must also recompute values derived from
SIZEOF_HEADERS. The candidate supplies only its table dimensions. -/
def evaluate (j : Job) (external : Option Nat) : Option (Plan j.parts) := do
  match external with
  | none => proposed j
  | some size =>
    let src ← j.options.script
    ScriptLayout.replay src j.parts size

def measure (j : Job) (ds : List Declaration) (external : Option Nat) : ResultOf (List Assignment) := do
  let some p := evaluate j external | throw "unsupported script or invalid executable placement"
  ds.mapM (read p)

def view (a : Assignment) := (a.name.bytes,a.value,a.owner)

def stable (first last : Job) (ds : List Declaration) (xs : List Assignment)
    (external : Option Nat) : Prop :=
  (select first.source.input).map Object.fileSlot = (select last.source.input).map Object.fileSlot ∧
  first.parts.map (·.block.id) = last.parts.map (·.block.id) ∧
  ((measure last ds external).toOption.map (List.map view)) = some (xs.map view)

instance (first last : Job) (ds : List Declaration) (xs : List Assignment)
    (external : Option Nat) : Decidable (stable first last ds xs external) := by
  unfold stable
  infer_instance

def supply (opt : LinkOptions) (xs : List Assignment) :=
  {opt with definitions := opt.definitions ++ xs}

def resolve (opt : LinkOptions) (external : Option Nat) (build : LinkOptions → ResultOf α)
    (observe : α → ResultOf Job) : ResultOf α := do
  let ds ← declarations opt
  if ds.isEmpty then return ← build opt
  let first ← observe (← build (supply opt (ds.map placeholder)))
  let xs ← measure first ds external
  let result ← build (supply opt xs)
  let last ← observe result
  need (decide (stable first last ds xs external)) "unstable script symbol resolution"
  return result

end LinkReference.ScriptSymbols
