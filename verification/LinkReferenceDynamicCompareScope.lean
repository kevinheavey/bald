import LinkReferenceDynamicIndependent

/-! Compare the full set of dynamic symbol bindings across two graphs.
A short stub using a GLOB_DAT can replace a separate JUMP_SLOT, so
coalescing and relocation table order do not distinguish lookups. -/
namespace LinkReference.Dynamic.Compare.Scope
open Relr.Dynamic

structure Key where
  owner : Name
  name : Name
  version : Option Name
  hidden : Bool
  weak : Bool
  defined : Bool
  visibility : Nat
  deriving DecidableEq

def key (s : Relr.Dynamic.Symbol) : Key :=
  ⟨s.owner,s.name,s.versionName,s.hiddenVersion,s.weak,s.defined,s.visibility⟩

structure Outcome where
  requester : Name
  reference : Key
  addend : Option Nat
  provider : Option Key
  deriving DecidableEq

def winner (scope : List Relr.Dynamic.Symbol) (s : Relr.Dynamic.Symbol) :=
  if s.bindLocal || s.visibility != 0 then some (key s)
  else (search false scope s).map key

def adjustment (e : Expr) :=
  match e with
  | .absolute _ a => some a
  | _ => none

def outcome (scope : List Relr.Dynamic.Symbol) (o : Dso) (r : Request) (s : Relr.Dynamic.Symbol) :=
  Outcome.mk o.dir.soname (key s) (adjustment r.expr) (winner scope s)

def rows (os : List Dso) : List Outcome :=
  let scope := scopeOf os
  os.flatMap fun o => o.rs.filterMap fun r => r.expr.ref.map (outcome scope o r)

def Same (a b : List Dso) :=
  let left := rows a
  let right := rows b
  (∀ x ∈ left, x ∈ right) ∧ (∀ y ∈ right, y ∈ left)

instance (a b) : Decidable (Same a b) := by
  unfold Same
  infer_instance

/-- Two programs, each with its own libraries and layout, in which every reference of every
file finds the same definition. -/
structure Twin {src dst : Source} {files others : List Source} (left : Loaded src files) (right : Loaded dst others) : Prop where
  ready : left.objects.all (bindNow left.objects) ∧ right.objects.all (bindNow right.objects)
  same : Same left.objects right.objects

structure Agreement (j : Job) (b : ByteArray) (libs : List InputFile)
    extends Independent j b libs where
  same : Same left.objects right.objects

def compare (j : Job) (other : ByteArray) (libs : List InputFile) :
    Except String (Agreement j other libs) := do
  let pair ← independent j other libs
  if same : Same pair.left.objects pair.right.objects then
    return ⟨pair,same⟩
  throw "dynamic scope bindings differ"

end LinkReference.Dynamic.Compare.Scope
