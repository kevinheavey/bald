import DynRustCode
import DynSelectInput

/-! Semantics of the MIR calls used in provider lookup. States carry the
live locals, dropping borrows of immutable arguments. Each DSO iterator
element is paired with its indexed, in-range library record. -/
namespace Relr.Dynamic.Rust
open Select

def run (body : Body α) (m : Machine α σ) (n : Nat) (s : σ) :=
  steps m body.code n (.pending 0 s)

def Body.valid {α : Type} (b : Body α) (src : String) :=
  decode src b.signature b.dict = some b.code

theorem raw {b : Body α} {src : String} (ok : b.valid src) (m : Machine α σ)
    (n : Nat) (s : σ) : execute m b.dict src b.signature n s = run b m n s :=
  verified m ok n s

def linear (f : α → σ → σ) : Machine α σ :=
  ⟨fun op s => some (f op s),fun _ _ => none⟩

def flag (k : Nat) (p : Bool) (id : Nat) : Option Nat :=
  if id == k then some p.toNat else none

def kindMachine (k : Nat) : Machine KindOp (Bool × Nat) where
  apply op s := some (match op with
    | .isIfunc => (k == 10,s.2)
    | .func => (s.1,2)
    | .actual => (s.1,k)
    | .nop => s)
  read i s := flag 2 s.1 i

private theorem kindAux (k : Nat) (x : Bool) :
    steps (kindMachine k) KindOp.body.code 2
      (jump (kindMachine k) (x,0) (.branch 2 [(0,2)] 1)) =
      .stopped (x,if x then 2 else k) := by cases x <;> rfl

theorem kind (k : Nat) :
    run KindOp.body (kindMachine k) 3 (false,0) =
      .stopped (k == 10,Select.Mir.importType k) := kindAux k _

def typedMachine (k : Nat) : Machine TypedOp Bool := linear fun .typed _ => k != 0

theorem typedKind (k : Nat) :
    run TypedOp.body (typedMachine k) 1 false = .stopped (k != 0) := rfl

def policyMachine (lld : Bool) : Machine PolicyOp Bool := linear fun .invert _ => !lld

theorem policy (lld : Bool) :
    run PolicyOp.body (policyMachine lld) 1 false = .stopped (Select.Mir.refs lld) := rfl

def memberMachine (ids : List Nat) (i : Nat) : Machine MemberOp Bool := linear fun
  | .member,_ => ids.contains i
  | .nop,s => s

def goneMachine (ids : List Nat) (i : Nat) : Machine GoneOp Bool := linear fun
  | .member,_ => ids.contains i
  | .invert,s => !s

theorem membership (ids : List Nat) (i : Nat) :
    run MemberOp.body (memberMachine ids i) 2 false = .stopped (ids.contains i) ∧
    run GoneOp.body (goneMachine ids i) 2 false = .stopped (!ids.contains i) := ⟨rfl,rfl⟩

def refMachine (needed same : Bool) (k : Nat) : Machine RefOp (Bool × Option Nat) where
  apply op s := some (match op with
    | .notNeeded => (!needed,none)
    | .name | .nop => s
    | .no => (false,none)
    | .same => (same,none)
    | .thenSome => (s.1,if s.1 then some k else none)
    | .typed => (s.1,s.2.filter (· != 0)))
  read i s := flag 5 s.1 i

def refResult (r : Ref) (q : Query) :=
  if Select.Mir.accept r.needed (r.name == q.name) r.kind then some r.kind else none

private theorem refAux (n e : Bool) (k : Nat) :
    run RefOp.body (refMachine n e k) 7 (false,none) =
      .stopped (!n && e,if Select.Mir.accept n e k then some k else none) := by
  cases n <;> cases e
  · rfl
  · change Result.stopped (true,(some k).filter (· != 0)) = _
    simp [Option.filter,Select.Mir.accept]
  · rfl
  · rfl

theorem reference (r : Ref) (q : Query) :
    run RefOp.body (refMachine r.needed (r.name == q.name) r.kind) 7 (false,none) =
      .stopped (!r.needed && r.name == q.name,refResult r q) := refAux ..

def scanMachine (d : Library) (q : Query) : Machine RefsOp (Option Nat) :=
  linear fun
    | .find,_ => d.refs.findSome? (fun r => refResult r q)
    | _,s => s

theorem refs (d : Library) (q : Query) :
    run RefsOp.body (scanMachine d q) 6 none =
      .stopped ((d.refs.find? fun r => Select.Mir.accept r.needed (r.name == q.name)
        r.kind).map Ref.kind) := by
  change Result.stopped (d.refs.findSome? (fun r => refResult r q)) = _
  generalize d.refs = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.findSome?_cons,List.find?_cons]
    unfold refResult at *
    cases e : Select.Mir.accept x.needed (x.name == q.name) x.kind <;> simp [e,ih]

structure VerState where
  pos : Option Nat := none
  key : NameBytes := []
  sym : Option Export := none
  suffix : NameBytes := []
  same : Bool := false

def versionMachine (d : Library) (n : NameBytes) : Machine VersionOp VerState where
  apply op s := some (match op with
    | .position => {s with pos := marker n}
    | .base => {s with key := n.take (s.pos.getD 0)}
    | .lookup => {s with sym := d.defs.lookup s.key}
    | .suffix => {s with suffix := n.drop (s.pos.getD 0+2)}
    | .check => {s with same := (s.sym.bind Export.version == some s.suffix)}
    | .miss => {s with sym := none}
    | .thenSome => {s with sym := if s.same then s.sym else none}
    | _ => s)
  read i s := if i == 7 then some s.pos.isNone.toNat else flag 14 s.sym.isNone i

def projected (f : σ → β) : Result σ → Option β
  | .stopped s => some (f s)
  | _ => none

def defaultKey (d : Library) (n : NameBytes) : Option Export := do
  let i ← marker n
  let s ← d.defs.lookup (n.take i)
  if s.version == some (n.drop (i+2)) then some s else none

private theorem afterLookup (d : Library) (n : NameBytes) (i : Nat) (v : Option Export) :
    projected VerState.sym (steps (versionMachine d n) VersionOp.body.code 7
      (.pending 9 {pos := some i,key := n.take i,sym := v})) =
      some (v.bind fun s => if s.version == some (n.drop (i+2)) then some s else none) := by
  cases v <;> rfl

private theorem afterPosition (d : Library) (n : NameBytes) (idx : Option Nat) :
    projected VerState.sym (steps (versionMachine d n) VersionOp.body.code 11
      (.pending 3 {pos := idx})) =
    some (idx.bind fun i => (d.defs.lookup (n.take i)).bind fun s =>
      if s.version == some (n.drop (i+2)) then some s else none) := by
  cases idx with
  | none => rfl
  | some i => exact afterLookup d n i (d.defs.lookup (n.take i))

theorem version (d : Library) (n : NameBytes) :
    projected VerState.sym (run VersionOp.body (versionMachine d n) 14 {}) =
      some (defaultKey d n) := afterPosition d n (marker n)

def keyMachine (d : Library) (n : NameBytes) : Machine KeyOp (Option Export) :=
  linear fun
    | .lookup,_ => d.defs.lookup n
    | .fallback,s => s.orElse (fun _ => defaultKey d n)
    | .nop,s => s

theorem key (d : Library) (n : NameBytes) :
    run KeyOp.body (keyMachine d n) 3 none = .stopped (definition d n) := rfl

def resolveMachine (d : Library) (n : NameBytes) :
    Machine ResolveOp (Option (Library × Export)) :=
  linear fun
    | .definition,_ => (definition d n).map (d,·)
    | _,s => s

theorem candidate (d : Library) (n : NameBytes) :
    run ResolveOp.body (resolveMachine d n) 6 none =
      .stopped ((definition d n).map (d,·)) := rfl

end Relr.Dynamic.Rust
