import LinkHistoryDynamic

/-! Keep the last successful recipe at every output path, including the
ones the user never asks to relink. Recheck a client when *any* of its
direct or runtime inputs changes. No dependency or dirty bits come from
the native cache. -/
namespace LinkHistoryClients
open LinkDelta.Dynamic
open LinkHistoryDynamic (Project)
open LinkObjects.Observed (Kind Plan)

structure Recipe (α : Type) where
  dst : Nat
  direct : List Nat
  runtime : List Nat
  job : α

structure Policy (α : Type) where
  prepare : Recipe α → Files → Except String Target
  compare : Recipe α → Project → ByteArray → ByteArray → Except String Unit

variable {α : Type}

structure Directory (α : Type) where
  files : Project
  live : List (Recipe α)

def empty : Directory α := ⟨⟨fun _ => none,fun _ => none⟩,[]⟩

def alone (s : Directory α) : Directory α := {s with live := []}

structure Change (α : Type) where
  recipe : Recipe α
  kind : Kind
  plan : Plan

def Recipe.keys (r : Recipe α) := r.direct ++ r.runtime

/-- The same read restriction drives both the build and the observation.
A missing input cannot fall through to a file in the other directory. -/
def Recipe.scope (r : Recipe α) (fs : Files) : Files :=
  fun i => if i ∈ r.keys then fs i else none

def Recipe.edit (r : Recipe α) (p : Policy α) : Edit :=
  ⟨r.dst,fun fs => p.prepare r (r.scope fs)⟩

def Recipe.check (r : Recipe α) (p : Policy α) (s : Project) : Except String Unit := do
  let a ← readLibraryAt s.reference r.dst
  let b ← readLibraryAt s.native r.dst
  let fresh ← rebuild s.reference (r.edit p)
  if a.data ≠ fresh.data then throw "incumbent differs from a fresh Lean link"
  p.compare r ⟨r.scope s.reference,r.scope s.native⟩ a b

def Consistent (p : Policy α) (s : Directory α) :=
  ∀ r ∈ s.live, r.check p s.files = .ok ()

def checkAll (p : Policy α) (s : Project) : List (Recipe α) → Except String Unit
  | [] => .ok ()
  | r :: rs => do
    r.check p s
    checkAll p s rs

def retained (s : Directory α) (dst : Nat) :=
  s.live.filter (fun r => r.dst != dst)

def put (s : Directory α) (r : Recipe α) (a b : ByteArray) : Directory α :=
  ⟨⟨install s.files.reference r.dst a,install s.files.native r.dst b⟩,r :: retained s r.dst⟩

/-- The slow specification always rebuilds the requested output and
checks every installed file. The incremental implementation sparsely
repairs one output and visits only its consumers and itself. -/
def candidate (p : Policy α) (fast : Bool) (s : Directory α) (e : Change α) :
    Except String (Directory α) := do
  let r := e.recipe
  let b ← e.plan.apply (s.files.native r.dst) e.kind
  let a ← (if fast then incremental else rebuild) s.files.reference (r.edit p)
  let t := put s r a b
  let others := retained s r.dst
  checkAll p t.files (r :: if fast then others.filter (fun x => r.dst ∈ x.keys) else others)
  return t

def advance (p : Policy α) (fast : Bool) (s : Directory α) (e : Change α) :=
  (candidate p fast s e).toOption.getD s

def run (p : Policy α) (fast : Bool) (s : Directory α) (es : List (Change α)) :=
  es.foldl (advance p fast) s

end LinkHistoryClients
