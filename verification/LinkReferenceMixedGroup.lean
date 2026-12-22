import LinkReferenceWhole

/-! Process a group containing required files, lazy libraries and other
groups. Keep each object's original slot until the group closes, including
when a later input pulls an earlier member on a rescan. -/
namespace LinkReference.Sequence
open LinkObjects LinkResolve Relr.Elf

inductive Item where
  | required (input : Whole.Input)
  | library (archive : Archive)

def Item.input : Item → Whole.Input
  | .required x => x
  | .library a => .archive a

/-- GNU ld lets one group contain another, most often because a library
such as libm.a is a script with its own GROUP. -/
inductive Tree (α : Type) where
  | leaf (value : α)
  | group (items : List (Tree α))

namespace Tree
variable {α β : Type}

mutual
def leaves : Tree α → List α
  | .leaf x => [x]
  | .group ts => leavesAll ts
def leavesAll : List (Tree α) → List α
  | [] => []
  | t :: ts => leaves t ++ leavesAll ts
end

mutual
def map (f : α → β) : Tree α → Tree β
  | .leaf x => .leaf (f x)
  | .group ts => .group (mapAll f ts)
def mapAll (f : α → β) : List (Tree α) → List (Tree β)
  | [] => []
  | t :: ts => map f t :: mapAll f ts
end

mutual
/-- Enough steps to enter every group and rescan it after each pull. -/
def nodes : Tree α → Nat
  | .leaf _ => 1
  | .group ts => nodesAll ts + 1
def nodesAll : List (Tree α) → Nat
  | [] => 0
  | t :: ts => nodes t + nodesAll ts
end
end Tree

def inputs (items : List (Tree Item)) := (Tree.leavesAll items).map Item.input

namespace Mixed

/-- Each archive is scanned as one unit. A whole archive supplies its
members as consecutive ordinary objects, including those without exports. -/
structure Batch where
  required : Bool
  files : List ByteArray
  rows : List Object

def Batch.mandatory (b : Batch) := if b.required then b.rows else []

def files (ts : List (Tree Batch)) := (Tree.leavesAll ts).flatMap Batch.files
def rows (ts : List (Tree Batch)) := (Tree.leavesAll ts).flatMap Batch.rows
def mandatory (ts : List (Tree Batch)) := (Tree.leavesAll ts).flatMap Batch.mandatory

def declarations (decode : Ar.Reader) (mode : ReadMode) (base : Nat)
    (files : List ByteArray) : ResultOf (List Object) :=
  files.indexed.mapM fun (i,b) => UnitFile.object <$> decode (base+i) b mode

def batch (decode : Ar.Reader) (mode : ReadMode) (base : Nat) (item : Item) : ResultOf Batch := do
  let (required,files) ← match item with
    | .required x => do pure (true, ← Whole.expand base [x] mode decode)
    | .library a => do pure (false, ← a.lazyMembers base mode decode)
  return ⟨required,files,← declarations decode mode base files⟩

mutual
def one (decode : Ar.Reader) (mode : ReadMode) (base : Nat) : Tree Item → ResultOf (Tree Batch)
  | .leaf item => return .leaf (← batch decode mode base item)
  | .group ts => return .group (← catalogue decode mode base ts)
def catalogue (decode : Ar.Reader) (mode : ReadMode) (base : Nat) :
    List (Tree Item) → ResultOf (List (Tree Batch))
  | [] => pure []
  | t :: ts => do
    let b ← one decode mode base t
    return b :: (← catalogue decode mode (base + (files [b]).length) ts)
end

structure State where
  live : List Object
  pending : List Object

/-- Keep only unused slots for the next search. Even equal byte strings
have distinct file slots. Use the same erasure as LinkResolve.drain. -/
def search (mode : ArchiveMode) (s : State) : State :=
  let live := select ⟨s.live,s.pending,mode⟩
  let used := live.drop s.live.length
  ⟨live,used.foldl (fun pool o => pool.erase o) s.pending⟩

def add (mode : ArchiveMode) (s : State) (o : Object) : State :=
  search mode {s with live := s.live ++ [o]}

/-- In demand order a new request may immediately pull a previous member.
Every earlier library is already settled, so nesting has no effect. -/
def visit (mode : ArchiveMode) (s : State) (b : Batch) : State :=
  if b.required then b.rows.foldl (add mode) s
  else search mode ⟨s.live,s.pending ++ b.rows⟩

/-- GNU ld settles one archive before it reads the next. Leave the
unused members in place for the next pass. -/
def once (live : List Object) (b : Batch) : List Object × Batch :=
  if b.required then (live ++ b.rows,{b with rows := []})
  else
    let s := search .gnu ⟨live,b.rows⟩
    (s.live,{b with rows := s.pending})

def across (f : List Object → Tree Batch → List Object × Tree Batch) (live : List Object) :
    List (Tree Batch) → List Object × List (Tree Batch)
  | [] => (live,[])
  | t :: ts =>
    let (live,t) := f live t
    let (live,ts) := across f live ts
    (live,t :: ts)

/-- Required files are read once. -/
def spend (b : Batch) : Batch := if b.required then {b with rows := []} else b

/-- Repeat complete passes over a group until one of them adds nothing.
An inner group closes on every pass over the outer one. -/
def pass : Nat → List Object → Tree Batch → List Object × Tree Batch
  | _,live,.leaf b => let (live,b) := once live b; (live,.leaf b)
  | 0,live,.group ts =>
    (live ++ mandatory ts,.group (Tree.mapAll spend ts))
  | n+1,live,.group ts =>
    let (next,ts) := across (pass n) live ts
    if next.length == live.length then (next,.group ts) else pass n next (.group ts)

def steps (ts : List (Tree Batch)) := ((rows ts).length + 2) * (Tree.nodesAll ts + 1)

/-- Close the group before leaving it in every mode. -/
def finish (mode : ArchiveMode) (initial : List Object) (batches : List (Tree Batch)) : State :=
  if mode == .gnu then
    let (live,t) := pass (steps batches) initial (.group batches)
    search mode ⟨live,rows [t]⟩
  else search mode ((Tree.leavesAll batches).foldl (visit mode) ⟨initial,[]⟩)

end Mixed
end LinkReference.Sequence
