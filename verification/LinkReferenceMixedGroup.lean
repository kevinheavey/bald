import LinkReferenceWhole

/-! Process a group containing both required files and lazy libraries.
Keep each object's original slot until the group closes, including when
a later input pulls an earlier member on a rescan. -/
namespace LinkReference.Sequence
open LinkObjects LinkResolve Relr.Elf

inductive Item where
  | required (input : Whole.Input)
  | library (archive : Archive)

def Item.input : Item → Whole.Input
  | .required x => x
  | .library a => .archive a

namespace Mixed

/-- Each archive is scanned as one unit. A whole archive supplies its
members as consecutive ordinary objects, including those without exports. -/
structure Batch where
  required : Bool
  files : List ByteArray
  rows : List Object

def declarations (decode : Ar.Reader) (mode : ReadMode) (base : Nat)
    (files : List ByteArray) : ResultOf (List Object) :=
  files.indexed.mapM fun (i,b) => UnitFile.object <$> decode (base+i) b mode

def catalogue (decode : Ar.Reader) (mode : ReadMode) (base : Nat) :
    List Item → ResultOf (List Batch)
  | [] => pure []
  | item :: rest => do
    let (required,files) ← match item with
      | .required x => do pure (true, ← Whole.expand base [x] mode decode)
      | .library a => do pure (false, ← a.lazyMembers base mode decode)
    let rows ← declarations decode mode base files
    return ⟨required,files,rows⟩ :: (← catalogue decode mode (base+files.length) rest)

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
  let more := {s with live := s.live ++ [o]}
  if mode == .gnu then more else search mode more

/-- With GNU map order, give each archive its initial scan at its
command-line position. In demand order a new request may immediately
pull a previous member. In both cases close the group before leaving. -/
def visit (mode : ArchiveMode) (s : State) (b : Batch) : State :=
  if b.required then b.rows.foldl (add mode) s
  else if mode == .gnu then
    let now := search mode ⟨s.live,b.rows⟩
    ⟨now.live,s.pending ++ now.pending⟩
  else search mode ⟨s.live,s.pending ++ b.rows⟩

def finish (mode : ArchiveMode) (initial : List Object) (batches : List Batch) : State :=
  search mode (batches.foldl (visit mode) ⟨initial,[]⟩)

end Mixed
end LinkReference.Sequence
