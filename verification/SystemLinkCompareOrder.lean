import SystemLinkLayout

/-! The order between archive members. LLD puts a member where it loads it: a file, then the members that it needs,
then those that they need. Bald's one-pass planner follows that order. Its separate
[unordered planner](../clanker-docs/output-order-policy.md) for large queues can order the members that one input
brings in by command and archive position, unless two of them compete for a weak name. A program can see the
difference in its constructors and in tables between `__start_` and `__stop_`. -/
namespace SystemLink.Compare
open Std

/-- Split files in LLD's order into rounds: a file and all that it brings in. LLD reads the inputs in turn, and one
can only bring in members before it. So each new greatest place starts a round. The files come with their places. -/
def rounds (files : List (Nat × Nat)) : List (List (Nat × Nat)) :=
  (files.foldl (init := ([],0)) fun
    | (r::rs,most),f => if f.2 < most then ((f::r)::rs,most) else ([f]::r::rs,f.2)
    | ([],_),f => ([[f]],f.2)).1.reverse.map List.reverse

/-- Whether two of the files define one name, and one of them weakly. -/
def contested (files : List ObjectFile) : Bool := Id.run do
  let mut seen : HashMap String (Nat × Bool) := {}
  for (f,i) in files.zipIdx do
    for s in f.symbols do
      if s.binding == 0 || s.location matches .undefined then continue
      let weak := s.binding == 2
      if let some (j,other) := seen[s.name]? then
        if j != i && (weak || other) then return true
      seen := seen.insert s.name (i,weak)
  return false

/-- Where Bald puts each file, or nothing if that is the order of LLD or GNU ld. -/
def Bald.ranks (x : Plan) : Array Nat := Id.run do
  if x.options.inputs.isEmpty then return #[]
  let files := x.link.source.files
  -- Of two members with one name in one archive, the first counts.
  let places : HashMap String (Nat × Bool) :=
    x.options.inputs.zipIdx.foldl (init := {}) fun m ((path,member),i) => m.insertIfNew path (i,member)
  let place := fun i => places.getD files[i]!.path (0,false)
  -- GNU ld puts a member of a group where it loads it. Bald leaves it where the command has the archive.
  if !x.options.lazy then
    let order := ((List.range files.size).map fun i => (i,(place i).1)).mergeSort fun a b => decide (a.2 ≤ b.2)
    if order.map (·.1) == List.range files.size then return #[]
    return (order.map (·.1)).zipIdx.foldl (init := Array.replicate files.size 0) fun ranks (i,rank) => ranks.set! i rank
  let mut order : Array Nat := #[]
  for round in rounds ((List.range files.size).map fun i => (i,(place i).1)) do
    -- An object of the command stays before what it needs.
    let (first,members) := match round with
      | (i,p)::rest => if (place i).2 then ([],round) else ([(i,p)],rest)
      | [] => ([],[])
    let sorted := members.mergeSort fun a b => decide (a.2 ≤ b.2)
    let sorted := if sorted == members || contested (members.map fun m => files[m.1]!) then members else sorted
    order := order ++ (first ++ sorted).map (·.1)
  if order == Array.range files.size then return #[]
  return order.zipIdx.foldl (init := Array.replicate files.size 0) fun ranks (i,rank) => ranks.set! i rank

/-- The pieces of an output section with the files in this order. -/
def rearranged (x : Plan) (ranks : Array Nat) (s : OutputSection) : Array (Nat × Nat) :=
  let key := fun i => (priority x.atoms[i]!.data.name,ranks[x.atoms[i]!.file]!)
  let order := ((s.pieces.toList.map fun p => (key p.1,p.1)).mergeSort fun a b =>
    a.1.1 < b.1.1 || a.1.1 == b.1.1 && a.1.2 ≤ b.1.2).map (·.2)
  let spans := CoreLink.Layout.place 0 (order.map fun i => (x.atoms[i]!.data.size,x.atoms[i]!.data.align))
  (order.zipWith (fun i span => (i,span.1)) spans).toArray

end SystemLink.Compare
