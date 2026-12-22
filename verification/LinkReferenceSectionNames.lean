import LinkReferenceMerge

/-! A section with a C identifier for a name can supply __start_ and
__stop_ after ordinary definitions and archive providers have won.
Record the entire selected class before GC, including unnamed members. -/
namespace LinkReference.SectionBounds
open LinkObjects LinkPlan LinkResolve Relr.Elf

structure Edge where
  secName : Name
  name : SymbolName
  stop : Bool
  ids : List Nat

def named (name : Name) := sectionIdentifier name || (LinkArrays.family name).isSome

def spelling (name : Name) (stop : Bool) :=
  match LinkArrays.family name with
  | some k => k.marker stop
  | none => LinkReserved.ascii (if stop then "__stop_" else "__start_") ++ name

def edge (parts : List Part) (secName : Name) (stop : Bool) : Option Edge :=
  let xs := spelling secName stop
  let ids := (parts.filter (fun p => LinkArrays.canonical p.name == secName)).map (·.block.id)
  if ok : xs ≠ [] ∧ 0 ∉ xs ∧ ∀ x ∈ xs, x < 256 then
    some ⟨secName,⟨xs,ok.1,ok.2.1,ok.2.2⟩,stop,ids⟩
  else none

def requests (opt : LinkOptions) (i : Input) (parts : List Part) : List Edge :=
  let ps := surviving i parts opt
  let names := ((ps.map (LinkArrays.canonical ∘ Part.name)).filter named).eraseDups
  let possible := names.flatMap fun secName => [false,true].filterMap (edge ps secName)
  let refs := (select i).flatMap Object.refs
  let index := winners i
  possible.filter fun s =>
    let k := key s.name.bytes
    refs.any (·.key == k) && (index.find k).isNone

def Edge.use (s : Edge) (b : Block) :=
  let k := key s.name.bytes
  b.sites.any (·.key == some k) || b.markers.any (·.key == k)

def Edge.forced (e : Edge) (opt : LinkOptions) :=
  opt.forced.any (·.bytes == e.name.bytes)

/-- Add an edge from each referring block to every selected part of
the named section. Taking the closure once handles chains and cycles.
A declaration in a dead block alone does not retain any section. -/
def reached (opt : LinkOptions) (src : Source) (es : List Edge) :=
  let index := winners src.input
  let resolve := index.find
  let required := (opt.start :: opt.forced).filterMap fun s =>
    (resolve (key s.bytes)).map Defn.sectionId
  let named := (es.filter (·.forced opt)).flatMap Edge.ids
  let extra := (selected src).flatMap fun b =>
    (es.filter (·.use b)).flatMap fun e => e.ids.map (b.id,·)
  LinkResolve.live (src.roots ++ required ++ named) (edges src resolve ++ extra)

def active (r : Request) (i : Input) (ps : List Part) (es : List Edge) : List Edge :=
  if !r.gc then es else
  let s : Source := ⟨i,ps.map Part.block,[],true,r.options.excluded i ps⟩
  let roots := retainedRoots s ++ r.options.scriptRoots s ps
  let ids := Std.HashSet.ofList (reached r.options {s with roots := roots} es)
  let live := (selected s).filter fun b => ids.contains b.id
  es.filter fun e => e.forced r.options || live.any e.use

def Edge.used (s : Edge) (j : Job) :=
  !j.source.gc || s.forced j.options || (kept j.source (oracle j.source.input)).any s.use

structure Target where
  value : Nat
  bases : List (Nat × Nat)
  deriving DecidableEq

structure Binding where
  edge : Edge
  target : Target

def Binding.assignment (x : Binding) : Assignment := ⟨x.edge.name,x.target.value,none⟩
def Binding.marker (x : Binding) : SectionMarker := ⟨x.edge.name,x.target.bases⟩

def trial (s : Edge) : Binding := ⟨s,0,s.ids.map (·,0)⟩

def dormant (s : Edge) : Assignment := ⟨s.name,0,none⟩

def supply (r : Request) (ignored : List Edge) (xs : List Binding) : Request :=
  { r with options := { r.options with
    definitions := r.options.definitions ++ ignored.map dormant ++ xs.map Binding.assignment
    markers := r.options.markers ++ xs.map Binding.marker } }

inductive View where
  | ordinary
  | declared (programs : Job → List Program)
  | audit (b : ByteArray) (stripped : Bool)

def View.physical : View → Job → Job
  | .ordinary, j => Sharing.physical j (Sharing.aliases j)
  | .declared _, j | .audit .., j => j

def View.loadMap : View → Job → List Program
  | .declared programs, j => programs j
  | .audit b _, _ => loads b
  | .ordinary, j => Merge.loadMap j

/-- Use the packed section's actual span, including alignment gaps.
Reject split, renamed or mixed output sections. In particular no
unselected archive member may contribute to the covered interval. -/
def region (v : View) (j : Job) (s : Edge) : ResultOf Packing.OutputSection := do
  let [h] := (outputs (v.physical j)).filter (·.row.name == s.secName)
    | throw "section bounds require one matching output section"
  let ids := h.placed.pieces.map (·.part.block.id)
  need (ids.isPerm s.ids) "section bounds require all and only the named inputs"
  return h

def Edge.atBase (s : Edge) (h : Packing.OutputSection) (base : Nat) : Target :=
  let size := if s.stop then h.row.size else 0
  let pieces := h.placed.pieces.map fun p => (p.part.block.id,base + (p.addr-h.row.addr))
  ⟨base + size,pieces⟩

end LinkReference.SectionBounds
