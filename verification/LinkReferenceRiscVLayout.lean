import LinkReferenceRiscVRange
import LinkReferenceRiscVInterior

/-! Optional exhaustive search for small static links. Score actual file
extent after packing. An instruction saved before an alignment boundary
need not save any bytes on disk. Keep the original order on equal cost. -/
namespace LinkReference.RiscV.LayoutSearch
open Arch LinkObjects LinkPlan Relr.Elf RelaxSearch

/-- Page rounding can hide a saving on disk. Break those ties by the
actual file-backed bytes mapped by the loads, including internal holes. -/
def score (j : Job) : Score :=
  let mapped := ((regions j).map fun r => r.fileStop-r.file).sum
  (-(fileEnd j : Int),2^64-mapped)

def widths (base : Backend) (j : Job) (rs : List Fixup) : Problem Edit Job where
  options := Edit.alternatives
  run := fun es => (solve base.ialign j rs es).toOption.map Solution.output
  score := score
  possible :=
    let pads := padRows rs
    if decide (pads.Pairwise separate) then Window.possible (windows j rs) pads
    else fun _ _ => true

def loads (base : Backend) (j : Job) (rs : List Fixup) : Problem Fixup Job where
  options := GotRelax.alternatives
  run := fun chosen => do
    let (k,fields) ← (GotRelax.select j rs chosen).toOption
    let es := if base.mayRelax then candidates k fields base.mayUseGP else []
    (widths base k fields).maximize (ordered es)
  score := score

def backend (base : Backend) : Backend :=
  {base with relocate := fun j rs =>
    match (loads base j rs).maximize (GotRelax.sites base j rs) with
    | some out => pure out
    | none => base.relocate j rs}

/-- The score carried across orders always belongs to a checked
placement. The evidence is erased from the executable. -/
structure ScoredPlan where
  cost : Score
  plan : InputPlan
  checked : ∃ j, plan.finish = .ok j ∧ score j = cost

abbrev Winner := Option ScoredPlan

def consider (best : Winner) (p : InputPlan) : Winner :=
  match ok : p.finish with
  | .error _ => best
  | .ok j =>
    let cost := score j
    if best.any (fun x => covers x.cost cost) then best
    else some ⟨cost,p,j,ok,rfl⟩

/-- Section orders and branch expansions use the same finite search.
Keep just the current path and the best completed link. -/
def search {α σ : Type} (choices : σ → α → List σ) (visit : σ → Winner → Winner) :
    List α → σ → Winner → Winner
  | [], state, best => visit state best
  | a::rest, state, best =>
    (choices state a).foldl (fun b next => search choices visit rest next b) best

def stepRoute (p : InputPlan) (cs : List Expand.Change) (r : Fixup) :=
  (Expand.choices p r).map (fun o => add o cs)

def routes (p : InputPlan) (extend : Bool) (cs : List Expand.Change) : List InputPlan :=
  let checked := fun q changed =>
    Returns.protect p q changed ::
      ((Expand.Relay.place q).map (fun hops => Returns.protect p hops true)).toList
  if !extend then [Returns.protect p p false]
  else if cs.isEmpty then checked p false
  else
    [Expand.mixed p cs, (Expand.Island.place p cs).toOption, Expand.Interior.place p cs].flatMap
      (fun o => o.toList.flatMap fun q => checked q true)

def forOrder (p : InputPlan) (controls : List Fixup) : Winner → Winner :=
  search (stepRoute p)
    (fun cs best => (routes p (!controls.isEmpty) cs).foldl consider best) controls []

/-- Limit permutation to ordinary named data sections and separately
named functions ending in an explicit transfer. Keep unwind tables,
ordered records, arrays and script placement fixed. -/
def terminal (p : Part) (rs : List Fixup) :=
  (Stream.fold p rs 0 p.size false
    (fun _ r => some (Returns.terminal p r))
    (fun _ _ w => some (w == 0x8067 || w%65536 == 0x8082))).getD false

/-- A fixed input can still contain a raw jump to a movable one, or
an AUIPC addressing data. Without a relocation there is no operand
to retarget. Inspect every executable contribution before permuting. -/
def closed (p : InputPlan) :=
  p.job.parts.all fun a => partPermissions a != 5 ||
    (Implicit.read a p.rows).any fun edges =>
      edges.all fun e => decide (0 ≤ e.target ∧ e.target < ↑a.size)

abbrev Edges := List (Nat × Nat)

def fallthrough (p : InputPlan) : Edges :=
  (Arch.Flow.neighbours p.job).filterMap fun (x,y) =>
    if Arch.Flow.adjacent x y && !terminal x.part p.rows then
      some (x.part.block.id,y.part.block.id)
    else none

def preserves (j : Job) (edges : Edges) :=
  let pairs := Arch.Flow.neighbours j
  edges.all fun (a,b) => pairs.any fun (x,y) =>
    x.part.block.id == a && y.part.block.id == b && Arch.Flow.adjacent x y

def movable (plan : InputPlan) (edges : Edges) (p : Part) : Bool :=
  p.size > 0 && !p.zeroFill && !Packing.isOrderedPart p &&
    ((partPermissions p == 4 && (LinkReserved.ascii ".rodata.").isPrefixOf p.name) ||
     (partPermissions p == 6 && (LinkReserved.ascii ".data.").isPrefixOf p.name) ||
     (partPermissions p == 5 && (LinkReserved.ascii ".text.").isPrefixOf p.name &&
      p.labels.any (fun s => s.kind == 2 && s.value == 0) && terminal p plan.rows &&
      !edges.any (·.2 == p.block.id)))

structure Order where
  pool : List Part
  reversed : List Part := []

def stepOrder (p : InputPlan) (edges : Edges) (s : Order) (a : Part) : List Order :=
  if !movable p edges a then [{s with reversed := a :: s.reversed}]
  else s.pool.filterMap fun t =>
    if partPermissions t != partPermissions a then none
    else some ⟨s.pool.filter (·.block.id != t.block.id),t :: s.reversed⟩

def placed (p : InputPlan) (edges : Edges) (s : Order) : Option InputPlan := do
  let j := p.job
  let job ← (selectParts j.source.gc j.options .reference j.source.input s.reversed.reverse j.absolute).toOption
  guard (preserves job edges)
  return {p with job}

def initial (p : InputPlan) : Option Order := do
  guard (p.job.options.script.isNone && closed p)
  let pool := p.job.parts.filter (movable p (fallthrough p))
  guard (pool.length > 1)
  return {pool}

def controls (p : InputPlan) (extend : Bool) :=
  if extend then p.rows.filter (fun r => !(Expand.forms r).isEmpty) else []

def optimize (p : InputPlan) (cs : List Fixup) : Winner :=
  let first := forOrder p cs none
  match initial p with
  | none => first
  | some state =>
    let edges := fallthrough p
    search (stepOrder p edges) (fun s b =>
      match placed p edges s with
      | none => b
      | some q => forOrder q cs b) p.job.parts state first

def prepare (p : InputPlan) (extend : Bool) : ResultOf InputPlan :=
  let p := {p with arch := backend p.arch}
  match optimize p (controls p extend) with
  | some result => pure result.plan
  | none => if extend then Expand.prepare p else pure (Returns.protect p p false)

end LinkReference.RiscV.LayoutSearch
