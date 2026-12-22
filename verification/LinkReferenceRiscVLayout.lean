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

def loads (base : Backend) (j : Job) (rs : List Fixup) : Problem Fixup Job where
  options := GotRelax.alternatives
  run := fun chosen => do
    let (k,fields) ← (GotRelax.select j rs chosen).toOption
    let es := if base.mayRelax then fields.filterMap (candidate k fields base.mayUseGP) else []
    (widths base k fields).maximize (ordered es)
  score := score

def backend (base : Backend) : Backend :=
  {base with relocate := fun j rs =>
    match (loads base j rs).maximize (GotRelax.sites base j rs) with
    | some out => pure out
    | none => base.relocate j rs}

abbrev Winner := Option (Score × InputPlan)

def consider (best : Winner) (p : InputPlan) : Winner := Id.run do
  let .ok j := p.finish | return best
  let cost := score j
  if best.any (fun x => covers x.1 cost) then return best
  return some (cost,p)

/-- Compare in-place expansions and guarded islands with the same
placement and width objective. Do not stop at the first valid route. -/
def routes (p : InputPlan) : List Fixup → List Expand.Change → Winner → Winner
  | [], [], best => consider best (Returns.protect p p false)
  | [], cs, best => Id.run do
    let mut winner := best
    if let some q := Expand.mixed p cs then
      winner := consider winner (Returns.protect p q true)
    if let .ok q := Expand.Island.place p cs then
      winner := consider winner (Returns.protect p q true)
    if let some q := Expand.Interior.place p cs then
      winner := consider winner (Returns.protect p q true)
    return winner
  | r::rs, cs, best =>
    (Expand.choices p r).foldl (fun b o => routes p rs (add o cs) b) best

/-- Limit permutation to ordinary named data sections and separately
named functions ending in an explicit transfer. Keep unwind tables,
ordered records, arrays and script placement fixed. -/
def terminal (p : Part) (rs : List Fixup) :=
  (Stream.fold p rs 0 p.size false
    (fun _ r => some (Returns.terminal p r))
    (fun _ _ w => some (w == 0x8067 || w%65536 == 0x8082))).getD false

def independent (p : InputPlan) (a : Part) :=
  -- A function can also be reached from an adjacent predecessor.
  -- Never split a possible fallthrough or a raw cross-input jump.
  !(Arch.Flow.neighbours p.job).any (fun (x,y) =>
    y.part.block.id == a.block.id && Arch.Flow.adjacent x y && !terminal x.part p.rows) &&
    (Implicit.read a p.rows).any fun edges =>
      edges.all fun e => decide (0 ≤ e.target ∧ e.target < ↑a.size)

def movable (plan : InputPlan) (p : Part) : Bool :=
  p.size > 0 && !p.zeroFill && !Packing.isOrderedPart p &&
    ((partPermissions p == 4 && (LinkReserved.ascii ".rodata.").isPrefixOf p.name) ||
     (partPermissions p == 6 && (LinkReserved.ascii ".data.").isPrefixOf p.name) ||
     (partPermissions p == 5 && (LinkReserved.ascii ".text.").isPrefixOf p.name &&
      p.labels.any (fun s => s.kind == 2 && s.value == 0) && terminal p plan.rows && independent plan p))

def orders (p : InputPlan) (controls : List Fixup) (pool : List Part) :
    List Part → List Part → Winner → Winner
  | [], acc, best => Id.run do
    let j := p.job
    let .ok job := selectParts j.source.gc j.options .reference j.source.input acc.reverse j.absolute
      | return best
    return routes {p with job} controls [] best
  | a::more, acc, best =>
    if !movable p a then orders p controls pool more (a::acc) best
    else pool.foldl (fun b t =>
      if partPermissions t != partPermissions a then b
      else orders p controls (pool.filter (·.block.id != t.block.id)) more (t::acc) b) best

def prepare (p : InputPlan) (extend : Bool) : ResultOf InputPlan := do
  let p := {p with arch := backend p.arch}
  let cs := if extend then p.rows.filter (fun r => !(Expand.forms r).isEmpty) else []
  let best := routes p cs [] none
  if p.job.options.script.isNone then
    let pool := p.job.parts.filter (movable p)
    if pool.length > 1 then
      if let some (_,q) := orders p cs pool p.job.parts [] best then return q
  if let some (_,q) := best then return q
  if extend then Expand.prepare p else pure (Returns.protect p p false)

end LinkReference.RiscV.LayoutSearch
