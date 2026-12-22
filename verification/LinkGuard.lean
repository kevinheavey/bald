import LinkHistorySections
import LinkRetainedHistory

/-! Execute an untrusted native repair proposal against our own last
publication. A bad proposal is a miss, never a link error. The fallback
also starts from the last publication, including after a partial decode
or a successfully executed but stale store queue. -/
namespace LinkGuard
open LinkObjects LinkPlan LinkReference Relr.Elf
open LinkObjects.Observed (Kind Plan)
open LinkRetained (Memo)

abbrev State := LinkRetained.State

structure Edit where
  input : LinkRetained.Edit
  kind : Kind
  plan : Plan

inductive Writer where
  | native
  | sparse (why : String) (patch : LinkDelta.Patch)

structure Image where
  file : ByteArray
  cache : Memo
  writer : Writer

/-- Physical addresses are hints. Account for an intact live FDE
past a retired slot. Missing anchors or folded frames may cause a
fallback even for a correct native producer. -/
def locate (r : Request) (j : Job) (b : ByteArray) : ResultOf Layout := do
  if j.parts.any (·.block.unwind) then
    let objects := r.regular ++ (← r.members)
    let l ← LinkHistoryNative.Sections.locate j objects b false
    Unwind.audit objects j l b
    return l
  placements j b

def remember (s : State) (e : Edit) (j : Job) (l : Layout) : Memo :=
  ⟨LinkRetained.rows s j e.input.extra,j.parts.map (LinkRetained.remember l),l,false⟩

/-- A null hit can follow even a sparse fallback. The old placement
is just a hint and must pass the full check on the new request. -/
def hint (s : State) (e : Edit) (j : Job) (file : ByteArray) : ResultOf Layout :=
  if e.kind == .nullHit then pure s.cache.placement else locate e.input.request j file

/-- The producer can propose a full file only on an expansion route.
On a fast route we get only the predecessor and the recorded operations.
Check feasibility at the canonical addresses without emitting that image. -/
def attempt (s : State) (e : Edit) : ResultOf Image := do
  let j ← prepare e.input.request
  need (LinkRetained.possible j) "unrepresentable canonical layout"
  let file ← e.plan.apply s.file e.kind
  let l ← hint s e j file
  need (verifyAt j l file) "invalid native layout or contents"
  return ⟨file,remember s e j l,.native⟩

def sparse {s : State} (why : String) (u : LinkDelta.Update s) : Image :=
  ⟨u.file,u.cache,.sparse why u.patch⟩

def repair (s : State) (e : Edit) : ResultOf Image :=
  match attempt s e with
  | .ok u => .ok u
  | .error why => (LinkRetained.repair s e.input).map (sparse why)

def advance (s : State) : ResultOf Image → State
  | .ok u => ⟨some u.file,u.cache⟩
  | .error _ => s

def run : State → List Edit → List (ResultOf Image) × State
  | s, [] => ([],s)
  | s, e::es =>
    let a := repair s e
    let rest := run (advance s a) es
    (a::rest.1,rest.2)

end LinkGuard
