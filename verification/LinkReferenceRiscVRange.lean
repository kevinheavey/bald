import LinkReferenceRiscVInterior
import LinkReferenceRiscVRelay
import LinkReferenceRiscVReturn
import LinkReferenceArchDecode

/-! Try valid encodings for fixed RV64 controls without changing the
default ABI. Rebuild from input coordinates after each choice. Never
change an implicit PC-relative distance by inserting bytes across it. -/
namespace LinkReference.RiscV.Expand
open Arch LinkObjects LinkPlan Relr.Elf

/-- Control words without a RELA record have no symbol to rebase.
Inspect the ordinary instruction stream, skipping every relocated
field. An unpaired AUIPC may address either side of an insertion. -/
def safe (rs : List Fixup) (cs : List Change) (p : Part) : Bool := Id.run do
  let id := p.block.id
  if !cs.any (fun c => c.site.owner == id && c.site.offset+c.site.width < p.size) then return true
  let move := shiftBy cs id
  return Stream.all p rs 0 (fun _ => true) fun off w =>
    w % 128 != 0x17 && match displacement w with
    | none => true
    | some delta => unchanged move p.size off delta

def forms (r : Fixup) : List Form :=
  match r.code with
  | 44 => [.branch,.jump,.pair,.absolute]
  | 45 | 16 => [.jump,.pair,.absolute]
  | 17 => [.pair,.absolute]
  | 18 | 19 => [.absolute]
  | _ => []

def original (p : InputPlan) (r : Fixup) :=
  if callable r then (call p.arch.ialign p.job r).isOk
  else (control p.arch.ialign p.job r).isOk

def choices (p : InputPlan) (r : Fixup) : List (Option Change) :=
  let extra := (forms r).filterMap (fun f => (change p r f).toOption)
  if original p r then none :: extra.map some
  else
    -- Try the shortest form that reaches at the current placement.
    -- Other forms remain available if the new layout moves a boundary.
    let (first,rest) := extra.partition fun c =>
      let t := {c.transfer with offset := r.offset + c.lead}
      (encode p.arch.ialign p.job p.rows t).isOk
    first.map some ++ rest.map some ++ [none]

/-- A literal FDE range cannot follow a growing instruction. Keep that
site in place even when its original relocation carried no RELAX hint. -/
def movable (p : InputPlan) (c : Change) :=
  c.site.width != 0 && !p.frames.any (Frame.fixed · c.site)

def inlineRows (p : InputPlan) (cs : List Change) :=
  let free := cs.filter (movable p)
  let parts := (p.job.parts.filter (safe p.rows free)).map (·.block.id)
  free.filter fun c => parts.contains c.site.owner

/-- Redirect protected sites through islands. Other instructions can
still grow, even in the same section. Move the island requests into the
coordinates produced by the inline edits, including symbol addends. -/
def mixed (p : InputPlan) (cs : List Change) : Option InputPlan := do
  let grow := inlineRows p cs
  guard (!grow.isEmpty)
  let q ← (place p grow).toOption
  let mut pending := []
  for c in cs do
    if grow.any (fun g => g.site.owner == c.site.owner && g.site.offset == c.site.offset) then
      continue
    let (site,_) ← (route p.job grow c.site).toOption
    pending := {c with site} :: pending
  if pending.isEmpty then return q
  (Island.place q pending.reverse).toOption

def checkedRoute (p q : InputPlan) : Option InputPlan := do
  let direct := Returns.protect p q true
  if direct.finish.isOk then return direct
  let hops ← Relay.place q
  let out := Returns.protect p hops true
  guard out.finish.isOk
  return out

/-- Only a successful complete layout can end the search. A second
branch can become distant when the first one grows. Try the originally
out-of-range rows last so their alternatives are revisited first. -/
def tryForms (p : InputPlan) : List Fixup → List Change → Option InputPlan
  | [], cs => do
    if cs.isEmpty then return ← checkedRoute p p
    let edgeFirst := Island.cheaper p cs
    if edgeFirst then
      if let .ok outer := Island.place p cs then
        if let some q := checkedRoute p outer then return q
    if let some inner := mixed p cs then
      if let some q := checkedRoute p inner then return q
    if !edgeFirst then
      if let .ok outer := Island.place p cs then
        if let some q := checkedRoute p outer then return q
    checkedRoute p (← Interior.place p cs)
  | r :: rest, cs =>
    (choices p r).findSome? fun o => tryForms p rest (match o with
      | some c => c :: cs
      | none => cs)

def prepare (p : InputPlan) : ResultOf InputPlan := do
  let controls := p.rows.filter fun r => !(forms r).isEmpty
  if controls.isEmpty then return p
  let .error reason := p.finish | return Returns.protect p p false
  let (nearby,distant) := controls.partition (original p)
  -- Leave unrelated failures to the usual encoder. In particular a
  -- trial script can still have provisional symbol and section sizes.
  if distant.isEmpty && !["unaligned or distant BRANCH","unaligned or distant JAL",
      "unaligned or distant RVC_JUMP","unaligned or distant RVC_BRANCH",
      "AUIPC out of range"].contains reason then return p
  return (tryForms p (nearby ++ distant) []).getD p

end LinkReference.RiscV.Expand
