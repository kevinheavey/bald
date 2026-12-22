import LinkReferenceRiscVIsland
import LinkReferenceRiscVReturn
import LinkReferenceArchDecode

/-! Try valid encodings for fixed RV64 controls without changing the
default ABI. Rebuild from input coordinates after each choice. Never
change an implicit PC-relative distance by inserting bytes across it. -/
namespace LinkReference.RiscV.Expand
open Arch LinkObjects LinkPlan Relr.Elf

def displacement (word : Nat) : Option Int := do
  if word % 128 == 0x63 then return branchDelta word
  if word % 128 == 0x6f then return jalDelta word
  guard (word % 4 == 1)
  let half := word % 65536
  if half / 8192 == 5 then return cjDelta half
  if half / 8192 ≥ 6 then return cbDelta half
  none

def unchanged (move : Nat → Nat) (size offset : Nat) (delta : Int) :=
  let dest := (offset : Int) + delta
  decide (0 ≤ dest ∧ dest ≤ ↑size ∧ ↑(move dest.toNat) = ↑(move offset) + delta)

/-- Control words without a RELA record have no symbol to rebase.
Inspect the ordinary instruction stream, skipping every relocated
field. An unpaired AUIPC may address either side of an insertion. -/
def safe (rs : List Fixup) (cs : List Change) (p : Part) : Bool := Id.run do
  let id := p.block.id
  if !cs.any (fun c => c.site.owner == id && c.site.offset+c.site.width < p.size) then return true
  let mut bytes := Array.replicate p.size (0 : UInt8)
  for s in p.block.sites do
    if s.offset ≥ p.size || s.kind != .literal then return false
    bytes := bytes.set! s.offset s.addend.toNat.toUInt8
  let b := ByteArray.mk bytes
  let move := shiftBy cs id
  let rows := (rs.filter (·.owner == id)).mergeSort (fun a b => a.offset ≤ b.offset)
  let mut pending := rows
  let mut off := 0
  for _ in [:p.size] do
    if off + 2 > p.size then break
    if let r :: rest := pending then
      if r.offset < off then return false
      if r.offset == off then
        off := off + r.width
        pending := rest
        continue
    let w := number b off (min 4 (p.size-off))
    if w % 128 == 0x17 || w % 32 == 31 then return false
    if let some delta := displacement w then
      if !unchanged move p.size off delta then return false
    off := off + (if w % 4 == 3 then 4 else 2)
  return pending.isEmpty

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

/-- Only a successful complete layout can end the search. A second
branch can become distant when the first one grows. Try the originally
out-of-range rows last so their alternatives are revisited first. -/
def tryForms (p : InputPlan) : List Fixup → List Change → Option InputPlan
  | [], cs => do
    guard (!cs.isEmpty)
    if let some inner := mixed p cs then
      let q := Returns.protect p inner true
      if q.finish.isOk then return q
    let islands ← (Island.place p cs).toOption
    let q := Returns.protect p islands true
    guard q.finish.isOk
    return q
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
