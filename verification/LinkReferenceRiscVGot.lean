import LinkReferenceGotReach
import LinkReferenceRiscVOptimize

/-! RV64 GOT load relaxation. A full pair keeps its anchor and swaps
LD for ADDI. An absolute address can also use the existing x0 group
relaxation. Both RELAX hints are required even for a same-size edit. -/
namespace LinkReference.RiscV.GotRelax
open Arch LinkObjects LinkResolve LinkPlan RelaxSearch Relr.Elf

private def eligible (j : Job) (hi : Fixup) :=
  match hi.winner j with
  | none => hi.operand.any Ref.weak
  | some d =>
    if j.absoluteIds.contains d.sectionId then
      (baseChoice false j (layout j) (hi.destination j)).isSome
    else j.parts.any (·.block.id == d.sectionId)

/-- A single matched load must consume and overwrite the AUIPC result.
Do not change an independently addressable load or a shared anchor. -/
def pair (j : Job) (rs : List Fixup) (r : Fixup) : Option Fixup := do
  guard (r.relax && (r.code == 20 || r.code == 24))
  let off := if r.code == 20 then r.offset else r.offset-4
  let hi ← rs.find? (fun h => h.owner == r.owner && h.offset == off && h.code == 20)
  guard (hi.relax && hi.addend == 0 && hi.width == 4 && hi.original%128 == 0x17)
  let rd := hi.original/128%32
  guard (rd != 0 && rd != 3)
  let [lo] := anchoredRows j rs hi | none
  guard (lo.owner == hi.owner && lo.offset == off+4 && lo.code == 24 && lo.relax &&
    lo.addend == 0 && lo.width == 4 && lo.original%1048576 == 0x3003 + rd*32896)
  guard (r.offset == off || r.offset == lo.offset)
  guard (j.parts.any fun p => p.block.id == hi.owner && partPermissions p == 5)
  guard (!alternateEntry j rs lo.owner lo.offset && !pinned j rs hi && !pinned j rs lo)
  guard (!Implicit.targeted j rs lo.owner lo.offset (lo.offset+4))
  guard (eligible j hi)
  return hi

def convert (j : Job) (rs : List Fixup) (use : Fixup → Bool) (audit : Bool) (r : Fixup) : Fixup := Id.run do
  if r.code != 20 && r.code != 24 then return r
  let some hi := pair j rs r | return r
  if !use hi then return r
  let relax := r.relax && (audit || !ordinaryAddress j hi)
  if r.code == 20 then return {r with code := 23, relax}
  return {r with relax, original := 0x13 + hi.original/128%32*32896}

def rows (j : Job) (rs : List Fixup) (use : Fixup → Bool) (audit := false) :=
  if rs.any (·.code == 20) then rs.map (convert j rs use audit) else rs

def outsideTable (j : Job) :=
  ((j.parts.filter (·.block.id != Got.owner j)).map Part.size).sum

def chosenAt (xs : List Fixup) (hi : Fixup) :=
  xs.any fun r => r.owner == hi.owner && r.offset == hi.offset

/-- Count slots, not users. An unconverted load or GOT32_PCREL
operand keeps its original key live. Ignore the table header. -/
def retainedBytes (j : Job) (rs : List Fixup) (use : Fixup → Bool) :=
  let entries := (j.parts.filter (·.block.id == Got.owner j)).flatMap (·.block.sites)
  let keys := (rs.filter fun r => r.code == 41 || (r.code == 20 && !use r)).filterMap Fixup.key
  8 * (entries.filter fun s => s.key.any (keys.contains ·)).length

/-- A direct pair may share a symbol with an indirect pair or a
GOT32_PCREL word. Keep a slot while any such user remains. -/
def direct (j : Job) (rs : List Fixup) (use : Fixup → Bool) : ResultOf (Job × List Fixup) := do
  if !rs.any (·.code == 20) then return (j,rs)
  let changed := rows j rs use
  let keys ← (changed.filter fun r => r.code == 20 || r.code == 41).mapM Fixup.gotKey
  let next ← Got.rebuild j keys false
  need (outsideTable j + retainedBytes j rs use ≤ footprint next)
    "GOT rebuild lost live input bytes or required slots"
  return (next,changed)

/-- Each matched pair can independently retain its load. Relocation
table order does not decide between layouts with the same score. -/
def sites (base : Backend) (j : Job) (rs : List Fixup) : List Fixup :=
  if base.mayRelax then
    let pairs := rs.filter (fun r => r.code == 20 && (pair j rs r).isSome)
    (GotReach.filter true j rs pairs).mergeSort fun a b =>
      a.owner < b.owner || (a.owner == b.owner && a.offset ≤ b.offset)
  else []

def alternatives (hi : Fixup) : List (Option Fixup) := [some hi,none]

def select (j : Job) (rs chosen : List Fixup) : ResultOf (Job × List Fixup) :=
  if chosen.isEmpty then .ok (j,rs)
  else direct j rs (chosenAt chosen)

def attempt (base : Backend) (j : Job) (rs chosen : List Fixup) : ResultOf Job := do
  let (selected,changed) ← select j rs chosen
  base.relocate selected changed

/-- Optimistically remove every padding byte and shorten each
instruction as far as its opcode and registers permit. -/
def capacity (r : Fixup) :=
  maxEdit r + if r.code == 43 then r.width else 0

/-- Each row has either its original form or its all-direct form,
independently of which other loads change. Use the larger capacity
per row when bounding all subsets of a group of bypasses. -/
def allowance (j : Job) (rs : List Fixup) (r : Fixup) :=
  max (capacity r) (capacity (convert j rs (fun _ => true) false r))

/-- A search branch can only convert loads among the already
chosen and still undecided sites. Reserve every slot required even
if it converts all of them. Use the original size if no rebuild
takes place. -/
def beforeEdits (j : Job) (rs available : List Fixup) :=
  min (footprint j) (outsideTable j + retainedBytes j rs (chosenAt available))

/-- Include the space for any remaining GOT entries. Prefer more direct
loads at equal size, even if a shared slot cannot be removed. -/
def loads (base : Backend) (j : Job) (rs : List Fixup) : Problem Fixup (List Fixup × Job) :=
  -- The per-row allowances require pair and entry checks. Compute
  -- them once for the whole search, outside the per-branch limit.
  let savings := (rs.map (allowance j rs)).sum
  { options := alternatives
    run := fun chosen => (attempt base j rs chosen).toOption.map (chosen,·)
    score := fun result => (-(footprint result.2 : Int), result.1.length)
    limit := fun remaining acc =>
      let floor := beforeEdits j rs (remaining ++ acc) - savings
      some (-(floor : Int), remaining.length + acc.length) }

def best (base : Backend) (j : Job) (rs : List Fixup) : ResultOf Job :=
  match (loads base j rs).maximize (sites base j rs) with
  | some (_,out) => .ok out
  | none => .error (match base.relocate j rs with
    | .error reason => reason
    | .ok _ => "no feasible RISC-V GOT layout")

def wrap (base : Backend) : Backend := {base with relocate := best base}

end LinkReference.RiscV.GotRelax
