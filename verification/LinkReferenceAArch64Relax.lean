import LinkReferenceAArch64

/-! Static AArch64 pair relaxation. Replace an eligible ADRP/LDR of a
GOT entry by ADRP/ADD to the symbol, then try NOP/ADR for a nearby pair.
The ADR is located at the second instruction's address. -/
namespace LinkReference.AArch64.Relax
open Arch LinkObjects LinkPlan LinkResolve Relr.Elf

def interior (j : Job) (rs : List Fixup) (hi : Fixup) : Bool :=
  let here := hi.offset + 4
  (j.start.sectionId == hi.owner && j.start.value == here) ||
  (j.parts.any fun p => p.block.id == hi.owner && p.labels.any (·.value == here)) ||
  (rs.flatMap Fixup.terms).any fun t => (t.winner j).any fun d =>
    d.sectionId == hi.owner && (d.value : Int) + t.addend == ↑here

/-- Both rows must agree on the full expression, and all three
register fields must name the same X register. Keep independent
page users and pairs with a separately addressable second word. -/
def high (j : Job) (rs : List Fixup) (got : Bool) (r : Fixup) : Option Fixup := do
  let upper := if got then 311 else 275
  let lower := if got then 312 else 277
  guard (r.code == upper || r.code == lower)
  let off := if r.code == upper then r.offset else r.offset-4
  let hi ← rs.find? (fun x => x.owner == r.owner && x.offset == off && x.code == upper)
  let lo ← rs.find? (fun x => x.owner == r.owner && x.offset == off+4 && x.code == lower)
  guard (hi.key == lo.key && hi.addend == lo.addend && (hi.winner j).isSome)
  let rd := hi.original%32
  guard (rd != 31 && hi.original &&& 0x9f000000 == 0x90000000)
  let op := if got then 0xf9400000 else 0x91000000
  guard (lo.original &&& 0xffc003ff == op + rd*33)
  guard (j.parts.any fun p => p.block.id == r.owner && partPermissions p == 5)
  guard (!interior j rs hi)
  return hi

def convert (j : Job) (rs : List Fixup) (use : Fixup → Bool) (r : Fixup) : Fixup := Id.run do
  if r.code != 311 && r.code != 312 then return r
  let some hi := high j rs true r | return r
  if !use hi then return r
  if r.code == 311 then return {r with code := 275}
  return {r with code := 277, original := 0x91000000 + r.original%1024}

/-- Only uses that remain indirect need a slot. Re-run selection with
the new retained GOT and the original dependency markers. -/
def direct (j : Job) (rs : List Fixup) (use : Fixup → Bool) : ResultOf (Job × List Fixup) := do
  if !rs.any (·.code == 311) then return (j,rs)
  let rows := rs.map (convert j rs use)
  let keys ← (rows.filter fun r => usesGot r.code).mapM Fixup.gotKey
  let parts := j.parts.filter fun p => p.block.id != Got.owner j
  let kept := if keys.isEmpty then parts else parts ++ [Got.part j keys.eraseDups]
  let next ← selectParts j.source.gc j.options .reference j.source.input kept j.absolute
  return (next,rows)

def compact (j : Job) (rs : List Fixup) (l : Layout) (use : Fixup → Bool) (r : Fixup) :
    Option (Fixup × Nat) := do
  let hi ← high j rs false r
  guard (use hi)
  let pc := hi.place j l
  let dest := hi.destination j l
  guard (pc % 4 == 0 && decide (0 ≤ dest ∧ dest < 2^64))
  let inst ← (adr (hi.original % 32) (dest - ↑(pc+4))).toOption
  return (hi,inst)

def pairWords (hi : Fixup) (inst : Nat) :=
  [word hi.owner hi.offset 0xd503201f, word hi.owner (hi.offset+4) inst]

def encodeAt (j : Job) (rs : List Fixup) (l : Layout) (vs : List Veneer)
    (use : Fixup → Bool) (r : Fixup) : ResultOf (List Site) := do
  if r.code != 275 && r.code != 277 then return ← encode j vs r l
  if let some (hi,inst) := compact j rs l use r then
    if r.code == 275 then return pairWords hi inst
    return []
  encode j vs r l

def allPairs (_ : Fixup) := true

def attempt (initial : Job) (rs : List Fixup) : ResultOf Job := do
  let (j,rows) ← direct initial rs allPairs
  checkBranches j rows
  let (placed,vs) ← settle rows j [] (rows.length+1)
  let out ← materialize placed rows (encodeAt placed rows (layout placed) vs allPairs)
  need (decide (Supported out)) "unsupported relaxed placement"
  return out

/-- A direct reference may exceed ADRP range, or removing the GOT can
change a requested script layout. Keep the original indirect plan if the
optimized plan cannot be represented. -/
def backend : Backend := {AArch64.backend with
  mayRelax := true
  relocate := fun j rs => match attempt j rs with
    | .ok out => .ok out
    | .error _ => AArch64.backend.relocate j rs}

end LinkReference.AArch64.Relax
