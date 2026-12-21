import LinkReferenceRiscVBase

/-! Relayout for variable-width relaxation and mandatory ALIGN padding.
Every edit is expressed in the original section's coordinates. -/
namespace LinkReference.RiscV
open Arch LinkObjects LinkResolve LinkPlan Relr.Elf

def unresolvedWeak (j : Job) (r : Fixup) : Bool :=
  r.operand.any Ref.weak && (r.winner j).isNone

/-- For control transfers only, use P as the base of an unresolved
weak reference. Address-taking references still use S = 0. -/
def branchTarget (j : Job) (r : Fixup) (l : Layout := layout j) : Int :=
  if unresolvedWeak j r then ↑(r.place j l) + r.addend else r.destination j l

structure Edit where
  site : Fixup
  kept : Nat
  lows : List Nat := []
  useGP : Bool := false

def Edit.saving (e : Edit) := e.site.width - e.kept

def saving (edits : List Edit) := (edits.map Edit.saving).sum

def before (owner x : Nat) (e : Edit) :=
  e.site.owner == owner && e.site.offset + e.site.width ≤ x

def shift (edits : List Edit) (owner x : Nat) :=
  x - saving (edits.filter (before owner x))

def boundary (width : Nat) := 2^(Nat.log2 width + 1)

/-- Validate the padding as complete NOPs. Consume the input bytes
before building the edit list so no malformed prefix can disappear. -/
def alignmentWidth (a : Int) (b : ByteArray) (start room : Nat) : ResultOf Nat := do
  -- LLVM can reserve k-2 bytes even for an input without RVC.
  -- The output below still respects the input's IALIGN.
  let n := a.toNat
  let k := boundary n
  need (0 < n && n ≤ room && (n+4 == k || n+2 == k)) "invalid ALIGN reservation"
  let mut off := 0
  for _ in [:n/2] do
    if off == n then break
    if number b (start+off) 2 == 1 then off := off + 2
    else
      need (off+4 ≤ n && number b (start+off) 4 == 0x13) "expected ALIGN NOP padding"
      off := off + 4
  return n

/-- A symbol, its extent or an address into the middle of a replaced
instruction prevents shortening. A section-relative operand tracks
its original byte. An ordinary symbol retains its literal addend. -/
def pinned (j : Job) (rs : List Fixup) (r : Fixup) : Bool :=
  let inside := fun x => decide (r.offset < x ∧ x < r.offset+r.width)
  j.source.input.regular.any (fun o => o.defs.any fun d =>
    d.sectionId == r.owner && (inside d.value || inside (d.value+d.size))) ||
  (rs.flatMap Fixup.terms).any fun t =>
    t.code != 41 && t.addend != 0 && (t.winner j).any fun d =>
      let x := (d.value : Int) + t.addend
      d.sectionId == r.owner && (inside x.toNat ||
        (d.kind != 3 && decide (min (d.value : Int) x < ↑(r.offset+r.width) ∧
          ↑r.offset < max (d.value : Int) x)))

def compressible (r : Fixup) :=
  let rd := r.original / 128 % 32
  r.code == 26 && r.flags % 2 == 1 && rd != 0 && rd != 2

/-- Only a low of a deletable PC-relative group with an absolute
target can become C.LI. Recheck the group at the final placement. -/
def immediateLow (j : Job) (rs : List Fixup) (r : Fixup) : Bool := Id.run do
  if r.flags % 2 != 1 || r.original &&& 0x707f != 0x13 || r.original / 128 % 32 == 0 then
    return false
  let some hi := rs.find? (fun h => h.code == 23 && anchored j h r) | return false
  if !(hi.winner j).all (fun d => j.absoluteIds.contains d.sectionId) then return false
  return fitsLi (LinkLayout.signed64 (hi.destination j)) &&
    (consumers j rs hi).any (·.contains r.offset)

private def propose (j : Job) (rs : List Fixup) (gp : Bool) (r : Fixup) : Option Edit := do
  guard r.relax
  guard (j.parts.any fun p => p.block.id == r.owner && partPermissions p == 5)
  guard (!pinned j rs r)
  if let some lows := consumers j rs r then
    return ⟨r,0,lows,gp⟩
  let c := r.flags % 2 == 1
  let size ← match r.code with
    | 18 | 19 => some (if c && r.original / 2^39 % 32 == 0 then 2 else 4)
    | 17 => if c && r.original / 128 % 32 == 0 then some 2 else none
    | 24 => if immediateLow j rs r then some 2 else none
    | 26 => if compressible r then some 2 else none
    | _ => none
  return {site := r, kept := size}

/-- Only shortening edits enter the optional worklist. -/
def candidate (j : Job) (rs : List Fixup) (gp : Bool) (r : Fixup) : Option Edit :=
  (propose j rs gp r).filter fun e => 0 < e.saving

def needed (address align : Nat) := (align - address % align) % align

inductive Padding where
  | ready (edits : List Edit)
  | blocked (site : Fixup) (reason : String)

/-- Process padding in offset order. Each contribution begins at a
multiple of its largest requested alignment, so earlier padding and
instruction sizes in that contribution determine this reservation. -/
def scanPadding (j : Job) (rs : List Fixup) (choices : List Edit) : ResultOf Padding := do
  let rows := (rs.filter (·.code == 43)).mergeSort fun a b => a.offset ≤ b.offset
  let mut edits := choices
  for r in rows do
    let k := boundary r.width
    let some p := j.parts.find? (·.block.id == r.owner) | throw "missing ALIGN section"
    need (r.operand.isNone && partPermissions p == 5 && max 1 p.alignment % k == 0)
      "invalid ALIGN section or symbol"
    let off := shift edits r.owner r.offset
    let keep := needed off k
    let unit := if r.flags % 2 == 1 then 2 else 4
    if keep > r.width || keep % unit != 0 then return .blocked r "insufficient ALIGN padding"
    if keep != r.width && pinned j rs r then return .blocked r "label inside ALIGN padding"
    edits := {site := r, kept := keep} :: edits
  return .ready edits

/-- An audit must keep the widths it observed in the candidate. -/
def padding (j : Job) (rs : List Fixup) (choices : List Edit) : ResultOf (List Edit) := do
  match ← scanPadding j rs choices with
  | .ready edits => return edits
  | .blocked _ reason => throw reason

def nops (r : Fixup) (pc : Nat) : ResultOf (List Site) := do
  need ((pc + r.width) % boundary r.addend.toNat == 0) "misplaced ALIGN padding"
  let words := (List.range (r.width/4)).map fun i => word r.owner (r.offset+i*4) 0x13
  if r.width % 4 == 0 then return words
  return words ++ half r.owner (r.offset+r.width-2) 1

def moveTerm (j : Job) (edits : List Edit) (t : Term) : Term := Id.run do
  -- GOT32_PCREL addends are offsets from a slot, never from input code.
  if t.code == 41 then return t
  let some d := t.winner j | return t
  let x := (d.value : Int) + t.addend
  if d.kind != 3 || x < 0 then return t
  let move := shift edits d.sectionId
  return {t with addend := (move x.toNat : Int) - move d.value}

def moveFixup (j : Job) (edits : List Edit) (r : Fixup) : Fixup :=
  let choice := edits.find? fun e => e.site.owner == r.owner && e.site.offset == r.offset
  let term := moveTerm j edits ⟨r.code,r.operand,r.addend⟩
  let parent := edits.find? fun e => e.kept == 0 && e.site.owner == r.owner &&
    e.lows.contains r.offset
  let relativeTo := parent.map fun e =>
    (moveTerm j edits ⟨e.site.code,e.site.operand,e.site.addend⟩, e.useGP)
  {r with
    relativeTo, offset := shift edits r.owner r.offset, width := (choice.map Edit.kept).getD r.width,
    addend := term.addend, more := r.more.map (moveTerm j edits), relax := choice.isSome}

def resize (edits : List Edit) (j : Job) : ResultOf Job := do
  let move := shift edits
  let size := fun id v n => move id (v+n) - move id v
  let update := fun (o : Object) =>
    {o with defs := o.defs.map fun d =>
      {d with value := move d.sectionId d.value, size := size d.sectionId d.value d.size}}
  let input := {j.source.input with regular := j.source.input.regular.map update}
  let parts := j.parts.map fun p =>
    let id := p.block.id
    let sites := p.block.sites.map fun s =>
      let off := move id s.offset
      -- The compacted .eh_frame carries PC fields even after code GC.
      -- A section-symbol addend must follow edits before the function.
      if isUnwind p.name && s.key.isSome then
        let term := moveTerm j edits ⟨57,s.key.map (fun k => ⟨k,false⟩),s.addend⟩
        {s with offset := off, addend := term.addend}
      else {s with offset := off}
    let labels := p.labels.map fun s => {s with value := move id s.value, size := size id s.value s.size}
    {p with size := move id p.size, labels, block.object := update p.block.object, block.sites := sites}
  selectParts j.source.gc j.options .reference input parts j.absolute

/-- Keep an unchanged edit intact. Once the high instruction reappears,
its low users no longer need to be rebased. A full-width instruction
requires no edit. -/
def Edit.widenTo (e : Edit) (n : Nat) : Option Edit :=
  if e.kept == n then some e
  else if e.kept < n && n < e.site.width then some {e with kept := n, lows := []}
  else none

/-- A four-byte NOP reservation can be too small after a two-byte
shortening. Restore the latest earlier edit with a halfword change
in this contribution first. A C.J tail call can still use JAL. -/
def recoveryOffset (site : Fixup) (choices : List Edit) : Option Nat :=
  let earlier := choices.filter (before site.owner site.offset)
  let odd := earlier.filter (fun e => e.saving % 4 != 0)
  let group := if odd.isEmpty then earlier else odd
  (group.map (·.site.offset)).max?

def recoverPadding (site : Fixup) (choices : List Edit) : List Edit :=
  let atOff := recoveryOffset site choices
  choices.filterMap fun e =>
    if e.site.owner != site.owner || some e.site.offset != atOff then some e
    else if e.kept < 4 then e.widenTo 4 else none

/-- Widths can only increase. A tail call can widen twice, from C.J
to JAL and finally back to its original AUIPC/JALR pair. -/
def widen (j placed : Job) (edits : List Edit) (e : Edit) : Option Edit := do
  let r := moveFixup j edits e.site
  if r.code == 24 then
    guard (r.relativeTo.any fun (t,_) => fitsLi (LinkLayout.signed64 (t.destination placed)))
    return e
  if r.code == 26 || r.code == 23 then
    let dest := r.destination placed
    if e.kept == 0 && (baseChoice e.useGP placed (layout placed) dest).isSome then return e
    guard (compressible r && canLui (LinkLayout.signed64 dest))
    return ← e.widenTo 2
  let delta := branchTarget placed r - r.place placed
  if e.kept == 2 && near delta then return e
  guard (e.site.width == 8 && reachable delta)
  e.widenTo 4

end LinkReference.RiscV
