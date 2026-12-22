import LinkReferenceRiscVFlow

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

/-- Check the actual final assignment, including mandatory ALIGN
and widths recovered from an independently linked executable. -/
def Implicit.stable (bs : List Bounds) (es : List Edit) :=
  (es.all fun e => e.kept == e.site.width || !blocked bs e.site) &&
  bs.all fun b => shift es b.owner b.size == b.size ||
    b.edges.any fun xs => xs.all fun e =>
      Expand.unchanged (shift es b.owner) b.size e.start e.delta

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

/-- Smallest width allowed by the relocation and register fields
alone. Reaching this width can still require a compatible group of
consumers, placement, or a particular value of the target. -/
def minimumWidth (r : Fixup) :=
  let c := r.flags % 2 == 1
  match r.code with
  | 18 | 19 => if c && r.original / 2^39 % 32 == 0 then 2 else 4
  | 17 => if c && r.original / 128 % 32 == 0 then 2 else r.width
  | 24 => if c then 2 else r.width
  | 23 | 26 => 0
  | _ => r.width

/-- Both bounds are inclusive. The negative endpoint of each signed
range is encodable, the positive endpoint is excluded. -/
def widthFloor (lo hi : Int) : Nat :=
  if lo ≥ 1048576 || hi < -1048576 then 8
  else if lo ≥ 2048 || hi < -2048 then 4
  else 0

def room (rs : List Fixup) (id : Nat) : Nat :=
  ((rs.filter fun r => r.owner == id && (r.relax || r.code == 43)).map Fixup.width).sum

structure Limits where
  raw : List Implicit.Bounds
  early : Layout
  late : Layout

def jumpHint (r : Fixup) :=
  r.relax && (r.code == 17 || r.code == 18 || r.code == 19)

/-- Use the script evaluator's own constant folding. Expressions that
still read a symbol, a section size or the location counter cannot
supply a fixed address. -/
def constantValue (t : Relr.Dynamic.Script.Tree) : Option Nat :=
  match Relr.Dynamic.Script.fold false t with
  | some (.atom s) => Relr.Dynamic.Script.literal false s
  | _ => none

/-- A script with only constant addresses, constant assignments and
plain selectors cannot invert the order of two size estimates.
Leave expressions such as SIZEOF and assignments within a section
to the full encoder. A failed script plan would fall back to ordinary
packing, so require both endpoint layouts to satisfy the script. -/
def boundedPlacement (early late : Job) : Bool := Id.run do
  let some src := late.options.script | return true
  let some cs := Relr.Dynamic.Script.script src | return false
  let fixed := fun t => (constantValue t).isSome
  return cs.all (fun c =>
    c.banks.isEmpty && c.bank.isNone && c.load.isNone && c.loadBank.isNone &&
    c.address.all fixed && c.assignment.all fixed && c.minimum.all fixed &&
    c.body.all (fun a => match a with
      | .select _ => true
      | _ => false)) && decide (ScriptFit early ∧ ScriptFit late)

/-- For a fixed set of GOT bypasses, ordinary packing only adds sizes
and rounds up to fixed alignments. Group order and load boundaries
depend on permissions, names and alignment, never on edited sizes.
Packing after removing even the mandatory bytes of all hinted fields
gives a lower bound on each base. A constant script assignment
resets both cursors to the same address. -/
def placementBounds (j : Job) (rs : List Fixup) : Option (Layout × Layout) := do
  let early := {j with parts := j.parts.map fun p =>
    {p with size := p.size - room rs p.block.id}}
  guard (boundedPlacement early j)
  return (layout early,layout j)

def limits (j : Job) (rs : List Fixup) : Limits := Id.run do
  let raw := Implicit.bounds j rs
  if !rs.any jumpHint then return ⟨raw,[],[]⟩
  let some (early,late) := placementBounds j rs | return ⟨raw,[],[]⟩
  return ⟨raw,early,late⟩

def transferFloor (j : Job) (rs : List Fixup) (lim : Limits) (r : Fixup) : Nat := Id.run do
  if !jumpHint r then return 0
  let some d := r.winner j | return 0
  let delta := (↑d.value : Int) + r.addend - ↑r.offset
  let src := room rs r.owner
  -- Within an input the base cancels, even for a scripted placement.
  if d.sectionId == r.owner then return widthFloor (delta - src) (delta + src)
  if lim.early.isEmpty || !(j.absoluteIds.contains d.sectionId ||
      j.parts.any (·.block.id == d.sectionId)) then return 0
  let dst := room rs d.sectionId
  -- A section-relative addend names a moving coordinate. A regular
  -- symbol retains its numeric addend. Both move by at most dst.
  let lo := delta + (atId lim.early d.sectionId).address - dst - (atId lim.late r.owner).address
  let hi := delta + (atId lim.late d.sectionId).address + src - (atId lim.early r.owner).address
  return widthFloor lo hi

private def propose (floor : Nat) (j : Job) (rs : List Fixup) (gp : Bool) (r : Fixup) : Option Edit :=
  let n := max floor (minimumWidth r)
  if !r.relax || n ≥ r.width ||
      !j.parts.any (fun p => p.block.id == r.owner && partPermissions p == 5) ||
      pinned j rs r then none
  else if n == 0 then
    if let some lows := consumers j rs r <|> Flow.consumers j rs r then some ⟨r,0,lows,gp⟩
    else if compressible r then some {site := r, kept := 2} else none
  else if r.code == 24 && !immediateLow j rs r then none
  else some {site := r, kept := n}

/-- In a checked executable layout a live input starts at or
above 0x400000 and ends below 2^47. With no addend and no gp it
cannot use x0 addressing or the signed six-bit C.LUI high part.
External images can have a different base and still need auditing. -/
def ordinaryAddress (j : Job) (r : Fixup) : Bool :=
  !j.options.declaredFileHdr && r.addend == 0 &&
    (lookup j.source.input gpKey).isNone &&
    (r.winner j).any fun d => !j.absoluteIds.contains d.sectionId &&
      j.parts.any fun p => p.block.id == d.sectionId && d.value ≤ p.size

def fixedWidth (r : Fixup) : Bool :=
  r.code != 43 && (!r.relax || r.code == 20 || (r.code == 24 && r.original % 128 == 3))

def opportunity (j : Job) (rs : List Fixup) (gp : Bool) (r : Fixup) : Option Edit :=
  (propose 0 j rs gp r).filter fun e => 0 < e.saving

/-- Only shortening edits enter the optional worklist. -/
def eligible (j : Job) (rs : List Fixup) (gp : Bool) (lim : Limits) (r : Fixup) : Option Edit :=
  if fixedWidth r || ((r.code == 23 || r.code == 26) && ordinaryAddress j r) ||
      Implicit.blocked lim.raw r then none
  else (propose (transferFloor j rs lim r) j rs gp r).filter fun e => 0 < e.saving

def candidate (j : Job) (rs : List Fixup) (gp : Bool) := eligible j rs gp (limits j rs)

/-- Share the instruction scan and both bounding layouts across every
candidate in this GOT configuration. -/
def candidates (j : Job) (rs : List Fixup) (gp : Bool) :=
  let lim := limits j rs
  rs.filterMap (eligible j rs gp lim)

theorem candidates_eq (j rs gp) : candidates j rs gp = rs.filterMap (candidate j rs gp) := rfl

def maxEdit (r : Fixup) := if fixedWidth r then 0 else r.width - minimumWidth r

theorem candidate_saving {j rs gp r e} (ok : candidate j rs gp r = some e) :
    e.saving ≤ maxEdit r := by
  unfold candidate eligible at ok
  split at ok <;> try contradiction
  rename_i eligible
  have free : fixedWidth r = false := by
    by_cases h : fixedWidth r <;> simp_all
  rw [maxEdit, free, ite_eq_right (by decide)]
  have picked := (Option.filter_eq_some_iff.mp ok).1
  simp only [propose] at picked
  split at picked <;> try contradiction
  split at picked
  · rename_i zero
    have minZero : minimumWidth r = 0 := by
      have h := beq_iff_eq.mp zero
      omega
    rw [minZero]
    split at picked
    · cases picked; simp [Edit.saving]
    split at picked <;> try contradiction
    cases picked
    simp [Edit.saving]
  split at picked <;> try contradiction
  cases picked
  simp only [Edit.saving]
  omega

def needed (address align : Nat) := (align - address % align) % align

/-- Padding for a reservation of `width` bytes at `address`. LoongArch
can limit it, and then keeps none past the limit. RISC-V always has
zero in this field of an ALIGN row, which means no limit. -/
def reserved (r : Fixup) (address width : Nat) :=
  let n := needed address (boundary width)
  if r.original != 0 && r.original < n then 0 else n

def padRows (rs : List Fixup) :=
  (rs.filter (·.code == 43)).mergeSort fun a b => a.offset ≤ b.offset

def padEdit (es : List Edit) (r : Fixup) : Edit :=
  {site := r, kept := reserved r (shift es r.owner r.offset) r.width}

/-- Process padding in offset order. Each contribution begins at a
multiple of its largest requested alignment, so earlier padding and
instruction sizes in that contribution determine this reservation. -/
def applyPads (j : Job) (rs : List Fixup) : List Fixup → List Edit → ResultOf (List Edit)
  | [], es => pure es
  | r :: rows, es => do
    let some p := j.parts.find? (·.block.id == r.owner) | throw "missing ALIGN section"
    need (r.operand.isNone && partPermissions p == 5 && max 1 p.alignment % boundary r.width == 0)
      "invalid ALIGN section or symbol"
    let e := padEdit es r
    let unit := if r.flags % 2 == 1 then 2 else 4
    need (e.kept ≤ r.width && e.kept % unit == 0) "insufficient ALIGN padding"
    need (e.kept == r.width || !pinned j rs r) "label inside ALIGN padding"
    applyPads j rs rows (e :: es)

def padding (j : Job) (rs : List Fixup) (choices : List Edit) : ResultOf (List Edit) :=
  applyPads j rs (padRows rs) choices

def nops (r : Fixup) (pc : Nat) : ResultOf (List Site) := do
  need ((pc + r.width) % boundary r.addend.toNat == 0) "misplaced ALIGN padding"
  let words := (List.range (r.width/4)).map fun i => word r.owner (r.offset+i*4) 0x13
  if r.width % 4 == 0 then return words
  return words ++ half r.owner (r.offset+r.width-2) 1

def remapTerm (j : Job) (move : Nat → Nat → Nat) (t : Term) : Term := Id.run do
  -- GOT32_PCREL addends are offsets from a slot, never from input code.
  if t.code == 41 then return t
  let some d := t.winner j | return t
  let x := (d.value : Int) + t.addend
  if d.kind != 3 || x < 0 then return t
  let move := move d.sectionId
  return {t with addend := (move x.toNat : Int) - move d.value}

def moveTerm (j : Job) (edits : List Edit) := remapTerm j (shift edits)

/-- Private branch rows to a guarded island in this or another input.
Like the site, the destination is expressed in input coordinates. -/
def localBase := 0x20000

def moveFixup (j : Job) (edits : List Edit) (r : Fixup) : Fixup :=
  let choice := edits.find? fun e => e.site.owner == r.owner && e.site.offset == r.offset
  let term := moveTerm j edits ⟨r.code,r.operand,r.addend⟩
  let parent := edits.find? fun e => e.kept == 0 && e.site.owner == r.owner &&
    e.lows.contains r.offset
  let relativeTo := parent.map fun e =>
    (moveTerm j edits ⟨e.site.code,e.site.operand,e.site.addend⟩, e.useGP)
  {r with
    relativeTo, offset := shift edits r.owner r.offset, width := (choice.map Edit.kept).getD r.width,
    addend := if r.code ≥ localBase then ↑(shift edits (r.islandOwner.getD r.owner) r.addend.toNat) else term.addend,
    more := r.more.map (moveTerm j edits), relax := choice.isSome}

/-- Growth and relaxation use the same coordinate map for sections,
symbol extents, file bytes and compacted frame references. -/
def remap (move : Nat → Nat → Nat) (j : Job) : ResultOf Job := do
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
        let term := remapTerm j move ⟨57,s.key.map (fun k => ⟨k,false⟩),s.addend⟩
        {s with offset := off, addend := term.addend}
      else {s with offset := off}
    let labels := p.labels.map fun s => {s with value := move id s.value, size := size id s.value s.size}
    {p with size := move id p.size, labels, block.object := update p.block.object, block.sites := sites}
  selectParts j.source.gc j.options .reference input parts j.absolute

def resize (edits : List Edit) (j : Job) := remap (shift edits) j

/-- Keep an unchanged edit intact. Once the high instruction reappears,
its low users no longer need to be rebased. A full-width instruction
requires no edit. -/
def Edit.widenTo (e : Edit) (n : Nat) : Option Edit :=
  if e.kept == n then some e
  else if e.kept < n && n < e.site.width then some {e with kept := n, lows := []}
  else none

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
