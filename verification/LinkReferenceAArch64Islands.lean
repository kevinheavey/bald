import LinkReferenceAArch64Extra
import LinkReferenceAArch64Return

/-! AArch64 range extension. The AAELF64 default only extends B and BL.
Guard veneers at sequential boundaries. An explicit extension permits
short branches and guards every appended body. -/
namespace LinkReference.AArch64
open Arch LinkPlan LinkObjects LinkResolve
open Relr.Elf (need)

def inRange (delta : Int) : Bool :=
  decide (-134217728 ≤ delta ∧ delta < 134217728)

def branch (opcode : Nat) (delta : Int) : ResultOf Nat := do
  need (delta % 4 == 0 && inRange delta) "unaligned or distant AArch64 branch"
  return opcode * 2^26 + (delta / 4 % 2^26).toNat

def conditional (code : Nat) := code == 279 || code == 280

def control (code : Nat) := conditional code || code == 282 || code == 283

def bits (code : Nat) : Nat := if code == 279 then 14 else 19

/-- A branch-only island preserves every register. A literal island
is eight-byte aligned and uses IP0. The optional guard precedes both
the body and any alignment padding. -/
structure Island where
  first : Nat
  offset : Nat
  guarded : Bool
  jump : Bool

def island (size : Nat) (guarded jump : Bool) : Island :=
  let first := (size+3)/4*4
  let start := if guarded then first+4 else first
  ⟨first,if jump then start else (start+7)/8*8,guarded,jump⟩

def Island.stop (a : Island) := a.offset + if a.jump then 4 else 16

def Island.guardWord (a : Island) := 0x14000000 + (a.stop-a.first)/4

def Island.guards (a : Island) (owner : Nat) : List Site :=
  if a.guarded then [word owner a.first a.guardWord] else []

structure Veneer extends Island where
  owner : Nat
  fromOffset : Nat
  key : Option Nat
  addend : Int
  small : Bool
  leading : Option Nat

def stub (vs : List Veneer) (r : Fixup) :=
  vs.find? fun v => v.owner == r.owner && v.fromOffset == r.offset

def body (vs : List Veneer) (r : Fixup) :=
  vs.find? fun v => v.owner == r.owner && v.key == r.key && v.addend == r.addend &&
    v.guarded == r.relax && v.small == conditional r.code && v.leading == r.leadingEnd

/-- A conditional jump to a local label can have live values in IP0.
Even with the extension, only a function entry can use the IP0 form. -/
def permitsIP0 (j : Job) (r : Fixup) : Bool :=
  if conditional r.code then r.addend == 0 && (r.winner j).any (·.kind == 2)
  else (r.winner j).all fun d => d.kind == 2 || d.sectionId != r.owner

def sameTarget (a b : Fixup) :=
  a.owner == b.owner && a.key == b.key && a.addend == b.addend &&
    a.leadingEnd == b.leadingEnd

/-- Pack from the original instructions backwards. The guard and
B take eight bytes. A literal body with guard and padding takes 24.
Grow a promoted body away from the original instructions. -/
def leadingStart (stop : Nat) (jump : Bool) := stop - (if jump then 8 else 24)

def cursor (vs : List Veneer) (r : Fixup) :=
  vs.foldl (fun pos v =>
    if v.owner == r.owner && v.leading == r.leadingEnd then min pos v.first else pos) (r.leadingEnd.getD 0)

def allocate (short : List Fixup) (j : Job) (vs : List Veneer) (r : Fixup) : ResultOf (Job × Island) := do
  let some p := j.parts.find? (·.block.id == r.owner) | throw "missing caller"
  need (partPermissions p == 5) "veneer requires executable code"
  if let some v := body vs r then return (j,v.toIsland)
  let stop := cursor vs r
  let start := fun jump => if r.leadingEnd.isSome then leadingStart stop jump else p.size
  let near := island (start true) true true
  let addr := (atId (layout j) r.owner).address + near.offset
  let jump := conditional r.code && short.any (sameTarget r) && inRange (r.destination j - addr)
  need (jump || permitsIP0 j r) "cannot clobber IP0 for local branch"
  let a := island (start jump) r.relax jump
  if r.leadingEnd.isSome then
    need (r.relax && conditional r.code && a.first ≥ 4 && a.stop == stop && stop ≤ r.offset)
      "invalid leading branch island"
    return (j,a)
  let parts := j.parts.map fun q => if q.block.id == r.owner then
    {q with size := a.stop, alignment := max (if jump then 4 else 8) q.alignment} else q
  return ({j with parts},a)

def reserve (short : List Fixup) (state : Job × List Veneer) (r : Fixup) : ResultOf (Job × List Veneer) := do
  let (j,vs) := state
  let (next,a) ← allocate short j vs r
  return (next,⟨a,r.owner,r.offset,r.key,r.addend,conditional r.code,r.leadingEnd⟩ :: vs)

def distant (j : Job) (r : Fixup) : Bool :=
  if conditional r.code then
    r.relax && (r.leadingEnd.isSome ||
      !(scaled r.original (bits r.code) (r.destination j - r.place j)).isOk)
  else (r.code == 282 || r.code == 283) && !(r.operand.any Ref.weak && (r.winner j).isNone) &&
    !inRange (r.destination j - r.place j)

/-- A new eight-byte alignment can separate two adjacent executable
contributions by one instruction. Give the preceding one a final NOP
inside that gap, so a fallthrough reaches the next guard or caller.
Also handle any new alignment gap after the last body. -/
def fillGap (l : Layout) (owners : List Nat) (padding : List (Nat × Nat)) (p : Part) : Part :=
  let base := (atId l p.block.id).address
  if partPermissions p == 5 && !p.zeroFill && p.size > 0 && (base + p.size) % 4 == 0 &&
      owners.any (fun id => (atId l id).address == base + p.size + 4) then
    {p with size := p.size + 4, block.sites := word p.block.id p.size 0xd503201f :: p.block.sites}
  else Returns.bridge padding p

def fill (j : Job) (l : Layout) (owners : List Nat) (padding : List (Nat × Nat)) : Job :=
  let parts := j.parts.map (fillGap l owners padding)
  {j with parts, source.blocks := parts.map Part.block}

def raised (vs : List Veneer) :=
  (vs.filter (·.guarded)).map Veneer.owner

def complete (paths : List (Nat × Nat)) (j : Job) (vs : List Veneer) :
    ResultOf (Job × List Veneer) := do
  if vs.isEmpty then return (j,vs)
  let ids := raised vs
  let gaps := Returns.gaps j (ids ++ paths.map Prod.fst)
  need (paths.all (Returns.reachable (Returns.neighbours j) gaps)) "unreachable AArch64 continuation"
  let out := fill j (layout j) ids gaps
  need (decide (layout out = layout j)) "guard padding moved a contribution"
  return (out,vs)

/-- Once a branch gets a veneer, remove the site from the worklist.
Recheck all remaining sites at the new placement after each batch. -/
def settle (paths : List (Nat × Nat)) (short rs : List Fixup) (j : Job) (vs : List Veneer) :
    ResultOf (Job × List Veneer) := do
  let work := rs.partition (distant j)
  if _done : work.1.isEmpty then return ← complete paths j vs
  let (next,more) ← work.1.foldlM (reserve short) (j,vs)
  settle paths short work.2 next more
termination_by rs.length
decreasing_by
  simp only [work,List.partition_eq_filter_filter] at _done ⊢
  obtain ⟨r,h⟩ := List.exists_mem_of_ne_nil _ (mt List.isEmpty_iff.mpr _done)
  obtain ⟨member,far⟩ := List.mem_filter.mp h
  exact List.length_filter_lt_length_iff_exists.mpr ⟨r,member,by simp [far]⟩

def displaced (j : Job) (vs : List Veneer) (r : Fixup) : Bool :=
  (stub vs r).any fun v =>
    v.jump && !inRange (r.destination j - ↑((atId (layout j) r.owner).address + v.offset))

/-- A B at an island can itself move out of range when another
contribution grows. Restart from unmodified inputs, allowing only
the remaining destinations to use B. A shared body is promoted once
for all its users. The IP0 restriction still applies at allocation. -/
def extend (rs : List Fixup) (j : Job) (short : List Fixup) : ResultOf (Job × List Veneer) := do
  let (placed,vs) ← settle (Returns.original j rs) short rs j []
  let far := rs.filter (displaced placed vs)
  if far.isEmpty then return (placed,vs)
  let rest := short.filter fun r => !far.any (sameTarget r)
  if _less : rest.length < short.length then return ← extend rs j rest
  throw "unstable AArch64 island placement"
termination_by short.length
decreasing_by exact _less

def veneerWords (r : Fixup) (off : Nat) : List Site :=
  [Arch.word r.owner off 0x58000050, Arch.word r.owner (off+4) 0xd61f0200,
   ⟨r.owner,off+8,.abs64,r.key,r.addend,false⟩]

def conditionalPlan (j : Job) (v : Option Veneer) (r : Fixup)
    (l : Layout := layout j) : ResultOf (List Site) := do
  let dest := r.destination j l
  let pc := r.place j l
  need (pc % 4 == 0 && dest % 4 == 0) "unaligned conditional branch"
  need (decide (0 ≤ dest ∧ dest < 2^64)) "address outside ELF64"
  let some a := v | return [word r.owner r.offset (← small r.code r.original (dest-pc))]
  need (r.relax && a.guarded) "conditional branch extension disabled"
  let via := (atId l r.owner).address + a.offset
  let w ← small r.code r.original ((via : Int) - pc)
  let site := word r.owner r.offset w
  if a.jump then
    let b ← branch 5 (dest-via)
    return site :: word r.owner a.offset b :: a.guards r.owner
  need (permitsIP0 j r) "cannot clobber IP0 for local branch"
  return site :: veneerWords r a.offset ++ a.guards r.owner

end LinkReference.AArch64
