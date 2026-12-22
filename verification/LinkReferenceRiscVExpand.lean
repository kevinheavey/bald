import LinkReferenceRiscV

/-! Out-of-range RV64 branches. Retain both comparison registers.
A conditional test skips a longer transfer on the opposite condition.
A link-producing JAL can use its own output register as the address
temporary. Only a tail transfer to a function entry may introduce t1. -/
namespace LinkReference.RiscV.Expand
open Arch LinkObjects LinkPlan LinkResolve Relr.Elf

inductive Form where
  | branch
  | jump
  | pair
  | absolute
  deriving DecidableEq

def conditional (r : Fixup) := r.code == 16 || r.code == 44

def callable (r : Fixup) := r.code == 18 || r.code == 19

def link (r : Fixup) :=
  if callable r then r.original / 2^39 % 32
  else if r.code == 17 then r.original / 128 % 32
  else 0

def temp (j : Job) (r : Fixup) : ResultOf Nat := do
  if callable r then return r.original / 128 % 32
  if link r != 0 then return link r
  need (r.addend == 0 && (r.winner j).any (·.kind == 2))
    "distant RV64 tail transfer requires a function entry"
  return 6

/-- Expand C.BEQZ or C.BNEZ to the corresponding full branch. -/
def full (inst : Nat) :=
  0x63 + inst / 8192 % 2 * 4096 + (8 + inst / 128 % 8) * 32768

def body (j : Job) (r : Fixup) (form : Form) : ResultOf Fixup := do
  let row := {r with relax := false}
  let rd := link r
  match form with
  | .branch => return {row with code := 16, width := 4, original := full r.original}
  | .jump => return {row with code := 17, width := 4, original := 0x6f + rd*128}
  | .pair =>
    let reg ← temp j r
    let inst := Far.head reg + Far.jump reg rd * 2^32
    return {row with code := 18, width := 8, original := inst}
  | .absolute =>
    return {row with code := Far.code, width := 32, original := (← temp j r)*32 + rd}

def invert (w bit : Nat) :=
  if w / bit % 2 == 0 then w + bit else w - bit

def opposite (r : Fixup) (offset size : Nat) : ResultOf (List Site) := do
  if r.code == 44 then
    return half r.owner offset (← cb (invert r.original 8192) (↑size+2))
  return [word r.owner offset (← branch (invert r.original 4096) (↑size+4))]

structure Change where
  site : Fixup
  transfer : Fixup
  pad : Nat
  test : Bool

def Change.lead (c : Change) := c.pad + if c.test then c.site.width else 0

def Change.extra (c : Change) := c.lead + c.transfer.width - c.site.width

def Change.writes (c : Change) (offset : Nat) : ResultOf (List Site) := do
  let head := ((List.range (c.pad/4)).map fun i => word c.site.owner (offset+i*4) 0x13)
  let fill := if c.pad % 4 == 0 then head else head ++ half c.site.owner (offset+c.pad-2) 1
  if !c.test then return fill
  return fill ++ (← opposite c.site (offset+c.pad) c.transfer.width)

def change (p : InputPlan) (r : Fixup) (form : Form) : ResultOf Change := do
  let some part := p.job.parts.find? (·.block.id == r.owner) | throw "missing RV64 code"
  need (partPermissions part == 5 && !unresolvedWeak p.job r && !pinned p.job p.rows r)
    "cannot grow a pinned RV64 transfer"
  -- Validate the original opcode and registers before synthesizing
  -- instructions. Placement and range are checked again after growth.
  let check := {r with operand := none, addend := 0, offset := 0}
  let check := {check with addend := check.place p.job}
  let _ ← if callable r then call p.arch.ialign p.job check else control p.arch.ialign p.job check
  let transfer ← body p.job r form
  let test := conditional r && form != .branch
  let extra := transfer.width - if test then 0 else r.width
  let pad := if r.offset + r.width == part.size then 0 else needed extra (max 1 part.alignment)
  need (pad % (if r.flags % 2 == 1 then 2 else 4) == 0) "invalid RV64 extension alignment"
  return ⟨r,transfer,pad,test⟩

def shiftBy (cs : List Change) (owner x : Nat) :=
  x + ((cs.filter fun c => c.site.owner == owner &&
    c.site.offset + c.site.width ≤ x).map Change.extra).sum

def route (j : Job) (cs : List Change) (r : Fixup) : ResultOf (Fixup × List Site) := do
  let offset := shiftBy cs r.owner r.offset
  let move := remapTerm j (shiftBy cs)
  let term := move ⟨r.code,r.operand,r.addend⟩
  let row := {r with offset, addend := term.addend, more := r.more.map move}
  let some c := cs.find? (fun x => x.site.owner == r.owner && x.site.offset == r.offset)
    | return (row,[])
  let result := {c.transfer with offset := offset + c.lead, addend := term.addend}
  return (result,← c.writes offset)

def place (p : InputPlan) (cs : List Change) : ResultOf InputPlan := do
  let shifted ← remap (shiftBy cs) p.job
  let pairs ← p.rows.mapM (route p.job cs)
  let job ← install shifted (pairs.flatMap Prod.snd)
  return {p with job, rows := pairs.map Prod.fst}

end LinkReference.RiscV.Expand
