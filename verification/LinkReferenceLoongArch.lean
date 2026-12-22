import LinkReferenceGotReach
import LinkReferenceLoongArchFields
import LinkReferenceBranchStub
import LinkReferenceRiscVOptimize

/-! ELF64 LoongArch static code. Use the same input-coordinate edits,
mandatory NOP reservations, symbol remapping and finite width search
as RV64. Combine only adjacent, singly entered address sequences. -/
namespace LinkReference.LoongArch
open Arch LinkObjects LinkResolve LinkPlan Relr.Elf

def width : Nat → ResultOf Nat
  | 47 | 52 | 105 | 106 => pure 1
  | 48 | 53 => pure 2
  | 49 | 54 => pure 3
  | 1 | 50 | 55 | 64 | 65 | 66 | 67 | 68 | 69 | 70 | 71 | 72 | 75 | 76 | 99 | 103 => pure 4
  | 2 | 51 | 56 | 109 | 110 | 127 => pure 8
  | _ => throw "unsupported LoongArch relocation"

/-- ALIGN gives its padding directly, or names a symbol and gives log2 of
the alignment in the low byte. The padding is 2^n - 4 bytes either way. -/
def span (code : Nat) (named : Bool) (a : Int) (b : ByteArray) (start room : Nat) :
    ResultOf Nat := do
  if code != 102 then return ← width code
  need (decide (0 ≤ a) && (!named || a.toNat % 256 < 64)) "invalid LoongArch ALIGN size"
  let n := if named then 2^(a.toNat % 256) - 4 else a.toNat
  need (0 < n && n ≤ room && n%4 == 0 && RiscV.boundary n == n+4)
    "invalid LoongArch ALIGN size"
  need ((List.range (n/4)).all fun i => number b (start+i*4) 4 == 0x03400000)
    "expected LoongArch ALIGN NOPs"
  return n

/-- Private paired forms, never accepted as ELF input relocation numbers. -/
def addrPair := 256
def gotPair := 257

def got (code : Nat) := code == 75 || code == 76 || code == gotPair

def matched (j : Job) (rs : List Fixup) (r : Fixup) : Option Fixup := do
  guard ((r.code == 71 || r.code == 75) && r.original / 33554432 == 13)
  let reg := r.original%32
  let lo ← rs.find? (fun x => x.owner == r.owner && x.offset == r.offset+4)
  guard (reg != 0 && lo.code == r.code+1 && r.key == lo.key && r.addend == lo.addend)
  guard (lo.original%1024 == reg*33 && lo.original/4194304 == (if r.code == 71 then 11 else 163))
  -- A same-width GOT bypass can occur even on unhinted code.
  -- Deleting the low instruction still needs both RELAX markers.
  let hinted := r.relax && lo.relax
  guard (r.code == 75 || hinted)
  let row := {r with
    relax := hinted, width := 8, original := r.original + lo.original*2^32,
    code := if r.code == 71 then addrPair else gotPair}
  guard (!RiscV.pinned j rs row && !RiscV.alternateEntry j rs r.owner lo.offset)
  return row

def prepare (j : Job) (rs : List Fixup) (_trial : Bool) : ResultOf (List Fixup) := do
  let pairs := rs.filterMap (matched j rs)
  return rs.filterMap fun r =>
    if r.code == 102 then
      -- The other bytes of a named ALIGN's addend limit its padding.
      let limit := if r.operand.isSome then r.addend.toNat / 256 else 0
      some {r with code := 43, operand := none, addend := r.width, original := limit}
    else if pairs.any (fun hi => hi.owner == r.owner && hi.offset+4 == r.offset) then none
    else some ((pairs.find? fun hi => hi.owner == r.owner && hi.offset == r.offset).getD r)

def isCall (code : Nat) := code == 110 || code == 127

def canShorten (r : Fixup) :=
  r.code == addrPair || r.code == gotPair || (isCall r.code && r.original/2^32%32 ≤ 1)

def candidate (j : Job) (rs : List Fixup) (r : Fixup) : Option RiscV.Edit := do
  guard (canShorten r && r.relax && !RiscV.pinned j rs r)
  guard (j.parts.any fun p => p.block.id == r.owner && partPermissions p == 5)
  return {site := r, kept := 4}

def direct (j : Job) (rs : List Fixup) (use : Fixup → Bool) : ResultOf (Job × List Fixup) := do
  if !rs.any (fun r => r.code == gotPair && use r) then return (j,rs)
  let changed := rs.map fun r =>
    if r.code == gotPair && use r then {r with code := addrPair} else r
  let keys ← (changed.filter fun r => got r.code).mapM Fixup.gotKey
  return (← Got.rebuild j keys false, changed)

def arithmetic (c : Nat) := (47 ≤ c && c ≤ 56) || c == 105 || c == 106

/-- ADD and SUB work modulo the field width. Six-bit CFA fields keep
the top two opcode bits even on carry or borrow. -/
def difference (j : Job) (r : Fixup) (l : Layout) : List Site :=
  let val := r.terms.foldl (fun acc t =>
    if t.code ≤ 51 || t.code == 105 then acc + t.destination j l
    else acc - t.destination j l) (r.original : Int)
  let result := if r.code ≥ 105 then ↑(r.original/64*64) + val%64 else val
  (List.range r.width).map fun i =>
    ⟨r.owner,r.offset+i,.literal,none,result / 256^i % 256,false⟩

def control (c : Nat) := (64 ≤ c && c ≤ 66) || isCall c

def transfer (r : Fixup) (pc : Nat) (dest : Int) : ResultOf (List Site) := do
  need (pc%4 == 0) "unaligned LoongArch instruction"
  let put := word r.owner r.offset
  let put2 := word r.owner (r.offset+4)
  let inst := r.original
  let delta := dest - pc
  if 64 ≤ r.code && r.code ≤ 66 then return [put (← branch r.code inst delta)]
  let (hi,lo) ← callPair r.code inst delta
  if r.width == 8 then return [put hi,put2 lo]
  let rd := lo%32
  need (r.width == 4 && rd ≤ 1) "invalid short LoongArch call"
  return [put (← branch 66 ((20+rd)*67108864) delta)]

def encode (j : Job) (r : Fixup) (l : Layout := layout j) : ResultOf (List Site) := do
  let pc := r.place j l
  let dest := r.destination j l
  let put := word r.owner r.offset
  let put2 := word r.owner (r.offset+4)
  let inst := r.original
  if control r.code then return ← transfer r pc dest
  if r.code ≥ BranchStub.localCode then
    return ← transfer {r with code := r.code-BranchStub.localCode} pc (↑(atId l r.owner).address+r.addend)
  if r.code == BranchStub.body || r.code == BranchStub.save then
    return ← BranchStub.emit r dest false
  if arithmetic r.code then return difference j r l
  if r.code == 1 then
    need (decide (-2147483648 ≤ dest ∧ dest < 4294967296)) "LoongArch word overflow"
    return [put (dest % 4294967296).toNat]
  if r.code == 2 then return [r.field .abs64]
  if r.code == 99 then return ← r.relative32 j l
  if r.code == 109 then return [r.field .pc64]
  need (pc%4 == 0) "unaligned LoongArch instruction"
  if r.code == 43 then
    need (r.width%4 == 0 && r.width == RiscV.reserved r pc r.addend.toNat)
      "misplaced LoongArch ALIGN"
    return (List.range (r.width/4)).map fun i => word r.owner (r.offset+i*4) 0x03400000
  let delta := dest - pc
  if 67 ≤ r.code && r.code ≤ 70 then return [put (← absolute r.code inst dest)]
  if r.code == 103 then
    need (inst/33554432 == 12) "expected LoongArch PCADDI"
    return [put (← pcaddi (inst%32) delta)]
  let addr ← if got r.code then do pure (Int.ofNat (← r.slot j l)) else pure dest
  if r.code == 71 || r.code == 75 then return [put (← page inst pc addr)]
  if r.code == 72 || r.code == 76 then return [put (← low12 inst addr)]
  if r.code == addrPair || r.code == gotPair then
    if r.width == 4 then
      need (r.code == addrPair) "cannot shorten indirect LoongArch address"
      return [put (← pcaddi (inst%32) delta)]
    let op := if r.code == addrPair then 11 else 163
    let lo := op*4194304 + inst%32*33
    return [put (← page (inst%2^32) pc addr),put2 (← low12 lo addr)]
  throw "unsupported LoongArch instruction"

def solve (j : Job) (rs : List Fixup) (choices : List RiscV.Edit) : ResultOf RiscV.Solution := do
  let edits ← RiscV.padding j rs choices
  let placed ← RiscV.resize edits j
  let moved := rs.map (RiscV.moveFixup j edits)
  let out ← materialize placed moved (fun r => encode placed r)
  need (target (layout out) out.start % 4 == 0 && decide (Supported out)) "invalid LoongArch layout"
  return ⟨choices,edits,out⟩

def run (relax : Bool) (j : Job) (rs : List Fixup) : ResultOf Job := do
  let options := if relax then (rs.filter (·.code != gotPair)).filterMap (candidate j rs) else []
  return (← RiscV.optimizeFrom (solve j rs) rs options).output

/-- A direct pair can be out of page range even when its GOT slot is
nearby. Decide per occurrence, rebuilding shared slots after selection.
Prefer the most bypasses, then use the exact width search for that set. -/
def bypasses (j : Job) (rs : List Fixup) : RelaxSearch.Problem Fixup (Nat × Job) where
  options := fun r => [some r,none]
  run := fun chosen => do
    let (initial,rows) ← (direct j rs fun r =>
      chosen.any fun c => c.owner == r.owner && c.offset == r.offset).toOption
    return (chosen.length,← (run true initial rows).toOption)
  score := fun result => (0,result.1)
  limit := fun remaining acc => some (0,remaining.length + acc.length)

def eligible (j : Job) (rs : List Fixup) :=
  let pairs := rs.filter fun r => r.code == gotPair && r.relax
  (GotReach.filter false j rs pairs).mergeSort fun a b =>
    a.owner < b.owner || (a.owner == b.owner && a.offset ≤ b.offset)

def relocate (relax : Bool) (j : Job) (rs : List Fixup) : ResultOf Job := do
  if relax then
    if let some (_,out) := (bypasses j rs).maximize (eligible j rs) then return out
  run relax j rs

/-- GNU as marks its temporary FDE and CFA endpoints L0 followed
by byte 1. These local symbols still have distinct relocation keys. -/
def frameLabel (s : Objects.Symbol) :=
  s.binding == 0 && s.kind == 0 && s.other == 2 && s.size == 0 && s.name == [76,48,1]

def backend (flags : Nat) (relax : Bool) : Backend where
  machine := 258
  flags := flags
  mayRelax := relax
  declarations := fun f =>
    let normalize := fun s => if frameLabel s then {s with other := 0} else s
    pure {f with symbols := f.symbols.map normalize}
  width := width
  span := span
  original := fun code b start n => if code == 102 then 0 else number b start n
  marker := fun c => c == 0 || c == 20 || c == 21
  relaxHint := fun code hint => [71,72,75,76,110,127].contains code && hint == 100
  compose := fun a b => arithmetic a && arithmetic b && decide (a ≥ 105) == decide (b ≥ 105)
  got := got
  selectRows := prepare
  relocate := relocate relax

def validFlags (f : Nat) := 0x41 ≤ f && f ≤ 0x43

def decoder : Backend := {backend 0x43 true with acceptsFlags := validFlags}

def choose (objects : List ByteArray) (relax : Bool) : ResultOf Backend := do
  let flags := objects.map fun b => number b 48 4
  let value := flags.headD 0
  need (validFlags value && flags.all (· == value)) "incompatible LoongArch ABI flags"
  return backend value relax

end LinkReference.LoongArch
