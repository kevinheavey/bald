import LinkReferenceArchGot

/-! Static ELF64 targets with instruction relocations. Keep the original
instruction and RELA operand until the final placement is known. Markers
supply the dependency edges during symbol selection and section GC. -/
namespace LinkReference.Arch
open LinkObjects LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects

/-- Consecutive arithmetic relocations at one address are evaluated
in input order. All operands participate in selection and GC. -/
structure Term where
  code : Nat
  operand : Option Ref
  addend : Int

def Term.winner (t : Term) (j : Job) :=
  (t.operand.map Ref.key).bind (lookup j.source.input)

def Term.destination (t : Term) (j : Job) (l : Layout := layout j) : Int :=
  (((t.winner j).map (target l)).getD 0 : Int) + t.addend

structure Fixup where
  owner : Nat
  offset : Nat
  code : Nat
  operand : Option Ref
  addend : Int
  original : Nat
  width : Nat
  relax : Bool := false
  flags : Nat := 0
  more : List Term := []
  relativeTo : Option (Term × Bool) := none

def Fixup.terms (r : Fixup) : List Term := ⟨r.code,r.operand,r.addend⟩ :: r.more

def Fixup.key (r : Fixup) := r.operand.map Ref.key

def Fixup.winner (r : Fixup) (j : Job) := r.key.bind (lookup j.source.input)

def Fixup.field (r : Fixup) (kind : LinkLayout.Kind) : Site :=
  ⟨r.owner,r.offset,kind,r.key,r.addend,r.operand.any Ref.weak⟩

def Fixup.destination (r : Fixup) (j : Job) (l : Layout := layout j) : Int :=
  let winner := r.winner j
  ((winner.map (target l)).getD 0 : Int) + r.addend

def Fixup.gotKey (r : Fixup) : ResultOf Nat := do
  let some k := r.key | throw "expected symbol for GOT relocation"
  need (r.addend == 0) "unexpected GOT addend"
  return k

def Fixup.slot (r : Fixup) (j : Job) (l : Layout := layout j) : ResultOf Nat := do
  Got.address j (← r.gotKey) l

def Fixup.place (r : Fixup) (j : Job) (l : Layout := layout j) :=
  (atId l r.owner).address + r.offset

/-- Lower already encoded instructions to checked, non-overlapping
word writes. The common writer still owns serialization and file bounds. -/
def word (owner offset value : Nat) : Site :=
  ⟨owner,offset,.abs32,none,value,false⟩

/-- The shared writer has byte, word and doubleword fields. A halfword
is exactly two checked byte writes, in ELF little-endian order. -/
def half (owner offset value : Nat) : List Site :=
  [⟨owner,offset,.literal,none,value % 256,false⟩,
   ⟨owner,offset+1,.literal,none,value / 256,false⟩]

structure Backend where
  machine : Nat
  flags : Nat := 0
  acceptsFlags : Nat → Bool := (· == flags)
  ialign : Nat := 4
  mayRelax : Bool := false
  mayUseGP : Bool := false
  width : Nat → ResultOf Nat
  span : Nat → Int → ByteArray → Nat → Nat → ResultOf Nat := fun c _ _ _ _ => width c
  original : Nat → ByteArray → Nat → Nat → Nat := fun _ => number
  compose : Nat → Nat → Bool := fun _ _ => false
  relaxHint : Nat → Nat → Bool := fun _ _ => false
  got : Nat → Bool := fun _ => false
  relocate : Job → List Fixup → ResultOf Job

private def readFixups (arch : Backend) (idx : Nat) (b : ByteArray) (f : FileInfo)
    (sec : Section) : ResultOf (List Fixup) := do
  let tables := tablesFor f sec
  need (tables.all fun t => t.kind == 4 && t.stride == 24 && t.size % 24 == 0 &&
    t.link == f.table && (sec.kind != 8 || t.size == 0)) "expected RELA on file data"
  let mut rows : List Fixup := []
  for t in tables do
    let mut hint := false
    for n in [0:t.size/24] do
      let p := t.start + n*24
      if hint then
        hint := false
        continue
      if skipRow b sec p then continue
      let off := number b p 8
      let code := number b (p+8) 4
      let a := LinkLayout.signed64 (number b (p+16) 8)
      let width ← arch.span code a b (sec.start+off) (sec.size-off)
      need (off + width ≤ sec.size) "out-of-section relocation"
      let ref ← if number b (p+12) 4 == 0 then pure none
        else some <$> readMarker idx b f p
      if let prev :: rest := rows then
        if n > 0 && prev.offset == off && prev.width == width &&
            arch.compose (number b (p-16) 4) code then
          rows := {prev with more := prev.more ++ [⟨code,ref,a⟩]} :: rest
          continue
      need (rows.all fun r => decide (off + width ≤ r.offset ∨ r.offset + r.width ≤ off))
        "overlapping input relocations"
      -- A relaxation hint belongs only to the immediately preceding
      -- relocation in the same table. Never consume a symbol-bearing row.
      if n+1 < t.size/24 && arch.relaxHint code (number b (p+32) 4) then
        need (number b (p+24) 8 == off && number b (p+36) 4 == 0 && number b (p+40) 8 == 0)
          "invalid relaxation hint"
        hint := true
      let orig := arch.original code b (sec.start+off) width
      rows := ⟨idx*65536 + sec.index,off,code,ref,a,orig,width,hint,number b 48 4,[],none⟩ :: rows
  return rows.reverse

def readObject (arch : Backend) (rs : Packing.ScriptLayout.Rules) (idx : Nat) (b : ByteArray) :
    ResultOf (UnitFile × List Fixup) := do
  let f ← readInfoFor 8 1 arch.machine b
  need (arch.acceptsFlags (number b 48 4)) "unsupported ELF flags"
  inspectSections b f rs
  let md ← metadata idx b .reference f
  let mut parts := []
  let mut fixups := []
  for sec in f.sections do
    if sec.flags &&& 2 == 0 then continue
    let rs ← readFixups arch idx b f sec
    if sec.size == 0 then continue
    let header := number b 40 8 + sec.index*64
    let name ← nameAt b md.strings (number b header 4)
    need (flagsOk .reference b f sec && !isUnwind name) "unsupported allocated section"
    let id := idx * 65536 + sec.index
    let markers ← readMarkers .reference idx b f sec
    let literals := if sec.kind == 8 then [] else
      ((List.range sec.size).filter fun i =>
        !rs.any (fun r => decide (r.offset ≤ i ∧ i < r.offset + r.width))).map (literal b sec id)
    let block : Block := ⟨md.object,id,literals,retainedFlag sec,false,markers ++ (rs.flatMap Fixup.terms).filterMap Term.operand⟩
    let labels := f.symbols.toList.filter fun sym => sym.sect == sec.index && !sym.name.isEmpty
    parts := Part.mk block sec.size sec.flags (sec.kind == 8) name (number b (header+48) 8) labels sec.stride :: parts
    fixups := rs :: fixups
  return (⟨md.object,parts.reverse,constants idx f⟩,fixups.reverse.flatten)

/-- After selection, keep the markers and replace the payload of each
live block. Section sizes must already account for any change of layout. -/
def install (j : Job) (writes : List Site) : ResultOf Job := do
  let parts := j.parts.map fun p =>
    let fields := writes.filter fun s => s.owner == p.block.id
    {p with block.sites := p.block.sites ++ fields}
  let out := {j with parts, source.blocks := parts.map Part.block}
  let live := sites out.source (oracle out.source.input)
  need (decide (layout out = layout j)) "relocation changed placement"
  need (writes.all fun s => decide (s ∈ live)) "lost relocation after placement"
  return out

def materialize (j : Job) (rs : List Fixup)
    (emit : Fixup → ResultOf (List Site)) : ResultOf Job := do
  install j (← rs.mapM emit).flatten

/-- Keep the selected operands in input coordinates until the producer
or the audit chooses the placement and instruction widths. -/
structure InputPlan where
  arch : Backend
  job : Job
  rows : List Fixup

def prepare (arch : Backend) (objects : List ByteArray) (gc : Bool) (opt : LinkOptions) :
    ResultOf InputPlan := do
  let rules := Packing.ScriptLayout.rules opt
  let inputs ← objects.indexed.mapM fun (idx,b) => readObject arch rules idx b
  let (i,parts,abs) ← assemble inputs.length opt .reference (inputs.map Prod.fst)
  let j ← selectParts gc opt .reference i parts abs
  let live := (inputs.flatMap Prod.snd).filter fun r => j.parts.any (·.block.id == r.owner)
  let uses ← (live.filter fun r => arch.got r.code).mapM Fixup.gotKey
  let placed ← Got.reserve j uses
  return ⟨arch,placed,live⟩

def InputPlan.finish (plan : InputPlan) : ResultOf Job := do
  let ⟨arch,placed,live⟩ := plan
  let final ← arch.relocate placed live
  need (target (layout final) final.start % arch.ialign == 0) "unaligned entry point"
  if Supported final then return final
  throw "invalid executable entry or load limit"

def image (arch : Backend) (j : Job) : Runtime.Image :=
  ⟨j.source,layout j,directory j arch.machine arch.flags,[]⟩

def InputPlan.image (plan : InputPlan) : ResultOf Runtime.Image := do
  return Arch.image plan.arch (← plan.finish)

/-- The same executable operation is used at the IO boundary and in
the loader proofs. No assumptions about a reference file are required. -/
def InputPlan.link (p : InputPlan) : ResultOf ByteArray := do
  let j ← p.finish
  let some b := (Arch.image p.arch j).encode | throw "unrepresentable layout or relocation"
  return b

end LinkReference.Arch
