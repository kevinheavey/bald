import LinkEdit

/-! Remove sections from an object: the later copies of COMDAT groups, or
functions that a fold replaces. Unwind records of removed code go with it. -/
namespace LinkEdit
open LinkObjects Relr.Elf

def isFrame (s : Section) := s.name == ascii ".eh_frame"

/-! ## Unwind records -/

/-- One length-prefixed record. `cie` is the start of the CIE of an FDE. -/
structure Frame where
  start : Nat
  size : Nat
  cie : Option Nat := none

def frames (b : ByteArray) : ResultOf (Array Frame) := do
  let mut p := 0
  let mut out := #[]
  for _ in [:b.size/4+1] do
    if p ≥ b.size then break
    need (p+4 ≤ b.size) "truncated unwind record"
    let n := number b p 4
    need (n != 0xffffffff) "64-bit unwind records are unsupported here"
    need (n%4 == 0 && p+4+n ≤ b.size && (n == 0 || n ≥ 4)) "invalid unwind record"
    let back := if n == 0 then 0 else number b (p+4) 4
    if back == 0 then out := out.push ⟨p,n+4,none⟩
    else
      need (back ≤ p+4) "invalid unwind CIE pointer"
      out := out.push ⟨p,n+4,some (p+4-back)⟩
    p := p+n+4
  need (p == b.size) "trailing unwind data"
  return out

def setWord (b : ByteArray) (p v : Nat) : ByteArray :=
  (((b.set! p v.toUInt8).set! (p+1) (v/256).toUInt8).set! (p+2) (v/65536).toUInt8).set! (p+3) (v/2^24).toUInt8

/-- Keep the CIEs and the FDEs whose code stays. The records keep their
order, and each remaining CIE pointer is adjusted for the move. -/
def dropFrames (o : Object) (dead : Nat → Bool) (s : Section) : ResultOf Section := do
  let rs ← frames s.data
  let mut code : Std.HashMap Nat Nat := {}
  for r in s.relocs do
    if let some sym := o.symbols[r.sym]? then
      if sym.sect != 0 && sym.sect < 0x100000000 && !code.contains r.offset then
        code := code.insert r.offset (sym.sect-1)
  let gone := fun (f : Frame) => f.cie.isSome && (code[f.start+8]?).any dead
  if !rs.any gone then return s
  let mut data := ByteArray.empty
  let mut moved : Std.HashMap Nat Nat := {}
  let mut relocs := #[]
  let mut next := 0
  let rows := s.relocs.qsort fun a b => a.offset < b.offset
  for f in rs do
    let drop := gone f
    if !drop then moved := moved.insert f.start data.size
    for _ in [next:rows.size] do
      let some r := rows[next]? | break
      if r.offset ≥ f.start+f.size then break
      if !drop then relocs := relocs.push {r with offset := data.size+(r.offset-f.start)}
      next := next+1
    if drop then continue
    let base := data.size
    data := data ++ s.data.extract f.start (f.start+f.size)
    if let some cie := f.cie then
      let some c := moved[cie]? | throw "unwind record before its CIE"
      data := setWord data (base+4) (base+4-c)
  need (next == rows.size) "unwind relocation outside every record"
  return {s with data, size := data.size, relocs}

/-- Combined objects repeat the CIE of every input. Keep one copy of each, and
move its FDEs behind it. Consumers find an FDE by its code address and a CIE
by the pointer in the FDE, so neither order nor repetition has a meaning. -/
def mergeFrames (s : Section) : ResultOf Section := do
  let rs ← frames s.data
  let rows := s.relocs.qsort fun a b => a.offset < b.offset
  let mut fields : Std.HashMap Nat (Array Reloc) := {}
  let mut next := 0
  for f in rs do
    let mut own := #[]
    for _ in [next:rows.size] do
      let some r := rows[next]? | break
      if r.offset ≥ f.start+f.size then break
      own := own.push {r with offset := r.offset-f.start}
      next := next+1
    fields := fields.insert f.start own
  need (next == rows.size) "unwind relocation outside every record"
  let content := fun (f : Frame) => (s.data.extract f.start (f.start+f.size),fields.getD f.start #[])
  -- The first CIE with the same bytes and relocations, for each CIE.
  let mut groups : Array (Frame × Array Frame) := #[]
  let mut group : Std.HashMap Nat Nat := {}
  let mut repeated := false
  let mut stops := #[]
  for f in rs do
    match f.cie with
    | some c =>
      let some g := group[c]? | throw "unwind record before its CIE"
      groups := groups.modify g fun (x,fs) => (x,fs.push f)
    | none =>
      if f.size == 4 then stops := stops.push f
      else match groups.findIdx? fun (x,_) => content x == content f with
        | some g =>
          repeated := true
          group := group.insert f.start g
        | none =>
          group := group.insert f.start groups.size
          groups := groups.push (f,#[])
  -- A terminator hides whatever follows it. Leave such sections alone.
  if !repeated || !stops.isEmpty then return s
  let mut data := ByteArray.empty
  let mut relocs := #[]
  for (c,fs) in groups do
    let start := data.size
    for f in #[c] ++ fs do
      let base := data.size
      relocs := relocs ++ (fields.getD f.start #[]).map fun r => {r with offset := base+r.offset}
      data := data ++ s.data.extract f.start (f.start+f.size)
      if f.cie.isSome then data := setWord data (base+4) (base+4-start)
  return {s with data, size := data.size, relocs}

def Object.mergeFrames (o : Object) : ResultOf Object := do
  if !o.sections.any (fun s => isFrame s && s.data.size > 48) then return o
  let mut sections := #[]
  for s in o.sections do
    -- The linker reports malformed records with its own message.
    let t := if isFrame s then (LinkEdit.mergeFrames s).toOption.getD s else s
    sections := sections.push t
  return {o with sections}

/-! ## Sections -/

/-- Remove sections. A definition in one becomes a reference, to be bound to
the remaining copy. Debug sections keep a null target. Other references to
a removed local symbol have no meaning. Also give the new position of each
section that stays. -/
def Object.dropWith (o : Object) (dead : Nat → Bool) : ResultOf (Object × Array (Option Nat)) := do
  let mut gone := (Array.range o.sections.size).map dead
  -- A section that only describes a removed one has nothing left to order.
  for (s,i) in o.sections.toList.zipIdx do
    if s.order.any (gone.getD · false) then gone := gone.set! i true
  let dead := fun i => gone.getD i false
  if !gone.contains true then return (o,(Array.range o.sections.size).map some)
  -- Groups without members go last, as they depend on the others.
  for (s,i) in o.sections.toList.zipIdx do
    if s.group.any fun (_,_,ms) => ms.all dead then gone := gone.set! i true
  let dead := fun i => gone.getD i false
  let mut place := #[]
  let mut next := 0
  for i in [:o.sections.size] do
    place := place.push next
    if !dead i then next := next+1
  let spare : Symbol := {name := .empty, info := 0, sect := absolute}
  let lost := fun (s : Symbol) => s.sect != 0 && s.sect < 0x100000000 && dead (s.sect-1)
  let symbols := o.symbols.map fun s =>
    if s.sect == 0 || s.sect ≥ 0x100000000 then s
    else if lost s then (if s.isLocal then spare else {s with sect := 0, value := 0, size := 0, info := s.info/16*16})
    else {s with sect := place.getD (s.sect-1) 0+1}
  let mut sections := #[]
  for (s,i) in o.sections.toList.zipIdx do
    if dead i then continue
    let s ← if isFrame s then dropFrames o dead s else pure s
    let mut relocs := #[]
    for r in s.relocs do
      let bad := (o.symbols[r.sym]?).any fun t => t.isLocal && lost t
      if bad && s.allocated then throw s!"reference to a discarded section from {(String.fromUTF8? s.name).getD ""}"
      relocs := relocs.push (if bad then {r with sym := 0, addend := 0} else r)
    sections := sections.push {s with
      relocs
      order := s.order.map (place.getD · 0)
      group := s.group.map fun (w,sig,ms) => (w,sig,(ms.filter (!dead ·)).map (place.getD · 0))}
  return ({o with symbols,sections},place.mapIdx fun i p => if dead i then none else some p)

def Object.drop (o : Object) (dead : Nat → Bool) : ResultOf Object := Prod.fst <$> o.dropWith dead

/-! ## COMDAT groups -/

def signature (o : Object) (sig : Nat) : Name :=
  match o.symbols[sig]? with
  | none => .empty
  | some s => if s.name.isEmpty then ((o.sections[s.sect-1]?).map (·.name)).getD .empty else s.name

/-- The members of every group whose signature an earlier group has. -/
def losers (os : Array Object) : Std.HashSet (Nat × Nat) := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut out := {}
  for (o,i) in os.toList.zipIdx do
    for (s,j) in o.sections.toList.zipIdx do
      let some (word,sig,ms) := s.group | continue
      if word%2 == 0 then continue
      let name := signature o sig
      if seen.contains name then out := ms.foldl (fun acc m => acc.insert (i,m)) (out.insert (i,j))
      else seen := seen.insert name
  return out

def selectGroups (os : Array Object) : ResultOf (Array Object) := do
  let lost := losers os
  if lost.isEmpty then return os
  os.mapIdxM fun i o => o.drop fun j => lost.contains (i,j)

end LinkEdit
