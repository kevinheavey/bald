import PeLinkPlan

/-! ARM64 branches reach 128 MiB, and conditional ones much less. One that is
too far away goes to a stub, which can jump anywhere in the image. A stub is
added to the end of the section with the branch, with relocations and a symbol of its own, so
that it is part of the inputs for all later steps. -/
namespace PeLink.Link
open CoreLink

/-- `adrp x16, S+A; add x16, x16, :lo12:S+A; br x16`. The ABI lets a linker change `x16` at a branch. -/
def stub : ByteArray := le 4 0x90000010 ++ le 4 0x91000210 ++ le 4 0xd61f0200

/-- IMAGE_REL_ARM64_PAGEBASE_REL21 and IMAGE_REL_ARM64_PAGEOFFSET_12A. -/
def stubFixups (k : Nat) (place : Nat × Int) : List Fixup :=
  [{ offset := k, kind := 4, target := place.1, addend := place.2 },
   { offset := k+4, kind := 6, target := place.1, addend := place.2 }]

/-- How far a branch can go. None for other fields. -/
def reach : Reloc.Field → Option Int
  | .branch26 => some (2^27)
  | .branch19 => some (2^20)
  | .branch14 => some (2^15)
  | _ => none

/-- The addend that an ARM64 instruction holds. -/
def held (s : Section) (q : Fixup) : Int :=
  match Reloc.arm64 q.kind with
  | .rule r => r.field.read (Relr.Elf.number s.data q.offset r.field.width)
  | _ => 0

/-- The symbol and addend that a relocation refers to. -/
def Fixup.place (s : Section) (q : Fixup) : Nat × Int := (q.target,held s q+q.addend)

/-- Append stubs for some places. -/
def _root_.PeLink.Section.addStubs (s : Section) (places : List (Nat × Int)) (fixups : List Fixup) : Section :=
  let start := up 4 (max s.size s.data.size)
  { s with
    size := start+12*places.length
    data := s.data ++ ⟨Array.replicate (start-s.data.size) 0⟩ ++ join (places.map fun _ => stub)
    fixups := (fixups ++ (places.mapIdx fun j place => stubFixups (start+12*j) place).flatten).toArray }

/-- Send branches of section `n` to stubs at its end, one for each place that
they ask for. The branches are given by their positions in the relocations. -/
def _root_.PeLink.ObjectFile.stretch (o : ObjectFile) (n : Nat) (branches : List Nat) : ObjectFile :=
  match o.sections[n]? with
  | none => o
  | some s =>
    let places := (branches.filterMap fun i => s.fixups[i]?.map (Fixup.place s)).eraseDups
    let start := up 4 (max s.size s.data.size)
    let fixups := s.fixups.toList.mapIdx fun i q => if branches.contains i then
        { q with target := o.symbols.size+places.idxOf (Fixup.place s q), addend := -held s q } else q
    { o with
      sections := o.sections.set! n (s.addStubs places fixups)
      symbols := o.symbols ++ (places.mapIdx fun j _ => (⟨"<stub>",.inside n,start+12*j,3,false,none⟩ : Symbol)).toArray }

/-- `movz x16, #0; movk x16, #0, lsl #16; br x16`, a jump to address zero. -/
def zeroJump : ByteArray := le 4 0xd2800010 ++ le 4 0xf2a00010 ++ le 4 0xd61f0200

/-- Send the calls in section `n` to weak names that nothing defines to a jump at its end that would lead to address zero. They never run, and
that address is out of reach of `stub` too. -/
def _root_.PeLink.ObjectFile.sendIdle (o : ObjectFile) (absent : Nat → Bool) (n : Nat) : ObjectFile :=
  match o.sections[n]? with
  | none => o
  | some s =>
    let calls := fun (q : Fixup) => q.kind == 3 && absent q.target && held s q+q.addend == 0
    if !s.fixups.any calls then o else
    let start := up 4 (max s.size s.data.size)
    { o with
      sections := o.sections.set! n { s with
        size := start+12
        data := s.data ++ ⟨Array.replicate (start-s.data.size) 0⟩ ++ zeroJump
        fixups := s.fixups.map fun q => if calls q then { q with target := o.symbols.size, addend := -held s q } else q }
      symbols := o.symbols.push ⟨"<nowhere>",.inside n,start,3,false,none⟩ }

/-- `sendIdle` for all sections of ARM64 code. -/
def sendIdle (p : Prepared) : Prepared :=
  if p.job.target != .arm64 then p else
  { p with resolved := { p.resolved with files := p.resolved.files.mapIdx fun f => fun
    | .object o => .object ((List.range o.sections.size).foldl (·.sendIdle (p.resolved.absent f)) o)
    | .import i => .import i } }

/-- Whether a branch is too far from its target. -/
def Plan.far (x : Plan) (p : Part) (q : Fixup) : Bool :=
  match Reloc.arm64 q.kind, x.target p q with
  | .rule r, .ok (some t) => (reach r.field).any fun n =>
    let v := t.rva+held p.section_ q+q.addend-(p.address+q.offset : Nat)
    !decide (-n ≤ v ∧ v < n)
  | _, _ => false

/-- The branches of each part that need a stub. Those to a stub are not moved again. -/
def Plan.farthest (x : Plan) : List (Piece × List Nat) :=
  x.parts.toList.filterMap fun p =>
    let local_ := fun (q : Fixup) => match x.resolved.definition p.piece.1 q.target with
      | some d => d.1 == p.piece.1 && (match x.resolved.files[d.1]? with
        | some (.object o) => (o.symbols[d.2]?).any (·.location == .inside p.piece.2)
        | _ => false)
      | none => false
    let found := p.section_.fixups.toList.mapIdx fun i q => if x.far p q && !local_ q then some i else none
    match found.filterMap id with
    | [] => none
    | branches => some (p.piece,branches)

/-- Stubs move other sections, which can put more branches out of reach. -/
def extend : Nat → Prepared → Result Prepared
  | 0, _ => .error "stubs for branches keep moving other branches out of reach"
  | fuel+1, p =>
    if p.job.target != .arm64 then .ok p else
    match (loaded p).farthest with
    | [] => .ok p
    | far => extend fuel { p with resolved := { p.resolved with
        files := far.foldl (init := p.resolved.files) fun files ((f,n),branches) =>
          changeObject files f (·.stretch n branches) } }

end PeLink.Link
