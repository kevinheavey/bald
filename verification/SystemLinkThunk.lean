import SystemLinkScan

/-! Some calls need a few instructions between the call and the function.
They are made here, as ordinary sections with relocations next to the code
that uses them, so the later stages and the audit treat them like code from
an input.

* Code compiled for Power10 finds data from the program counter and does not
  keep a TOC pointer in r2. Older code does. Each needs help to call the other.
* A branch of AArch64 reaches 128 MiB, and one of PowerPC 32 MiB. If a program
  has more code than that, every such branch goes through a register. -/
namespace SystemLink.Thunk
open Std

inductive Kind where
  /-- Call a function of another module through the GOT. -/
  | far
  /-- Give a function that needs its TOC pointer its own address in r12. -/
  | address
  /-- Save our TOC pointer before a function that can change r2. -/
  | save
  /-- Reach a function anywhere in this file. -/
  | distant
  /-- Reach the function whose address is in the GOT. -/
  | loaded
  deriving DecidableEq, Hashable

/-- The instructions, and the offset and type of each relocation. -/
def Kind.code : Machine → Kind → List Nat × List (Nat × Nat)
  -- adrp x16; add x16, x16; br x16
  | .aarch64, .distant => ([0x90000010,0x91000210,0xd61f0200],[(0,275),(4,277)])
  -- adrp x16; ldr x16, [x16]; br x16
  | .aarch64, _ => ([0x90000010,0xf9400210,0xd61f0200],[(0,311),(4,312)])
  -- pld r12, 0(0), 1; mtctr r12; bctr
  | _, .far => ([0x04100000,0xe5800000,0x7d8903a6,0x4e800420],[(0,133)])
  -- paddi r12, 0, 0, 1; mtctr r12; bctr
  | _, .address => ([0x06100000,0x39800000,0x7d8903a6,0x4e800420],[(0,132)])
  -- std r2, 24(r1); b
  | _, .save => ([0xf8410018,0x48000000],[(4,10)])
  -- addis r12, r2, 0; addi r12, r12, 0; mtctr r12; bctr
  | _, .distant => ([0x3d820000,0x398c0000,0x7d8903a6,0x4e800420],[(0,50),(4,48)])
  -- std r2, 24(r1); addis r12, r2, 0; ld r12, 0(r12); mtctr r12; bctr
  | _, .loaded => ([0xf8410018,0x3d820000,0xe98c0000,0x7d8903a6,0x4e800420],[(4,17),(8,59)])

/-- Functions that do not keep r2 say so in st_other. -/
def forgets (other : Nat) : Bool := other/32%8 == 1

/-- The relocations of calls and jumps with a short reach, and that reach. -/
def branches : Machine → List Nat × Nat
  | .aarch64 => ([282,283],2^27)
  | .power => ([10,116],2^25)
  | _ => ([],0)

/-- Whether all code surely lies within the reach of a branch, with room for
alignment and the PLT. -/
def compact (o : Options) (r : Resolved) : Bool :=
  let total := r.files.foldl (init := 0) fun n f =>
    f.sections.foldl (fun n c => if c.code && c.alloc then n+c.size+c.align+8 else n) n
  total+48*r.globals.size+2^20 < (branches o.machine).2

/-- What a call needs besides the branch. -/
def needed (p : Plan) (near : Bool) (k : Key) (code : Nat) : Option Kind :=
  let other := ((p.link.definition k).map fun (_,s) => s.other).getD 0
  let elsewhere := p.dynamic k || p.indirect k
  let lost := p.place k == .missing
  if code == 116 then
    if elsewhere then some .far
    else if lost then none
    else if Power.entryOffset other != 0 || !near then some .address else none
  else if p.machine == .power && !elsewhere && forgets other then
    if near then some .save else some .loaded
  else if near then none
  else if elsewhere then some .loaded
  else if lost then none else some .distant

/-- Send such calls of one file through new sections at its end. -/
private def file (p : Plan) (near : Bool) (f : Nat) : ObjectFile × Nat := Id.run do
  let r := p.link.source
  let old := r.files[f]!
  let codes := (branches p.machine).1
  let mut sections := old.sections
  let mut added := #[]
  let mut symbols := old.symbols
  let mut made : HashMap (Nat × Int × Kind) Nat := {}
  for i in [:old.sections.size] do
    let c := old.sections[i]!
    if !c.code || r.dropped[f]!.contains i || !c.relocs.any (fun q => codes.contains q.code) then continue
    let mut relocs := #[]
    for q in c.relocs do
      let kind := if codes.contains q.code then needed p near (p.link.key f q.symbol) q.code else none
      let some kind := kind
        | relocs := relocs.push q
          continue
      let s := match made[(q.symbol,q.addend,kind)]? with
        | some s => s
        | none => symbols.size
      if s == symbols.size then
        let index := old.sections.size+added.size
        let (code,fields) := kind.code p.machine
        let data := join (code.map (le 4))
        -- A prefixed instruction must not cross a multiple of 64 bytes.
        added := added.push ⟨index,".text.thunk",1,6,16,data.size,0,0,data,
          (fields.map fun (offset,number) => {offset, code := number, symbol := q.symbol, addend := q.addend}).toArray⟩
        -- Those that leave r2 changed tell the caller to restore it.
        let other := if p.machine == .power && (kind == .save || kind == .loaded) then 32 else 0
        symbols := symbols.push ⟨old.symbols[q.symbol]!.name,0,2,0,.inside index,0,data.size,other⟩
        made := made.insert (q.symbol,q.addend,kind) s
      relocs := relocs.push {q with symbol := s, addend := 0}
    sections := sections.set! i {c with relocs}
  return ({old with sections := sections ++ added, symbols},symbols.size-old.symbols.size)

def add (o : Options) (l : Linkage) : Linkage := Id.run do
  if (branches o.machine).1.isEmpty then return l
  let near := compact o l.source
  if near && o.machine != .power then return l
  let p : Plan := {options := o, link := l, atoms := #[]}
  let mut r := l.source
  for f in [:r.files.size] do
    let (new,extra) := file p near f
    if extra != 0 then
      r := {r with files := r.files.set! f new, names := r.names.modify f (· ++ Array.replicate extra none)}
  return Linkage.make r

end SystemLink.Thunk
