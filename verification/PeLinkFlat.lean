import PeLinkLive
import PeLinkReloc
import CoreLinkLayout
import CoreLinkPatch

/-! Link objects into bare memory contents, without headers or tables for a
loader. The stages before this one and the parts of the core are the ones
that a linker for PE files needs, and this shows that they work together. -/
namespace PeLink.Flat
open CoreLink CoreLink.Layout CoreLink.Patch
open Std

/-- One section of an object, or tentative storage, with its address
relative to the image base. -/
structure Placed where
  /-- None for tentative storage. -/
  piece : Option Piece
  /-- Before the `$`. -/
  output : String
  addr : Nat
  size : Nat
  /-- Empty for storage that starts as zero. -/
  data : ByteArray
  /-- Position and width of each relocated field. -/
  fields : List (Nat × Nat)
  deriving Inhabited

structure Image where
  base : Nat
  resolved : Resolved
  start : Nat
  size : Nat
  placed : Array Placed
  sections : HashMap Piece Nat
  /-- Tentative storage by file and symbol. -/
  commons : HashMap (Nat × Nat) Nat
  deriving Inhabited

private def machine (r : Resolved) : Result Machine :=
  (r.files.toList.findSome? fun
    | .object o => o.machine
    | .import i => some i.machine).elim (.error "no machine") .ok

/-- Code, constants, data and then storage without contents. -/
private def rank (s : Section) : Nat :=
  if s.flags &&& 0x20 != 0 then 0 else if s.flags &&& 0x80000000 == 0 then 1 else if s.data.isEmpty then 3 else 2

private def splitName (name : String) : String × String :=
  match name.splitOn "$" with
  | out::rest => (out,"$".intercalate rest)
  | [] => (name,"")

def arrange (base : Nat) (r : Resolved) (live : Array (Piece × Section)) : Result Image := do
  let m ← machine r
  let mut commons := []
  for g in r.table.globals do
    if let some ⟨f,k,.common n⟩ := g.chosen then commons := (f,k,n) :: commons
  -- Pieces of one output section are sorted by the text after the `$`.
  let key := fun (_,s) => let (out,part) := splitName s.name; (rank s,out,part)
  let sorted := live.toList.mergeSort fun a b =>
    let (n,x,p) := key a
    let (k,y,q) := key b
    decide (n < k) || n == k && (decide (x < y) || x == y && decide (p ≤ q))
  let storage := commons.reverse
  let align := fun n => min 32 (2^n.log2)
  -- Each kind of section starts on a new page.
  let mut last := 0
  let mut sizes := []
  for (_,s) in sorted do
    let own := s.align.getD (if m == .i386 then 4 else 16)
    sizes := (s.size,if rank s != last then max own 4096 else own) :: sizes
    last := rank s
  let start := 4096
  let spans := (place start (sizes.reverse ++ storage.map fun (_,_,n) => (n,align n))).toArray
  let mut placed := #[]
  let mut sections := {}
  let mut addresses := {}
  for ((p,s),i) in sorted.zipIdx do
    let addr := spans[i]!.1
    sections := sections.insert p addr
    let mut fields := []
    for q in s.fixups do
      match Reloc.entry .gnu m q.kind with
      | .none => pure ()
      | .refused reason => throw s!"{s.name}: relocation {q.kind}: {reason}"
      | .rule rule => fields := (q.offset,rule.field.width) :: fields
    placed := placed.push ⟨some p,(splitName s.name).1,addr,s.size,s.data,fields⟩
  for ((f,k,n),i) in storage.zipIdx do
    let addr := spans[sorted.length+i]!.1
    addresses := addresses.insert (f,k) addr
    placed := placed.push ⟨none,".bss",addr,n,.empty,[]⟩
  return ⟨base,r,start,stop start spans.toList-start,placed,sections,addresses⟩

/-- The address that a definition gives a name. -/
def Image.address (x : Image) (d : Nat × Nat) : Result Reloc.Target :=
  match x.resolved.files[d.1]! with
  | .import i => .error s!"{i.symbol} comes from {i.library}, which needs a loader"
  | .object o =>
    let s := o.symbols[d.2]!
    match s.location with
    | .absolute => .ok {rva := (s.value : Int)-x.base, absolute := true}
    | .common => match x.commons[d]? with
      | some a => .ok {rva := a}
      | none => .error s!"{s.name} has no storage"
    | .inside n => match x.sections[(d.1,n)]? with
      | some a => .ok {rva := a+s.value}
      | none => .error s!"{s.name} is in the discarded section {(o.sections[n]!).name}"
    | _ => .error s!"undefined symbol {s.name}"

/-- Apply the relocations of one section. A missing weak symbol is at
address zero. -/
private def relocate (x : Image) (m : Machine) (b : ByteArray) (p : Placed) : Result ByteArray := do
  let some (f,n) := p.piece | return b
  let .object o := x.resolved.files[f]! | return b
  let s := o.sections[n]!
  label s!"{o.path}: {s.name}" do
    let mut b := b
    for q in s.fixups do
      let .rule rule := Reloc.entry .gnu m q.kind | continue
      let target ← match x.resolved.definition f q.target with
        | some d => x.address d
        | none => pure {rva := -(x.base : Int), absolute := true}
      let old ← field s.data q.offset rule.field.width
      let new ← label (o.symbols[q.target]!).name (rule.apply ⟨x.base,p.addr+q.offset⟩ target q.addend old)
      b ← put b (p.addr-x.start+q.offset) (le rule.field.width new)
    return b

def Image.write (x : Image) : Result ByteArray := do
  let m ← machine x.resolved
  let blank : ByteArray := ⟨Array.replicate x.size 0⟩
  x.placed.foldlM (relocate x m)
    (← puts blank (x.placed.toList.filterMap fun p => if p.data.isEmpty then none else some (p.addr-x.start,p.data)))

/-- What a finished image has to be. -/
structure Facts (x : Image) (b : ByteArray) : Prop where
  size : b.size = x.size
  /-- No two pieces share memory. -/
  apart : separate x.start (x.placed.toList.map fun p => (p.addr,p.size)) = true
  /-- Every piece is there, apart from its relocated fields. -/
  copied : ∀ p ∈ x.placed.toList, p.data.isEmpty = false →
    (wipe (b.extract (p.addr-x.start) (p.addr-x.start+p.data.size)) p.fields).data = (wipe p.data p.fields).data

/-- Only bytes that pass the check leave the linker. -/
def Image.emit (x : Image) : Result {b : ByteArray // Facts x b} := do
  let b ← x.write
  let size ← need _ "wrong size"
  let apart ← need _ "sections overlap"
  let copied ← need _ "contents were changed"
  return ⟨b,size.down,apart.down,copied.down⟩

theorem spans_apart {x : Image} {b : ByteArray} (h : Facts x b) :
    x.placed.toList.Pairwise fun p q => p.addr+p.size ≤ q.addr :=
  List.pairwise_map.mp (separate_apart h.apart).2

/-- An input byte outside the relocated fields reaches the image unchanged. -/
theorem byte_exact {x : Image} {b : ByteArray} (h : Facts x b) {p : Placed} (mem : p ∈ x.placed.toList)
    (stored : p.data.isEmpty = false) {j : Nat} (out : ∀ f ∈ p.fields, j < f.1 ∨ f.1+f.2 ≤ j) :
    (b.extract (p.addr-x.start) (p.addr-x.start+p.data.size)).data[j]? = p.data.data[j]? := by
  rw [← wipe_outside _ _ _ out,h.copied p mem stored,wipe_outside _ _ _ out]

/-- Copies of COMDAT groups and weak names compete as in LLD with `/lldmingw`, which takes objects of all compilers. -/
def link (base : Nat) (collect : Bool) (inputs : List Input) (roots : List String) : Result Image := do
  let r ← Resolved.run {inputs, includes := roots, weaks := .defined}
  if let name::_ := r.table.undefined then throw s!"undefined symbol {name}"
  arrange base r (r.live collect)

end PeLink.Flat
