import SystemLinkImage

/-! Write the file described by an image. -/
namespace SystemLink
open Std
open CoreLink.Patch (put)

/-- The number of the first list that has each key, counted from `i`. `LinkFirst.owners` is a function, and the compiler would build its table for each key. -/
private def firstWith [BEq κ] [Hashable κ] : List (List κ) → Nat → HashMap κ Nat → HashMap κ Nat
  | [], _, m => m
  | ks::rows, i, m => firstWith rows (i+1) (ks.foldl (·.insertIfNew · i) m)

private theorem inserted [BEq κ] [Hashable κ] [LawfulBEq κ] [LawfulHashable κ] (ks : List κ) (i : Nat) (m : HashMap κ Nat) (q : κ) :
    (ks.foldl (·.insertIfNew · i) m)[q]? = m[q]?.or (if ks.any (· == q) then some i else none) := by
  induction ks generalizing m with
  | nil => simp
  | cons k ks ih =>
    rw [List.foldl_cons,ih,HashMap.getElem?_insertIfNew]
    by_cases same : k = q
    · subst same
      cases h : m[k]? with
      | none =>
        have out : ¬k ∈ m := by simpa using h
        simp [out]
      | some v =>
        have mem : k ∈ m := by rw [HashMap.mem_iff_isSome_getElem?,h]; rfl
        simp [mem]
    · simp [same]

private theorem firstWith_get [BEq κ] [Hashable κ] [LawfulBEq κ] [LawfulHashable κ] (rows : List (List κ)) (i : Nat) (m : HashMap κ Nat) (q : κ) :
    (firstWith rows i m)[q]? = m[q]?.or ((rows.findIdx? (·.any (· == q))).map (·+i)) := by
  induction rows generalizing i m with
  | nil => simp [firstWith]
  | cons ks rows ih =>
    rw [firstWith,ih,inserted,Option.or_assoc,List.findIdx?_cons]
    cases ks.any (· == q) with
    | true => simp
    | false => simp [Function.comp_def,Nat.add_assoc,Nat.add_comm 1]

namespace Image
variable (x : Image)

/-- The PLT entries. -/
private def stubs : ByteArray :=
  join ((List.range (x.plan.calls.size+x.plan.resolvers.size)).map fun i => Plt.entry x.plt x.machine (x.stub i) (x.jumpSlot i) ((x.plan.calls[i]?).any x.plan.distant))

/-- An address or offset as a GOT entry. -/
private def slot (v : Int) : ByteArray := x.machine.store x.machine.slot (v % 2^(8*x.machine.slot)).toNat

/-- Where a relocation has no addend of its own, the entry holds it. -/
private def got : ByteArray :=
  join (x.plan.slots.toList.flatMap fun (s,k,n) =>
    let (stored,actions) := x.plan.entry s k n
    let held := fun (i : Nat) => if !x.machine.inPlace then none else actions.find? fun a =>
      a.spot == .table (n + i - if s == .descriptor then x.machine.descriptorAddend/x.machine.slot else 0) &&
        (s != .descriptor || i == x.machine.descriptorAddend/x.machine.slot)
    stored.zipIdx.map fun (a,i) => x.slot (x.amount (((held i).map (·.addend)).getD a)))

/-- Until a function is bound, its slot leads back to the loader. -/
private def slots : ByteArray :=
  join ([x.slot (x.layout.addr ".dynamic")] ++ List.replicate (x.machine.slotHeader-1) (x.slot 0) ++
    (List.range x.plan.calls.size).map (fun i => x.slot (Plt.unbound x.plt x.machine i)) ++
    x.plan.resolvers.toList.map fun k => x.slot (x.defined k))

/-- The output section that holds section `n` of file `f`. -/
private def owner (f n : Nat) : Option Nat :=
  x.layout.sections.findIdx? fun s => s.pieces.any fun (a,_) =>
    let atom := x.plan.atoms[a]!
    atom.file == f && atom.data.index == n

/-- The same for all sections, for a table with many symbols. -/
private def owners : HashMap (Nat × Nat) Nat :=
  firstWith (x.layout.sections.toList.map fun s => s.pieces.toList.map fun (a,_) => let atom := x.plan.atoms[a]!; (atom.file,atom.data.index)) 0 {}

private theorem owners_get : (fun f n => x.owners[(f,n)]?) = x.owner := by
  funext f n
  unfold owners owner
  generalize x.layout.sections = sections
  obtain ⟨sections⟩ := sections
  rw [firstWith_get,List.findIdx?_toArray,List.findIdx?_map]
  simp only [← Array.any_toList,Function.comp_def,List.any_map,HashMap.getElem?_empty,Option.none_or,Nat.add_zero,Option.map_id']
  rfl

/-- The number of the section header holding an address of this row. -/
private def header (owner : Nat → Nat → Option Nat) (r : Row) : Nat :=
  if !r.defined then 0 else
    let within := fun (a : Nat) => (x.layout.sections.findIdx? fun s => s.addr ≤ a && a < s.addr+s.size)
    let find := fun (name : String) => (x.layout.at_[name]?).getD 0 + 1
    match r.source with
    | .none => 0
    | .version => 0xfff1
    | .copy n => find (if (x.copyOffsets[n]!).1 then ".dynrelro" else ".dynbss")
    | .key k =>
      match x.plan.place k with
      | .absolute _ | .layout false => 0xfff1
      | .inside f n _ =>
        ((owner f n).or (within (x.value r))).elim 0xfff1 (·+1)
      -- A label can be the end of the last section.
      | .layout true => (within (x.value r)).getD (x.layout.sections.size-1) + 1
      | _ => 0xfff1

private def symbolsWith (owner : Nat → Nat → Option Nat) : ByteArray :=
  join (x.tables.rows.toList.map fun r =>
    join (x.machine.format.writeSymbol ((x.tables.stringAt[r.name]?).getD 0) (r.binding*16+r.kind) r.visibility
      (x.header owner r) (x.value r) r.size))

private def symbols : ByteArray := x.symbolsWith x.owner

private def symbolsOnce : ByteArray :=
  let owners := x.owners
  x.symbolsWith fun f n => owners[(f,n)]?

@[csimp] private theorem symbols_once : @symbols = @symbolsOnce := by
  funext x
  unfold symbols symbolsOnce
  rw [← owners_get]

private def rela (es : Array Entry) : ByteArray :=
  let w := x.machine.word
  let le := x.machine.store
  join (es.toList.map fun e =>
    join ([le w e.site,le w (x.machine.format.joinInfo e.row e.code)] ++ if x.machine.inPlace then [] else [le w e.addend]))

private def property : ByteArray :=
  let le := x.machine.store
  let rows := properties x.plan
  join ([le 4 4,le 4 (rows.map fun r => propertySize x.machine r.1).sum,le 4 5,plain "GNU",le 1 0] ++ rows.map fun (k,v) =>
    let n := LinkProperty.width k
    join [le 4 (k%2^32),le 4 n,if n == 0 then .empty else le x.machine.word v])

/-- Contents of the sections made by the linker. -/
def syntheticData (name : String) : Option ByteArray :=
  let w := x.machine.word
  let le := x.machine.store
  match name with
  | ".interp" => x.plan.options.interp.map fun s => s.toUTF8.push 0
  | ".note.gnu.property" => some x.property
  | ".note.gnu.build-id" => x.plan.options.buildId.map fun n =>
    join [le 4 4,le 4 n,le 4 3,plain "GNU",le 1 0,le n 0]
  | ".gnu.hash" => some (x.tables.gnu x.machine)
  | ".hash" => some (x.tables.sysv x.machine)
  | ".dynsym" => some x.symbols
  | ".dynstr" => some x.tables.strings
  | ".gnu.version" => some x.tables.versions
  | ".gnu.version_d" => some x.tables.defs
  | ".gnu.version_r" => some x.tables.needs
  | ".rela.dyn" => some (x.rela x.explicit)
  | ".relr.dyn" =>
    let words := x.compact
    some (join (words.map (le w) ++ List.replicate (x.layout.size name/w-words.length) (le w 1)))
  | ".rela.plt" => some (x.rela x.jumps)
  | ".plt" => some (Plt.lazy x.plt x.machine)
  | ".plt.sec" => some x.stubs
  | ".dynamic" => some (join (x.dynamic.map fun (t,v) => le w t ++ le w v))
  | ".got" => some x.got
  | ".got.plt" => some x.slots
  -- The records are written once their code addresses are known.
  | ".eh_frame_hdr" => some ⟨Array.replicate (x.layout.size name) 0⟩
  | ".sframe" => do
    let t ← x.plan.traces.toOption.bind id
    return t.encode x.machine (x.layout.addr name) x.plan.link.source.files fun k =>
      let s := x.plan.link.source.files[k.file]!.symbols[k.symbol]!
      (((match s.location with
        | .inside n => (x.layout.located[(k.file,n)]?).getD 0
        | _ => 0 : Nat) : Int) + s.value + k.addend).toNat
  -- Storage for copies is empty, and the unwinder stops at a zero word.
  | ".dynbss" | ".dynrelro" | ".eh_frame.end" => some ⟨Array.replicate (x.layout.size name) 0⟩
  | _ => none

/-- An input relocation with its field and value. -/
structure Field where
  atom : Nat
  reloc : Reloc
  rule : Rule
  addr : Nat
  value : Int

def fieldOf (atom : Nat) (r : Reloc) (rule : Rule) : Field :=
  let a := x.plan.atoms[atom]!
  let p := x.layout.atoms[atom]! + r.offset
  let key := x.plan.link.key a.file
  -- A call of an absent weak function continues with the next instruction. The
  -- program tests the address first, so x86-64 linkers can store any distance.
  let absent := rule.value == .branch && ![.x86,.x32,.i386].contains x.machine && x.plan.place (key r.symbol) == .missing &&
    !x.callAt.contains (key r.symbol)
  let meaning := x.meaning (key r.symbol)
  let meaning := if absent then {meaning with branch := p+rule.width} else meaning
  let less := (r.less.map fun s => x.symbol (key s)).getD 0
  -- The loader adds the address of the symbol to what the field holds.
  let bare := x.machine.inPlace && rule.pointer x.machine.word && a.data.writes &&
    x.plan.dynamic (key r.symbol)
  let meaning := if bare then {meaning with symbol := 0} else meaning
  ⟨atom,r,rule,p,reduce rule.fit (rule.value.compute {meaning with less} r.addend
    (x.layout.atoms[atom]! + r.base.getD r.offset)) x.machine.word⟩

/-- Every field that input relocations write, in input order. -/
def fields : Array Field := Id.run do
  let mut out := #[]
  for i in [:x.plan.atoms.size] do
    for r in x.plan.atoms[i]!.data.relocs do
      if let some rule := x.machine.rule r.code then out := out.push (x.fieldOf i r rule)
  return out

private def segmentTable : ByteArray :=
  join (x.layout.segments.toList.map fun s =>
    join (x.machine.format.writeProgram ⟨s.kind,s.flags,s.offset,s.addr,s.load,s.filesz,s.memsz,s.align⟩))

private def link (name : String) : Nat × Nat :=
  let find := fun (n : String) => ((x.layout.at_[n]?).map (·+1)).getD 0
  match name with
  | ".dynsym" => (find ".dynstr",1)
  | ".gnu.hash" | ".hash" | ".gnu.version" | ".rela.dyn" => (find ".dynsym",0)
  | ".gnu.version_d" => (find ".dynstr",x.tables.defCount)
  | ".gnu.version_r" => (find ".dynstr",x.tables.needCount)
  | ".dynamic" => (find ".dynstr",0)
  | ".rela.plt" => (find ".dynsym",find ".got.plt")
  | _ => (0,0)

/-- Section names and headers follow the loaded part of the file. -/
private def directory : ByteArray × Nat := Id.run do
  let le := x.machine.store
  let w := x.machine.word
  let mut names := le 1 0
  let mut rows := [le x.machine.format.section_ 0]
  for s in x.layout.sections do
    let (link,info) := x.link s.name
    let flags := if s.name == ".rela.plt" then s.flags ||| 0x40 else s.flags
    rows := join [le 4 names.size,le 4 s.kind,le w flags,le w s.addr,le w s.offset,
      le w s.size,le 4 link,le 4 info,le w s.align,le w s.stride] :: rows
    names := (names ++ plain (x.machine.spell s.name)).push 0
  let at_ := x.layout.fileEnd
  rows := join [le 4 names.size,le 4 3,le w 0,le w 0,le w at_,le w (names.size+10),le 4 0,le 4 0,le w 1,le w 0] :: rows
  names := (names ++ plain ".shstrtab").push 0
  let pad := alignUp (at_+names.size) 8 - (at_+names.size)
  return (names ++ join (List.replicate pad (le 1 0)) ++ join rows.reverse,at_+names.size+pad)

def flags : Nat := x.plan.link.source.flags.getD 0

private def fileHeader (sections : Nat) : ByteArray :=
  let n := x.layout.sections.size+2
  let f := x.machine.format
  let w := x.machine.word
  let le := x.machine.store
  -- Unique symbols and indirect functions are GNU extensions.
  let gnu := x.tables.rows.any fun r => r.binding == 10 || r.kind == 10
  join [⟨(f.ident ++ [if gnu || !x.plan.resolvers.isEmpty then 3 else 0]).toArray⟩,le 8 0,
    le 2 (x.plan.options.fileType ((x.layout.segments.toList.filter (·.kind == 1)).map (·.addr))),le 2 x.machine.code,le 4 1,le w x.entryPoint,le w f.header,le w sections,
    le 4 x.flags,le 2 f.header,le 2 f.program,le 2 x.layout.segments.size,le 2 f.section_,le 2 n,le 2 (n-1)]

/-- Harmless instructions of this total length. -/
private def gap (n : Nat) : ByteArray :=
  let one := x.machine.nop
  ⟨Array.ofFn (n := n) fun i => (one[i.val % one.length]?.getD 0).toUInt8⟩

/-- Lay out the copied input bytes, then apply every relocation. -/
private def body : Result ByteArray := do
  let l := x.layout
  let mut b : ByteArray := ⟨Array.replicate l.fileEnd 0⟩
  for s in l.sections do
    if s.zero then continue
    if s.flags &&& 4 != 0 && !s.pieces.isEmpty then
      -- Execution can run through a gap, as between parts of .init.
      b ← put b s.offset (x.gap s.size)
    for (name,off,size) in s.made do
      let some data := x.syntheticData name | throw s!"missing contents of {name}"
      require (data.size == size) s!"wrong size of {name}"
      b ← put b (s.offset+off) data
    for (off,data) in s.data do b ← put b (s.offset+off) data
    for (a,off) in s.pieces do
      let c := x.plan.atoms[a]!.data
      let data := if c.zero then ⟨Array.replicate c.size 0⟩ else c.data
      b ← put b (s.offset+off) data
  for f in x.fields do
    require (f.rule.holds f.value) <|
      let a := x.plan.atoms[f.atom]!
      s!"{x.plan.link.source.files[a.file]!.path}: relocation type {f.reloc.code} against " ++
        s!"{x.plan.label (x.plan.link.key a.file f.reloc.symbol)} is out of range"
    let at_ := l.offsets[f.atom]!+f.reloc.offset
    b ← put b at_ (x.machine.store f.rule.width (f.rule.insert (x.machine.read b at_ f.rule.width) f.value))
  return b

/-- The search table is sorted by code address. Offsets are relative to
it. It has no rows for empty functions. If only a relocation showed that
one is empty, there is space left behind the rows. -/
def frameHeader (b : ByteArray) : Result ByteArray := do
  let l := x.layout
  require (l.has ".eh_frame") "missing .eh_frame"
  let at_ := l.addr ".eh_frame"
  let start := l.addr ".eh_frame_hdr"
  let rows ← Frames.index b (l.offset ".eh_frame") at_ (l.size ".eh_frame") x.machine
  let rows := (rows.toList.filter (·.size != 0)).mergeSort fun a b => decide (a.code ≤ b.code)
  let le := x.machine.store
  let rel := fun (a base : Nat) => le 4 (((a : Int)-base) % 2^32).toNat
  require (rows.all fun r => CoreLink.Patch.Fit.signed.holds 4 ((r.code : Int)-start)) "code is too far from .eh_frame_hdr"
  let table := join ([⟨#[1,0x1b,0x03,0x3b]⟩,rel at_ (start+4),le 4 rows.length] ++
    rows.map fun r => rel r.code start ++ rel r.record start)
  return table ++ ⟨Array.replicate (l.size ".eh_frame_hdr"-table.size) 0⟩

/-- The loaded part with its section headers. The build ID is still zero. -/
def write : Result ByteArray := do
  let l := x.layout
  let mut b ← x.body
  if l.has ".eh_frame_hdr" then
    let data ← x.frameHeader b
    require (data.size == l.size ".eh_frame_hdr") "wrong size of .eh_frame_hdr"
    b ← put b (l.offset ".eh_frame_hdr") data
  let (tail,at_) := x.directory
  b ← put b 0 (x.fileHeader at_ ++ x.segmentTable)
  b := b ++ tail
  return b

end Image
end SystemLink
