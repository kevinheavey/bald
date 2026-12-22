import LinkReferenceDynamicLibc
import LinkReferenceDynamicCodeGroups

/-! Bind C++ or Rust exception metadata across regular objects. Check every
pointer group in its original file before selecting the first copy.
Each retained LSDA names the same winning pointer as its PC32 field. -/
namespace LinkReference.Dynamic.Exceptions
open LinkObjects Relr.Elf Relr.Elf.Objects

structure Contribution where
  file : Batch.ObjectFile
  slots : List Slot
  records : List Record
  classes : List Rtti.Node
  groups : List LinkResolve.Group

def Slot.inFile (i : Nat) (s : Slot) := {s with id := s.id + LinkIndex.stride * i}

def codeIn (i : Nat) (r : Frames.Record) := {r with code := r.code + LinkIndex.stride * i}

def Record.inFile (i : Nat) (r : Record) : Record :=
  {r with
    frame := codeIn i r.frame, table := r.table + LinkIndex.stride * i,
    types := r.types.map fun t => {t with slot := t.slot.inFile i}}

def hasTable (b : ByteArray) (f : FileInfo) : Except String Bool := do
  let some strings := f.sections[sectionNames b]? | throw "missing section names"
  need (strings.kind == 3) "expected section name table"
  for s in f.sections do
    if s.flags &&& 2 == 0 || s.size == 0 then continue
    let name ← nameAt b strings (number b (number b 40 8+64*s.index) 4)
    if isExceptionTable name then return true
  return false

def contribution (runtime : Language) (files : List ByteArray) (i : Nat) (b : ByteArray) :
    Except String Contribution := do
  let f ← readInfoAs 8 1 b
  -- The chosen library authorizes Rust imports. The actual DW.ref
  -- and its relocation still have to match the selected personality.
  let lang := if f.symbols.any (fun s => s.name == runtime.reference && s.sect != 0) then
    runtime else Language.cxx
  let table ← hasTable b f
  if !table && !f.sections.any (·.kind == 17) then return ⟨← Batch.read files i b true,[],[],[],[]⟩
  if !table then inspectSections b f
  for s in f.sections do Batch.validateTable b f s
  let original ← metadata 0 b .runtime f
  let ds ← Rtti.read b f original
  let ts ← Vtables.validate b f original ds
  let groups ← CodeGroups.read b f original i ts
  need (!lang.rustStd || ds.isEmpty) "unexpected class in Rust object"
  let classes := ds.map (Rtti.Node.inFile i)
  let checked := 2*ds.length+groups.length
  if !table then return ⟨← Batch.read files i b true checked,[],[],classes,groups⟩
  let (u,some e) ← read lang b f true checked | throw "missing exception input"
  let md ← metadata i b .runtime f
  need (u.parts.all fun p => page % max 1 p.alignment == 0 && p.block.markers.isEmpty)
    "unsupported exception alignment or marker"
  need (e.slots.all fun slot => f.symbols.all fun s => s.binding == 0 ||
    s.sect != slot.id || s.name == slot.reference) "unexpected exception pointer alias"
  let ps := u.parts.map fun p =>
    {p with block := ⟨md.object,p.block.id + LinkIndex.stride * i,[],false,false,[],none⟩, flags := p.flags &&& 0x407}
  let file : Batch.ObjectFile := ⟨b,f,md.object,ps,e.plain.map (codeIn i),[],[]⟩
  return ⟨file,e.slots.map (Slot.inFile i),e.records.map (Record.inFile i),classes,groups⟩

def winner (slots : List Slot) (s : Slot) :=
  (slots.find? (·.reference == s.reference)).getD s

def chosen (slots : List Slot) := slots.filter fun s => winner slots s == s

def bindTypes (slots : List Slot) (r : Record) : Record :=
  {r with types := r.types.map fun t => {t with slot := winner slots t.slot}}

/-- Coalesce validated indirections and class descriptors. Preserve
indices in the original symbol table so incoming relocation symbol
numbers remain valid, even in a file which loses all its groups. -/
def select (slots : List Slot) (classes : List Rtti.Node) (removed : List Nat)
    (i : Nat) (c : Contribution) : Except String Batch.ObjectFile := do
  need ((Batch.globals c.file).all fun s => !slots.any (·.reference == s.name) ||
    c.slots.any (fun t => t.reference == s.name && t.id == s.sect + LinkIndex.stride * i))
    "unexpected definition of exception reference"
  need ((Batch.globals c.file).all fun s => s.sect == 0 || classes.all fun d =>
    (s.name != d.name && s.name != Rtti.spelling d.name) ||
    c.classes.any (fun n => n.name == d.name && n.ids.contains (s.sect + LinkIndex.stride * i)))
    "conflicting class definition"
  let discarded := (c.classes.filter fun d => !classes.contains d).flatMap Rtti.Node.ids
  let shared := (c.slots.filter fun s => winner slots s != s).map (·.id)
  let lost := (removed.filter (· / LinkIndex.stride == i)) ++ discarded ++ shared
  let ps := c.file.parts.filter fun p => !lost.contains p.block.id
  return {c.file with
    parts := ps, frames := CodeGroups.frames removed c.file.frames,
    discarded := lost.map (· % LinkIndex.stride)}

/-- Place all plain records first and one nonempty group per
personality in first-use order. Each size is the stream end before
the terminator, and the next group's origin. -/
def byLanguage (slots : List Slot) (records : List Record) :
    List Language → Nat → List Frames.Record → Except String (List Input)
  | [], _, _ => pure []
  | lang::langs, off, plain => do
    let [ref] := slots.filter (·.reference == lang.reference)
      | throw "missing or duplicate personality pointer"
    need (ref.target == lang.personality) "inconsistent personality reference"
    let x := grouped lang [] [ref] plain (records.filter (·.language == lang)) off
    return x :: (← byLanguage slots records langs x.size [])

def groupInputs (slots : List Slot) (plain : List Frames.Record) (records : List Record) :=
  byLanguage slots records (records.map Record.language).eraseDups 0 plain

def collect (lang : Language) (objects : List ByteArray) :
    Except String (List Batch.ObjectFile × List Input × List Rtti.Node) := do
  let cs ← objects.indexed.mapM fun (i,b) => contribution lang objects i b
  let slots := cs.flatMap Contribution.slots
  let classes ← Rtti.validate (cs.flatMap Contribution.classes)
  let groups := cs.flatMap Contribution.groups
  let all := cs.flatMap Contribution.records
  need (all.all (CodeGroups.connected groups)) "inconsistent COMDAT frame and exception table"
  let removed := LinkResolve.losers [] groups
  if slots.isEmpty && classes.isEmpty && groups.isEmpty then return (cs.map Contribution.file,[],[])
  let files ← cs.indexed.mapM fun (i,c) => select slots classes removed i c
  if slots.isEmpty then return (files,[],classes)
  need (decide (slots.map Slot.id).Nodup &&
    slots.all (fun s => (winner slots s).target == s.target)) "inconsistent exception references"
  let plain := files.flatMap Batch.ObjectFile.frames
  let records := (CodeGroups.exceptional removed all).map (bindTypes slots)
  return (files,← groupInputs (chosen slots) plain records,classes)

/-- The personality relocations precede ordinary requests in CIE order. -/
def order (j : Job) (es : List Input) : Except String Job := do
  let mut rest := j.pointers
  let mut head := []
  for e in es do
    if e.language == .staticRust then continue
    let (matchesLang,others) := rest.partition fun r =>
      j.imports[r.sym-1]?.any (·.name == e.language.personality)
    let [r] := matchesLang | throw "expected one personality reference"
    head := r :: head
    rest := others
  return {j with pointers := head.reverse ++ rest}

end LinkReference.Dynamic.Exceptions
