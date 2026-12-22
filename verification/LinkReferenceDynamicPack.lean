import LinkReferenceDynamicArrays
import LinkReferenceDynamicPatch
import LinkReferencePacking

/-! Place multiple x86-64 ET_REL contributions in dynamic output sections.
The section number in one input never identifies a section in another.
Keep the original identities through frame indexing and relocation. -/
namespace LinkReference.Dynamic.Batch
open Relr.Elf Relr.Elf.Objects

structure ObjectFile where
  data : ByteArray
  info : FileInfo
  owner : LinkResolve.Object
  parts : List LinkObjects.Part
  frames : List Frames.Record
  discarded : List Nat := []
  -- Only verified, unreferenced LLVM type cells may lose a relocation
  -- while the containing section remains allocated.
  omitted : List Nat := []

def ObjectFile.rows (f : ObjectFile) (s : Section) :=
  (LinkObjects.rowOffsets f.info s).filter fun row => !f.omitted.contains row

def family (p : LinkObjects.Part) :=
  if let some k := LinkArrays.family p.name then Callbacks.label k else
  if isExceptionTable p.name then ".gcc_except_table" else
  if LinkObjects.isTls p.flags then (if p.zeroFill then ".tbss" else ".tdata") else
  if p.zeroFill then ".bss" else
    if p.flags == 6 then ".text" else if p.flags == 3 then dataLabel p.name else ".rodata"

private def named (name : Name) (base : String) :=
  name == ascii base || (ascii (base ++ ".")).isPrefixOf name

/-- A split startup contribution consists entirely of near calls.
Each has a distinct complete RELA field. The caller supplies the
stack adjustment and return once, around all fragments. -/
def startupCalls (b : ByteArray) (f : FileInfo) (s : Section) :=
  let rows := LinkObjects.rowOffsets f s
  s.size > 0 && s.size == 5 * rows.length &&
    !f.symbols.any (fun d => d.sect == s.index && d.info != 3) &&
    rows.indexed.all fun (i,p) =>
      number b p 8 == 5*i+1 && number b (s.start+5*i) 5 == 0xe8 &&
      [2,4].contains (number b (p+8) 4) &&
      f.symbols[number b (p+12) 4]?.any (fun d =>
        d.sect != s.index && (if d.info == 3 then
          f.symbols.any (fun a => a.sect == d.sect && a.kind == 2 &&
            (a.value : Int) == d.value + LinkLayout.signed64 (number b (p+16) 8) + 4)
        else number b (p+16) 8 == 2^64-4))

/-- Read the allocation attributes independently of the dynamic relocation
kinds. Uniform fixed-width or terminated string pools can be kept whole. -/
def payload (idx : Nat) (b : ByteArray) (f : FileInfo) (md : LinkObjects.Metadata)
    (s : Section) (name : Name) : Except String LinkObjects.Part := do
  let off := number b 40 8 + 64*s.index
  let a := max 1 (number b (off+48) 8)
  if LinkObjects.isTls s.flags then
    let zero := s.kind == 8
    need ((s.flags == 0x403 || s.flags == 0x200403) && page % a == 0 &&
      ((zero && named name ".tbss") || (s.kind == 1 && named name ".tdata")) &&
      (LinkObjects.rowOffsets f s).isEmpty) "unsupported TLS contribution"
    return ⟨⟨md.object,s.index + LinkIndex.stride * idx,[],false,false,[],none⟩,s.size,0x403,zero,name,a,[],s.stride,[],false,none⟩
  let flags := s.flags &&& 7
  let routine := LinkObjects.startup name s.flags
  if routine then
    need (startupCalls b f s) "invalid startup call fragment"
  let supported := routine || (flags == 3 && named name ".data") ||
    (flags == 6 && named name ".text") || (flags == 2 && named name ".rodata")
  let zero := s.kind == 8 && flags == 3 && named name ".bss"
  let array := LinkArrays.valid name s.kind s.flags s.size s.stride a
  need (((s.kind == 1 && supported) || zero || array) && page % a == 0 &&
    LinkObjects.flagsOk .reference b f s) "expected ordinary .text, .rodata, .data, .bss, startup calls or callback array"
  return ⟨⟨md.object,s.index + LinkIndex.stride * idx,[],false,false,[],none⟩,s.size,flags,zero,name,if array then 8 else a,[],s.stride,[],false,none⟩

def validateTable (b : ByteArray) (f : FileInfo) (s : Section) : Except String Unit := do
  need (s.kind != 9) "unsupported REL table"
  if s.kind == 4 then
    let some t := f.sections[s.info]? | throw "missing RELA target"
    need (s.stride == 24 && s.size%24 == 0 && s.link == f.table &&
      ((t.kind != 8 && t.size > 0) || s.size == 0)) "expected allocated RELA target"
    if t.flags &&& 2 == 0 then
      let some strings := f.sections[sectionNames b]? | throw "missing debug section name"
      let name ← nameAt b strings (number b (number b 40 8+t.index*64) 4)
      need (t.flags == 0 && t.kind == 1 && s.flags &&& 2 == 0 &&
        (ascii ".debug_").isPrefixOf name) "expected allocated RELA target"

/-- The ELF group reader checks the signature and section bounds.
Check the reciprocal SHF_GROUP flags and keep a grouped relocation
table with its target. Member ids already contain the input ordinal. -/
def validGroups (f : FileInfo) (idx : Nat) (groups : List LinkResolve.Group) : Bool :=
  let id := fun n => n + LinkIndex.stride * idx
  let members := groups.flatMap LinkResolve.Group.sections
  decide members.Nodup && f.sections.all fun s =>
    let group := groups.find? (fun g => g.sections.contains (id s.index))
    (s.flags.testBit 9 == group.isSome) &&
    (group.isNone || (s.kind != 17 && (s.flags.testBit 1 || s.kind == 4))) &&
    (s.kind != 4 || group == groups.find? (fun g => g.sections.contains (id s.info)))

/-- COMDAT selection precedes both GC and layout. Eliminating a code
contribution removes the FDE for that contribution as well. -/
def dropGroups (lost : List Nat) (f : ObjectFile) : ObjectFile :=
  let dropped := f.parts.filter fun p => lost.contains p.block.id
  {f with parts := f.parts.filter fun p => !lost.contains p.block.id
          frames := f.frames.filter fun r => !lost.contains r.code
          discarded := f.discarded ++ dropped.map (·.block.id % LinkIndex.stride)}

def competingGroups (files : List ObjectFile) := files.flatMap (·.owner.groups)

def selectGroups (files : List ObjectFile) :=
  files.map (dropGroups (LinkResolve.losers [] (competingGroups files)))

def read (files : List ByteArray) (idx : Nat) (b : ByteArray) (tls : Bool := false)
    (checkedGroups : Nat := 0) : Except String ObjectFile := do
  let f ← readInfoAs 8 1 b
  let md ← LinkObjects.metadata idx b (if tls then .runtime else .reference) f (allowIfunc := true)
  if tls then
    need (md.object.sectionGroups.length == checkedGroups) "unsupported relocation or group"
  else
    need (validGroups f idx md.object.sectionGroups) "invalid dynamic section group"
  let mut parts := []
  let mut frames := []
  for s in f.sections do
    validateTable b f s
    let name ← nameAt b md.strings (number b (number b 40 8+64*s.index) 4)
    if name == ascii ".note.GNU-stack" then
      need (s.flags == 0 && s.size == 0) "unsupported stack request"
    if s.size == 0 || s.flags &&& 2 == 0 then continue
    if LinkProperty.note s name then continue
    need (tls || !LinkObjects.isTls s.flags) "unexpected TLS in ordinary object"
    if LinkObjects.isUnwind name then
      let some (part,_) ← LinkObjects.readPart idx b .runtime f md s | throw "empty unwind section"
      frames := (← Frames.read files part) :: frames
    else
      parts := (← payload idx b f md s name) :: parts
  return ⟨b,f,md.object,parts.reverse,frames.reverse.flatten,[],[]⟩

structure Group where
  piece : Piece
  slots : List Packing.Piece

def Group.bases (m : Map) (g : Group) : LinkPlan.Layout :=
  g.slots.map fun s =>
    let p := addr m g.piece.label + s.addr
    ⟨s.part.block.id,p,p⟩

def source (files : List ObjectFile) (part : LinkObjects.Part) : Except String (List Nat) := do
  let id := part.block.id
  let some f := files[id / LinkIndex.stride]? | throw "missing input file"
  let some s := f.info.sections[id % LinkIndex.stride]? | throw "missing input section"
  need (s.size == part.size) "inconsistent input extent"
  return Relr.Store.read (bytes f.data) s.start s.size

def copy (files : List ObjectFile) (x : Packing.Piece) : Except String Relr.Store.Write := do
  return ⟨x.addr,← source files x.part⟩

open Relr.Store Relr.FileHistory in
def filled (n : Nat) (writes : List Write) := Relr.Store.read (queue (fun _ => 0) writes) 0 n

open Relr.Store Relr.FileHistory in
def filledArray (n : Nat) (ws : List Write) := patched (List.replicate n 0) ws

@[csimp] theorem filled_eq : filled = filledArray := by
  funext n ws
  simp only [filled,filledArray,patched,List.length_replicate]
  have eq : (fun i => (List.replicate n 0).getD i 0) = fun _ => (0 : Nat) := by
    funext i
    by_cases hi : i < n <;> simp [List.getD,hi]
  rw [eq]

def pack (files : List ObjectFile) (parts : List LinkObjects.Part) (label : String)
    (start : Nat := 0) : Except String Group := do
  let ps := parts.filter (fun p => family p == label)
  let first :: _ := ps | throw "empty dynamic section"
  let slots := Packing.place start ps []
  let n := Packing.finish start ps []
  let a := ps.foldl (fun m p => max m p.alignment) 1
  let writes ← slots.mapM (copy files)
  need (slots.all fun x => a % max 1 x.part.alignment == 0) "incompatible section alignment"
  let data := filled n writes
  let kind := LinkArrays.code (LinkArrays.family first.name)
  let sec : Section := ⟨first.block.id,kind,first.flags,0,n,0,0,0⟩
  return ⟨⟨label,sec,a,data⟩,slots⟩

def packZero (parts : List LinkObjects.Part) : Except String Group := do
  let ps := parts.filter LinkObjects.Part.zeroFill
  let first :: _ := ps | throw "empty .bss"
  let slots := Packing.place 0 ps []
  let n := Packing.finish 0 ps []
  let a := ps.foldl (fun m p => max m p.alignment) 1
  need (slots.all fun x => a % max 1 x.part.alignment == 0) "incompatible .bss alignment"
  let sec : Section := ⟨first.block.id,8,3,0,n,0,0,0⟩
  return ⟨⟨".bss",sec,a,[]⟩,slots⟩

def locate (gs : List Group) (id : Nat) : Except String (Piece × Packing.Piece) := do
  for g in gs do
    if let some x := g.slots.find? (·.part.block.id == id) then return (g.piece,x)
  throw "missing dynamic contribution"

def packGroup (files : List ObjectFile) (parts : List LinkObjects.Part) (start : Nat)
    (name : String) : Except String Group := do
  if name == ".bss" || name == ".tbss" then
    let g ← packZero (parts.filter fun p => family p == name)
    let flags := if name == ".tbss" then 0x403 else 3
    return {g with piece := {g.piece with label := name, sec := {g.piece.sec with flags}}}
  pack files parts name (if name == ".text" then start else 0)

/-- Retain the output section identity and add the aligned input offset.
One record per definition is handed to the hash and version writers. -/
def rebase (gs : List Group) (file : Nat) (s : Objects.Symbol) : Except String Objects.Symbol := do
  let (p,x) ← locate gs (s.sect + LinkIndex.stride * file)
  need (s.value < x.part.size && s.value+s.size ≤ x.part.size &&
    (if LinkObjects.isTls x.part.flags then s.kind == 6 else
      s.kind == 0 || (if p.label == ".text" then [2,10].contains s.kind else s.kind == 1)))
    "unsupported dynamic definition"
  return {s with sect := p.sec.index, value := x.addr+s.value}

end LinkReference.Dynamic.Batch
