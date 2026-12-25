import LinkReferenceStripped
import LinkReferenceNoteAudit
import LinkReferenceEmpty
import LinkReferenceLacking

/-! Static linker-defined names. Search ordinary inputs first. Only
unresolved names can become assignments, and their values are taken
from the load map after archive extraction, COMDAT selection and GC. -/
namespace LinkReference.Boundaries
open LinkObjects LinkResolve Relr.Elf

inductive Kind where
  | header | textEnd | dataEnd | bssStart | memoryEnd
  | empty (spec : EmptyArrays.Spec)
  | iplt (anchor : ArrayAnchor)

structure Symbol where
  name : SymbolName
  kind : Kind

private def named (s : String) (kind : Kind)
    (ok : let xs := LinkReserved.ascii s
          xs ≠ [] ∧ 0 ∉ xs ∧ ∀ x ∈ xs, x < 256 := by decide) : Symbol :=
  ⟨⟨LinkReserved.ascii s,ok.1,ok.2.1,ok.2.2⟩,kind⟩

/-- Freestanding C++ can pass the address of this hidden symbol to
__cxa_atexit without linking crtbegin. Like LLD, use the ELF header
as the identity of the image when no input supplies the handle. -/
def dsoHandle := named "__dso_handle" .header

def names := [dsoHandle,
  named "__ehdr_start" .header, named "__executable_start" .header,
  named "etext" .textEnd, named "_etext" .textEnd, named "__etext" .textEnd,
  named "edata" .dataEnd, named "_edata" .dataEnd, named "__bss_start" .bssStart,
  named "end" .memoryEnd, named "_end" .memoryEnd]

/-- Ordinary static inputs cannot provide live IFUNC resolvers. For
an empty IPLT relocation range, use the ELF header address. GNU ld
aligns the end of that load, including any preceding notes, to eight. -/
def ipltSymbol (anchor : ArrayAnchor) (stop : Bool) : Symbol :=
  if stop then named "__rela_iplt_end" (.iplt anchor)
  else named "__rela_iplt_start" (.iplt anchor)

def ipltSymbols (r : Request) :=
  if r.options.script.isSome then [] else [ipltSymbol r.arrayAnchor false, ipltSymbol r.arrayAnchor true]

/-- Use unrounded virtual ends, never the file cursor or the next page.
NOBITS-only loads do not advance the initialized end. A vacant LOAD
has no resident bytes and contributes to neither memory nor text end. -/
def value (ps : List Program) (k : Kind) : Nat :=
  let loads := ps.filter fun p => p.segment.kind == 1 && p.segment.memsz != 0
  let initialized := loads.foldl (fun n p => if p.segment.filesz == 0 then n
    else max n (p.segment.vaddr+p.segment.filesz)) 0
  match k with
  | .header => ((EmptyArrays.headerLoad ps).map (·.segment.vaddr)).getD 0
  | .iplt a => ((EmptyArrays.headerLoad ps).map fun p =>
      match a with
      | .data => (p.segment.vaddr + p.segment.filesz + 7) / 8 * 8
      | .code | .afterInit | .header => p.segment.vaddr).getD 0
  | .textEnd => loads.foldl (fun n p => if p.flags &&& 1 == 0 then n
      else max n (p.segment.vaddr+p.segment.memsz)) 0
  | .dataEnd => initialized
  | .empty z => EmptyArrays.value ps z
  | .bssStart => ((loads.find? (fun p => p.flags &&& 2 != 0 && p.segment.filesz < p.segment.memsz)).map
      (fun p => p.segment.vaddr+p.segment.filesz)).getD initialized
  | .memoryEnd => loads.foldl (fun n p => max n (p.segment.vaddr+p.segment.memsz)) 0

def defined (ps : List Program) (s : Symbol) :=
  match s.kind with
  | .header | .iplt _ | .empty ⟨_,_,.header,_⟩ => (EmptyArrays.headerLoad ps).isSome
  | _ => true

def emptySymbol (z : EmptyArrays.Spec) : Symbol := ⟨z.name,.empty z⟩

def marker? (s : Symbol) : Option SectionMarker :=
  match s.kind with
  | .empty _ | .iplt _ => some ⟨s.name,[]⟩
  | _ => none

/-- The linker of the mode defines the name. LLD gives `__bss_start` the value zero if --gc-sections removes all of `.bss`, which
is only known later, so the reference doesn't supply it there. -/
def supplies (r : Request) (s : Symbol) : Bool :=
  !(lacking r.options.flavor).any (·.bytes == s.name.bytes) &&
    !(r.options.flavor == some .lld && r.gc && s.kind matches .bssStart)

def available (r : Request) (i : Input) (parts : List Part) :=
  names.filter (supplies r) ++ (ipltSymbols r ++ (EmptyArrays.candidates r i parts).map emptySymbol)

def missing (r : Request) (i : Input) (parts : List Part) :=
  let refs := (select i).flatMap Object.refs
  (available r i parts).filter fun s =>
    let k := key s.name.bytes
    refs.any (fun r => r.key == k) && (lookup i k).isNone

def assignment (ps : List Program) (s : Symbol) : Assignment := ⟨s.name,value ps s.kind,none⟩

def supply (r : Request) (xs : List Symbol) (ps : List Program) : Request :=
  { r with options := { r.options with
    definitions := r.options.definitions ++ xs.map (assignment ps)
    markers := xs.filterMap marker? ++ r.options.markers
    hidden := if xs.any (fun s => s.name.bytes == dsoHandle.name.bytes) then
      dsoHandle.name.bytes :: r.options.hidden else r.options.hidden } }

structure Plan where
  job : Job
  supplied : List Symbol

/-- The first pass needs values only to establish that targets exist.
The second rechecks the selected file slots and computed boundaries.
An external audit instead uses the candidate's actual program headers. -/
def resolveWith (r : Request) (loadMap : Job → List Program) : ResultOf Plan := do
  match prepare r with
  | .ok j => return ⟨j,[]⟩
  | .error reason =>
    let ms ← r.members
    Sequence.inspectAll (Packing.ScriptLayout.rules r.options) r.regular
    let (i,parts,_) ← decodeWith r.regular ms r.options .reference
    Sequence.inspectAll (Packing.ScriptLayout.rules r.options) (selectedMembers r.regular.length ms i)
    let xs := missing r i parts
    if xs.isEmpty then throw reason
    let trial ← prepare (supply r xs [])
    let ps := loadMap trial
    need (xs.all (defined ps)) "ELF header is not mapped"
    let j ← prepare (supply r xs ps)
    need (decide ((select j.source.input).map Object.fileSlot = (select i).map Object.fileSlot))
      "linker-defined symbols changed archive selection"
    need (xs.all fun s => value ps s.kind == value (loadMap j) s.kind)
      "unstable linker-defined symbol"
    return ⟨j,xs⟩

def resolve (r : Request) (external : Option (List Program) := none) :=
  resolveWith r fun j => external.getD (programs j)

def link (r : Request) : ResultOf ByteArray := do
  let p ← resolve r
  let some b := build p.job | throw "unrepresentable layout or relocation"
  return b

def check (r : Request) (b : ByteArray) :=
  match resolve r with
  | .ok p => validate p.job b
  | .error _ => false

def locate (p : Plan) (b : ByteArray) (stripped : Bool) : ResultOf LinkPlan.Layout := do
  PropertyAudit.verify p.job b stripped
  let notes ← NoteAudit.hints p.job b stripped
  if stripped then
    match Stripped.anchored p.job b notes with
    | some l => pure l
    | none => throw "cannot locate every contribution from the entry point"
  else
    placementsProvided p.job b
      (p.supplied.map (·.name.bytes) ++ p.job.options.markers.map (·.name.bytes)) (notes ++ Stripped.scripted p.job b)

/-- Recover addresses before choosing the byte and layout contract.
Both paths check the program header extent before traversing it. -/
def auditWith (accept : Job → LinkPlan.Layout → ByteArray → Bool)
    (r : Request) (b : ByteArray) (stripped : Bool) : ResultOf LinkPlan.Layout := do
  need (Stripped.bounded b) (if stripped then "cannot locate contributions with invalid PHDR extent"
                             else "PHDR extent")
  let p ← resolve r (some (loads b))
  let l ← locate p b stripped
  need (accept p.job l b) "observed bytes or load map do not implement current source"
  return l

def audit := auditWith verifyAt

end LinkReference.Boundaries
