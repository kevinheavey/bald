import PeLinkResolve
import PeLinkOptions
import CoreLinkPatch

/-! Express what the linker itself adds as sections and symbols of ordinary
objects, so that later stages only see those: the names that the C runtime
expects from the linker, short import records, tentative storage and the
alignment of thread-local storage. -/
namespace PeLink.Link
open CoreLink
open Std

private def global (name : String) (location : Location) (value : Nat := 0) : Symbol :=
  ⟨name,location,value,2,false,none⟩

private def static (name : String) (location : Location) : Symbol := ⟨name,location,0,3,false,none⟩

private def object (path : String) (sections : List Section) (symbols : List Symbol) : ObjectFile :=
  ⟨path,some .x64,sections.toArray,symbols.toArray,[],0⟩

private def piece (name : String) (flags align : Nat) (data : ByteArray) (fixups : List Fixup := []) : Section :=
  ⟨name,flags,some align,data.size,data,fixups.toArray,none⟩

/-- Readable data, and writable data. -/
private def constant : Nat := 0x40000040
private def writable : Nat := 0xc0000040

/-- The section that stands for the start of the image. It is empty. -/
def headers : String := "<headers>"

/-- MinGW's runtime calls the functions between a word of ones and one of
zeros, last to first. A tilde sorts after every priority. -/
private def constructors : List Section :=
  let ones := le 8 (2^64-1)
  [piece ".ctors" constant 8 ones, piece ".ctors.~" constant 8 (le 8 0),
   piece ".dtors" constant 8 ones, piece ".dtors.~" constant 8 (le 8 0),
   -- The list of addresses in data for the runtime to correct is empty.
   piece ".rdata$~" constant 8 .empty]

/-- The file that every link starts with. -/
def linker (style : Style) : ObjectFile :=
  let common := [piece headers constant 1 .empty,piece ".idata$3" writable 4 (le 20 0)]
  match style with
  | .microsoft => object "<linker>" common
    ([global "__ImageBase" (.inside 0)] ++
      -- Control flow guard is off. The C runtime asks for its tables anyway.
      ["__guard_fids_count","__guard_fids_table","__guard_flags","__guard_iat_count","__guard_iat_table",
       "__guard_longjmp_count","__guard_longjmp_table","__guard_eh_cont_count","__guard_eh_cont_table",
       "__enclave_config","__dynamic_value_reloc_table"].map (global · .absolute))
  | .gnu => object "<linker>" (common ++ constructors)
    [global "__ImageBase" (.inside 0),global "__image_base__" (.inside 0),
     global "__CTOR_LIST__" (.inside 2),global "___CTOR_LIST__" (.inside 2),
     global "__DTOR_LIST__" (.inside 4),global "___DTOR_LIST__" (.inside 4),
     global "__RUNTIME_PSEUDO_RELOC_LIST__" (.inside 6),global "__RUNTIME_PSEUDO_RELOC_LIST_END__" (.inside 6)]

/-- `/alternatename:A=B`: `A` means `B` when no file defines it. -/
def alternate (names : String × String) : ObjectFile :=
  object s!"</alternatename:{names.1}={names.2}>" []
    [{ global names.1 .undefined with storage := 105, weak := some ⟨1,3⟩ },global names.2 .undefined]

/-! ### Short import records

These become what the older form of import library holds: a row of the import
directory for each DLL (`$2`), its lookup table (`$4`), its slots (`$5`) and
names (`$6`, `$7`). Sections of `.idata` with one name are sorted by path. -/

private def addressRva : Nat := 3
private def relative : Nat := 4

/-- The first and the last part of one DLL's tables. -/
private def importEnds (library : String) : List ObjectFile :=
  let row := [(0,0),(12,2),(16,1)].map fun (offset,target) => ({ offset, kind := addressRva, target } : Fixup)
  [object s!"<{library}>(0)"
    [piece ".idata$4" writable 8 .empty,piece ".idata$5" writable 8 .empty,
     piece ".idata$7" writable 2 (plain library ++ le 1 0),piece ".idata$2" writable 4 (le 20 0) row]
    [static "lookup" (.inside 0),static "slots" (.inside 1),static "library" (.inside 2)],
   object s!"<{library}>(2)" [piece ".idata$4" writable 8 (le 8 0),piece ".idata$5" writable 8 (le 8 0)] []]

/-- The section of an import record that holds the slot. -/
def slotSection : Nat := 1

/-- Its symbols are the slot and then the function or constant, as in `ImportFile.summary`. -/
def importObject (i : ImportFile) : ObjectFile :=
  let slot := global ("__imp_" ++ i.symbol) (.inside slotSection)
  let (names,entry,fixups) : List Section × ByteArray × List Fixup := match i.source with
    | .ordinal n => ([],le 8 (2^63+n),[])
    | .named name hint =>
      ([piece ".idata$6" writable 2 (le 2 hint ++ plain name ++ le 1 0)],le 8 0,[{ offset := 0, kind := addressRva, target := 2 }])
  let tables := [piece ".idata$4" writable 8 entry fixups,piece ".idata$5" writable 8 entry fixups]
  -- `jmp *slot(%rip)`
  let thunk := piece ".text" 0x60000020 2 ⟨#[0xff,0x25,0,0,0,0]⟩ [{ offset := 2, kind := relative, target := 0 }]
  let code := i.kind == .code
  object s!"<{i.library}>(1)" (tables ++ (if code then [thunk] else []) ++ names)
    ([slot,global i.symbol (.inside (if code then 2 else slotSection))] ++ (if names.isEmpty then [] else [static "name" (.inside (if code then 3 else 2))]))

/-- An import record that takes part, with the number of its file. -/
structure Record where
  file : Nat
  source : ImportFile
  deriving Repr, Inhabited

/-- Replace the records by objects, and add the ends of each DLL's tables. -/
def lowerImports (files : Array Loaded) : Array Loaded × Array Record := Id.run do
  let mut out := #[]
  let mut records := #[]
  let mut libraries : Array String := #[]
  for f in files do
    match f with
    | .object _ => out := out.push f
    | .import i =>
      records := records.push ⟨out.size,i⟩
      if !libraries.contains i.library then libraries := libraries.push i.library
      out := out.push (.object (importObject i))
  for l in libraries do
    for o in importEnds l do out := out.push (.object o)
  return (out,records)

/-! ### Storage -/

private def changeObject (files : Array Loaded) (f : Nat) (change : ObjectFile → ObjectFile) : Array Loaded :=
  files.modify f fun
    | .object o => .object (change o)
    | .import i => .import i

/-- Tentative storage without an alignment of its own gets the largest power
of two that is at most its size, up to 32 as in LLD. -/
private def commonAlign (alignments : Array (String × Nat)) (name : String) (size : Nat) : Nat :=
  max (min 32 (2^size.log2)) ((alignments.filter (·.1 == name)).foldl (fun a x => max a (2^x.2)) 1)

/-- Give each tentative definition that was chosen a section of zeros. -/
def lowerCommons (alignments : Array (String × Nat)) (t : Table Claim) (files : Array Loaded) : Array Loaded := Id.run do
  let mut files := files
  for g in t.globals do
    if let some ⟨f,k,.common n⟩ := g.chosen then
      let storage : Section := ⟨".bss",0xc0000080,some (commonAlign alignments g.name n),n,.empty,#[],none⟩
      files := changeObject files f fun o => { o with
        sections := o.sections.push storage
        symbols := o.symbols.modify k fun s => { s with location := .inside o.sections.size, value := 0 } }
  return files

/-- The section and position that a name stands for, with its file. -/
def spot (r : Resolved) (name : String) : Option (Nat × Nat × Nat) := do
  let (f,k) ← r.named name
  let .object o ← r.files[f]? | none
  let s ← o.symbols[k]?
  match s.location with
  | .inside n => some (f,n,s.value)
  | _ => none

/-- Whether a section belongs to the thread-local template. -/
def isTls (name : String) : Bool := name == ".tls" || name.startsWith ".tls$"

/-- Write the alignment of the thread-local template in its directory, which
the C runtime defines without knowing what the program holds. -/
def lowerTls (r : Resolved) : Result Resolved := do
  let some (f,n,p) := spot r "_tls_used" | return r
  let most := r.files.foldl (init := 1) fun a => fun
    | .object o => o.sections.foldl (init := a) fun a s => if isTls s.name then max a (s.align.getD 16) else a
    | .import _ => a
  let some (.object o) := r.files[f]? | return r
  let s := o.sections[n]!
  let old ← label s!"{o.path}: _tls_used" (field s.data (p+36) 4)
  let code := max (old/2^20%16) (most.log2+1)
  let data ← Patch.put s.data (p+36) (le 4 (old%2^20+code*2^20+old/2^24*2^24))
  return {r with files := changeObject r.files f fun o =>
    { o with sections := o.sections.modify n fun s => { s with data } }}

/-- What a link consists of once every file is an object. -/
structure Prepared where
  resolved : Resolved
  records : Array Record
  deriving Inhabited

/-- Whether all files are for x64, and all names have a definition. -/
def complete (r : Resolved) : Result Unit := do
  for f in r.files do
    if let .object o := f then
      require (o.machine.all (· == .x64)) s!"{o.path}: not an object for x64"
    if let .import i := f then
      require (i.machine == .x64) s!"{i.path}: not an import for x64"
  match r.table.undefined with
  | [] => return ()
  | [name] => throw s!"undefined symbol {name}"
  | name::more => throw s!"undefined symbol {name} and {more.length} more"

def prepare (alignments : Array (String × Nat)) (r : Resolved) : Result Prepared := do
  complete r
  let (files,records) := lowerImports r.files
  let files := lowerCommons alignments r.table files
  return ⟨← lowerTls {r with files},records⟩

end PeLink.Link
