import PeLinkLive
import PeLinkOptions
import PeLinkReloc
import PeLinkDelay
import CoreLinkPatch

/-! Express what the linker itself adds as sections and symbols of ordinary
objects, so that later stages only see those: the names that the C runtime
expects from the linker, short import records, tentative storage and the
alignment of thread-local storage. -/
namespace PeLink.Link
open CoreLink
open Std

/-- The section that stands for the start of the image. It is empty. -/
def headers : String := "<headers>"

/-- MinGW's runtime calls the functions between a word of ones and one of
zeros, last to first. A tilde sorts after every priority. -/
private def constructors (w : Nat) : List Section :=
  let ones := le w (2^(8*w)-1)
  [piece ".ctors" constant w ones, piece ".ctors.~" constant w (le w 0),
   piece ".dtors" constant w ones, piece ".dtors.~" constant w (le w 0),
   -- Around the list of fields for the runtime to correct.
   piece ".rdata$~0" constant 4 .empty,piece ".rdata$~2" constant 4 .empty]

/-- The section with the addresses of all exception handlers that an i386
program registers. Windows calls no others. -/
def handlerList : String := ".sxdata"

/-- The file that every link starts with. -/
def linker (style : Style) (m : Machine) : ObjectFile :=
  let common := [piece headers constant 1 .empty,piece ".idata$3" writable 4 (le 20 0),piece handlerList constant 4 .empty]
  -- Control flow guard is off. The C runtime asks for its tables anyway.
  let zeros := ["__guard_fids_count","__guard_fids_table","__guard_flags","__guard_iat_count","__guard_iat_table",
    "__guard_longjmp_count","__guard_longjmp_table","__guard_eh_cont_count","__guard_eh_cont_table",
    -- `lowerHandlers` changes these two.
    "__safe_se_handler_table","__safe_se_handler_count","__enclave_config","__dynamic_value_reloc_table"].map fun name =>
      -- LLD has IMAGE_GUARD_CF_INSTRUMENTED here even without the tables.
      { global (m.decorate name) .absolute with value := if name == "__guard_flags" then 0x100 else 0 }
  match style with
  | .microsoft => object "<linker>" common (global (m.decorate "__ImageBase") (.inside 0) :: zeros)
  | .gnu => object "<linker>" (common ++ constructors m.width)
    -- The lists have both names on every machine.
    ([global (m.decorate "__ImageBase") (.inside 0),global "__image_base__" (.inside 0),
     global "__CTOR_LIST__" (.inside 3),global "___CTOR_LIST__" (.inside 3),
     global "__DTOR_LIST__" (.inside 5),global "___DTOR_LIST__" (.inside 5),
     global (m.decorate "__RUNTIME_PSEUDO_RELOC_LIST__") (.inside 7),
     global (m.decorate "__RUNTIME_PSEUDO_RELOC_LIST_END__") (.inside 8)] ++ zeros)

/-! ### Short import records

These become what the older form of import library holds: a row of the import
directory for each DLL (`$2`), its lookup table (`$4`), its slots (`$5`) and
names (`$6`, `$7`). Sections of `.idata` with one name are sorted by path. -/

/-- The first and the last part of one DLL's tables. -/
private def importEnds (m : Machine) (library : String) : List ObjectFile :=
  let row := [(0,0),(12,2),(16,1)].map fun (offset,target) => ({ offset, kind := addressRva m, target } : Fixup)
  let w := m.width
  [object s!"<{library}>(0)"
    [piece ".idata$4" writable w .empty,piece ".idata$5" writable w .empty,
     piece ".idata$7" writable 2 (plain library ++ le 1 0),piece ".idata$2" writable 4 (le 20 0) row]
    [static "lookup" (.inside 0),static "slots" (.inside 1),static "library" (.inside 2)],
   object s!"<{library}>(2)" [piece ".idata$4" writable w (le w 0),piece ".idata$5" writable w (le w 0)] []]

/-- The section of an import record that holds the slot. -/
def slotSection : Nat := 1

/-- Its symbols are the slot and then the function or constant, as in `ImportFile.summary`. -/
def importObject (i : ImportFile) : ObjectFile :=
  let m := i.machine
  let w := m.width
  let slot := global ("__imp_" ++ i.symbol) (.inside slotSection)
  let (names,entry,fixups) : List Section × ByteArray × List Fixup := match i.source with
    | .ordinal n => ([],le w (2^(8*w-1)+n),[])
    | .named name hint =>
      ([piece ".idata$6" writable 2 (le 2 hint ++ plain name ++ le 1 0)],le w 0,[{ offset := 0, kind := addressRva m, target := 2 }])
  let tables := [piece ".idata$4" writable w entry fixups,piece ".idata$5" writable w entry fixups]
  let code := i.kind == .code
  object s!"<{i.library}>(1)" (tables ++ (if code then [importThunk m] else []) ++ names)
    ([slot,{global i.symbol (.inside (if code then 2 else slotSection)) with function := code}] ++ (if names.isEmpty then [] else [static "name" (.inside (if code then 3 else 2))]))

/-- An import record that takes part, with the number of its file. -/
structure Record where
  file : Nat
  source : ImportFile
  deriving Repr, Inhabited

/-- The spelling of a DLL's name that its first import has, if it is delayed. -/
private def delayedNames (j : Job) (files : Array Loaded) : HashMap String String := files.foldl (init := {}) fun m => fun
  | .import i => if j.delays i.library then m.insertIfNew i.library.toLower i.library else m
  | .object _ => m

/-- Only short records can be delayed. The older form of an import library
has the finished table of a DLL that is loaded at startup. -/
private def checkDelayed (j : Job) (files : Array Loaded) : Result Unit := do
  if j.delayed.isEmpty then return
  for f in files do
    match f with
    | .import i => require (!j.delays i.library || i.kind == .code) s!"cannot delay {i.library}, since the program uses its data {i.symbol}"
    | .object o =>
      for s in o.sections do
        let name := spell (s.data.extract 0 (s.data.size-1))
        require (!((s.name == ".idata$7" || s.name == ".idata$6") && j.delays ((name.splitOn "\x00").headD "")))
          s!"{o.path}: this import library is of the old kind, whose DLL cannot be delayed"

/-- Replace the records by objects, and add the ends of each DLL's tables. The
first part of a delayed DLL was an input, since other files name its code. If
nothing is imported from the DLL, it is left out. -/
def lowerImports (j : Job) (files : Array Loaded) : Array Loaded × Array Record := Id.run do
  let late := delayedNames j files
  let mut out := #[]
  let mut records := #[]
  let mut libraries : Array String := #[]
  for f in files do
    match f with
    | .object o =>
      out := out.push <| .object <| match j.delayed.find? fun l => o.path == (delayStart j.target l).path with
        | none => o
        | some l => match late[l.toLower]? with
          | some l => delayStart j.target l
          | none => { o with sections := o.sections.map fun s => { s with flags := s.flags ||| 0x800 } }
    | .import i =>
      let i := { i with library := late.getD i.library.toLower i.library }
      records := records.push ⟨out.size,i⟩
      if !libraries.contains i.library then libraries := libraries.push i.library
      out := out.push (.object (if j.delays i.library then delayObject i else importObject i))
  for l in libraries do
    for o in if j.delays l then [delayEnd j.target l] else importEnds j.target l do out := out.push (.object o)
  return (out,records)

/-! ### Storage -/

def changeObject (files : Array Loaded) (f : Nat) (change : ObjectFile → ObjectFile) : Array Loaded :=
  files.modify f fun
    | .object o => .object (change o)
    | .import i => .import i

/-- Tentative storage without an alignment of its own gets the largest power
of two that is at most its size, up to `limit`. -/
private def commonAlign (limit : Nat) (alignments : Array (String × Nat)) (name : String) (size : Nat) : Nat :=
  max (min limit (2^size.log2)) ((alignments.filter (·.1 == name)).foldl (fun a x => max a (2^x.2)) 1)

/-- Give each tentative definition that was chosen a section of zeros. Without a
directive it is aligned up to `limit`, which is 32 in LLD. -/
def lowerCommons (limit : Nat) (alignments : Array (String × Nat)) (t : Table Claim) (files : Array Loaded) : Array Loaded := Id.run do
  let mut files := files
  for g in t.globals do
    if let some ⟨f,k,.common n⟩ := g.chosen then
      let storage : Section := ⟨".bss",0xc0000080,some (commonAlign limit alignments g.name n),n,.empty,#[],none⟩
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
def lowerTls (m : Machine) (r : Resolved) : Result Resolved := do
  let some (f,n,p) := spot r (m.decorate "_tls_used") | return r
  let most := r.files.foldl (init := 1) fun a => fun
    | .object o => o.sections.foldl (init := a) fun a s => if isTls s.name then max a (s.align.getD 16) else a
    | .import _ => a
  let some (.object o) := r.files[f]? | return r
  let s := o.sections[n]!
  let old ← label s!"{o.path}: _tls_used" (field s.data (p+4*m.width+4) 4)
  let code := max (old/2^20%16) (most.log2+1)
  let data ← Patch.put s.data (p+4*m.width+4) (le 4 (old%2^20+code*2^20+old/2^24*2^24))
  return {r with files := changeObject r.files f fun o =>
    { o with sections := o.sections.modify n fun s => { s with data } }}

/-! ### Exception handlers of i386 -/

/-- Give each object a section that refers to the handlers which it registers,
if they are in the image and no earlier object did. Counts them all. -/
private def listHandlers (j : Job) (r : Resolved) : Array Loaded × Nat := Id.run do
  let live := HashSet.ofArray ((r.live j.collect).map (·.1))
  let place := fun (f k : Nat) => do
    let d ← r.definition f k
    let .object o ← r.files[d.1]? | none
    let s ← o.symbols[d.2]?
    let .inside n := s.location | none
    if live.contains (d.1,n) then some (d.1,n,s.value) else none
  let mut files := r.files
  let mut seen : HashSet (Nat × Nat × Nat) := {}
  for loaded in r.files, f in [0:r.files.size] do
    let .object o := loaded | continue
    let mut fixups : Array Fixup := #[]
    for k in o.handlers do
      let some p := place f k | continue
      if !seen.contains p then
        seen := seen.insert p
        fixups := fixups.push { offset := 4*fixups.size, kind := addressRva .i386, target := k }
    if !fixups.isEmpty then
      let list := piece handlerList constant 4 (le (4*fixups.size) 0) fixups.toList
      files := changeObject files f fun o => { o with sections := o.sections.push list }
  return (files,seen.size)

/-- Make the list of handlers, which the load configuration finds by the
linker's symbols. Without either, Windows is told that there are no handlers. -/
def lowerHandlers (j : Job) (r : Resolved) : Result (Job × Resolved) :=
  let bad := r.files.findSome? fun
    | .object o => if o.machine.isNone || o.features%2 == 1 then none else some o.path
    | .import _ => none
  if j.target != .i386 || !j.safe then .ok (j,r)
  else if let some path := bad then .error s!"{path}: not compatible with /safeseh"
  else
    let (files,count) := listHandlers j r
    if count == 0 || (spot r "__load_config_used").isNone then .ok (j.withFlag 0x400 true,r) else
      -- The linker's own file is the first.
      let symbols := fun (s : Symbol) =>
        if s.name == "___safe_se_handler_table" then { s with location := .inside 2 }
        else if s.name == "___safe_se_handler_count" then { s with value := count } else s
      .ok (j,{ r with files := changeObject files 0 fun o => { o with symbols := o.symbols.map symbols } })

/-- Windows only loads ARM64 images that can move. `ld.lld` makes one whatever
`--disable-dynamicbase` says, and `lld-link` refuses. -/
def movable (j : Job) (exports : Bool := !j.exports.isEmpty) : Result Job := do
  -- GNU ld keeps the relocations of a DLL and of a program that exports something.
  let j := if j.bfd && j.fixed && (j.library || exports) then {j with fixed := false} else j
  if j.target != .arm64 then return j
  require (!j.fixed) "an image for ARM64 cannot have a fixed base"
  require (j.style == .gnu || j.protections.testBit 6) "/dynamicbase:no is not possible for ARM64"
  return j.withFlag 0x40 true

/-! ### Automatic imports

A use of a DLL's data without `dllimport` gets the address of the import slot. The
runtime later adds the difference between what the slot holds and where it
is. It goes through a list of version 2: three words 0, 0 and 1, then for each field the
address of the slot, that of the field and its width in bits. -/

/-- The bytes of a field that the runtime can correct. -/
def correctable (m : Machine) (kind : Nat) : Option Nat :=
  match Reloc.entry .gnu m kind with
  | .rule ⟨.address,.bytes w _⟩ | .rule ⟨.rva,.bytes w _⟩ | .rule ⟨.relative _,.bytes w _⟩ => some w
  | _ => none

/-- Add a part of the list for each section that needs one. It is kept
with the section. Fields that cannot be corrected are errors only if they are live. -/
private def listUses (m : Machine) (r : Resolved) (f : Nat) (o : ObjectFile) : ObjectFile := Id.run do
  let mut out := o
  for n in [:o.sections.size] do
    let s := o.sections[n]!
    if s.dropped || s.discardable then continue
    let mut data := ByteArray.empty
    let mut fixups := #[]
    for q in s.fixups do
      if let some w := correctable m q.kind then
        if r.isAutomatic f q.target then
          if let some (g,k) := r.definition f q.target then
            if let some (.object other) := r.files[g]? then
              let row := out.symbols.size
              out := { out with symbols := out.symbols ++
                #[(⟨other.symbols[k]!.name,.undefined,0,2,false,none⟩ : Symbol),⟨"<field>",.inside n,q.offset,3,false,none⟩] }
              fixups := fixups ++ #[{ offset := data.size, kind := addressRva m, target := row },
                { offset := data.size+4, kind := addressRva m, target := row+1 }]
              data := data ++ le 8 0 ++ le 4 (8*w)
    if data.size != 0 then
      -- Without the flag of a COMDAT section, whose name would not decide its place.
      let rows : Section := ⟨".rdata$~1",constant,some 4,data.size,data,fixups,some ⟨.associative n,none,0,0⟩⟩
      out := { out with sections := out.sections.push rows }
  return out

def lowerAutomatic (m : Machine) (r : Resolved) : Resolved :=
  if r.automatic.isEmpty then r else
    let files := r.files.mapIdx fun f x => match x with
      | .object o => .object (listUses m r f o)
      | .import i => .import i
    match spot r (m.decorate "__RUNTIME_PSEUDO_RELOC_LIST__") with
    | some (f,n,_) => {r with files := changeObject files f fun o =>
      { o with sections := o.sections.modify n fun s => { s with data := le 8 0 ++ le 4 1, size := 12 } }}
    | none => {r with files}

/-- What a link consists of once every file is an object. -/
structure Prepared where
  job : Job
  resolved : Resolved
  records : Array Record
  deriving Inhabited

/-- Names without a definition that matter. GNU ld ignores one that only a
symbol table mentions. The headers of libstdc++ name such a function, which its i386
library spells with another underscore. -/
def missing (j : Job) (r : Resolved) : List String :=
  if j.style == .gnu then r.table.undefined.filter r.uses else r.table.undefined

/-- Whether all files are for the machine, and all names have a definition. -/
def complete (j : Job) (r : Resolved) : Result Unit := do
  require (r.weaks != .first || !(r.disputed true).any r.uses) s!"undefined symbol {((r.disputed true).find? r.uses).getD ""}"
  let m := j.target
  for f in r.files do
    if let .object o := f then
      require (o.machine.all (· == m)) s!"{o.path}: not an object for {m.name}"
    if let .import i := f then
      require (i.machine == m) s!"{i.path}: not an import for {m.name}"
  match missing j r with
  | [] => return ()
  | [name] => throw s!"undefined symbol {name}"
  | name::more => throw s!"undefined symbol {name} and {more.length} more"

/-- Without the fields of call frame records that lead to code of a group that lost to another file. MinGW compilers write
one `.eh_frame` for a file and its groups. As with other linkers for Windows, such a record then describes no code. -/
def lowerFrames (r : Resolved) : Array Loaded :=
  (r.files.mapIdx fun f x => match x with
    | .object o => if !o.sections.any (·.name == ".eh_frame") then x else
      .object {o with sections := o.sections.map fun s => if s.name != ".eh_frame" then s else
        {s with fixups := s.fixups.filter fun q => match (o.symbols[q.target]!).location with
          | .inside n => (o.symbols[q.target]!).isGlobal || !r.discarded f o n
          | _ => true}}
    | .import _ => x)

def prepare (j : Job) (r : Resolved) : Result Prepared := do
  complete j r
  let j ← movable j
  checkDelayed j r.files
  let (files,records) := lowerImports j r.files
  let files := lowerCommons 32 j.alignments r.table files
  let files := if j.style == .gnu then lowerFrames {r with files} else files
  let r ← lowerTls j.target (lowerAutomatic j.target {r with files})
  let (job,resolved) ← lowerHandlers j r
  return ⟨job,resolved,records⟩

end PeLink.Link
