import LinkPicGot
import LinkPicStartup

/-! Static PIE placement. Measure the loadable metadata with the chosen
GOT and the actual user script. A change in padding between pointer
sites can change RELR compression, even when the site count is fixed. -/
namespace LinkReference.Pic
open LinkObjects LinkPlan Relr.Elf

def dynamicBytes (table size rela n str sym hash : Nat) :=
  let tags := if size == 0 then [] else [36,table,35,size,37,8]
  -- DT_RELA, DT_RELASZ, DT_RELAENT and DT_RELACOUNT.
  let rest := if n == 0 then [] else [7,rela,8,n,9,24,0x6ffffff9,n/24]
  -- DT_STRTAB, DT_STRSZ, DT_SYMTAB, DT_SYMENT and DT_HASH.
  let lookup := [5,str,10,1,6,sym,11,24,4,hash]
  -- DT_FLAGS_1 = DF_1_PIE, DT_NULL
  Relr.serialize 8 false (tags ++ rest ++ lookup ++ [0x6ffffffb,0x08000000,0,0])

structure Sizes where
  relr : Nat
  rela : Nat
  deriving BEq

structure PieShape where
  sizes : Sizes
  script : Option String

/-- Measure only addresses. The final manifest checks relocation kinds,
addends and permissions after script assignments have their owners. -/
def measure (j : Job) (l : Layout) (relax pack : Bool) : Sizes :=
  let body := j.parts.flatMap fun p =>
    p.block.sites.filterMap fun a => do
      guard (a.kind == .abs64 && (p.got.lookup a.offset).isNone && moving j a.key)
      return (atId l a.owner).address + a.offset
  let keys := gotKeys j relax
  let got := atId l (freshId j)
  let slots := keys.filterMap fun k =>
    if moving j k then some (pointer j l got keys k).place else none
  let (packed,unpacked) := (body ++ slots).partition fun a => pack && a % 2 == 0
  ⟨8 * (Relr.encode 8 (packed.mergeSort (· ≤ ·))).length,24 * unpacked.length⟩

def extend (j : Job) (relax : Bool) (shape : PieShape) : Job :=
  let base := withGot j relax
  let id := freshId j
  let size := shape.sizes.relr
  let n := shape.sizes.rela
  let extra := if size + n == 0 then [] else
    [synthetic j (id+1) ".pic.start" (startupSize size n) 6 16] ++
    (if size == 0 then [] else [synthetic j (id+2) ".relr.dyn" size 2 8]) ++
    (if n == 0 then [] else [synthetic j (id+4) ".rela.dyn" n 2 8])
  let dynSize := (dynamicBytes 0 size 0 n 0 0 0).length
  { base with options := {base.options with script := shape.script}, parts := base.parts ++ extra ++
    [synthetic j (id+3) ".dynamic" dynSize 3 8,
     synthetic j (id+5) ".dynstr" 1 2 1,
     synthetic j (id+6) ".dynsym" 24 2 8,
     synthetic j (id+7) ".hash" 16 2 4] }

def tableNames := [".dynamic",".dynstr",".dynsym",".hash",".relr.dyn",".rela.dyn"]

def specialNames := [".pic.start",".got"] ++ tableNames

def reservedInput (j : Job) :=
  specialNames.find? fun n => j.parts.any fun p => p.name == LinkReserved.ascii n

/-- A dynamic row with sh_link has a single precise extent. An output
name collision, merging into an unrelated output or padding a table
would give section readers a different extent to PT_DYNAMIC. -/
def intactTables (os : List Packing.OutputSection) : Bool :=
  let reserved := tableNames.map LinkReserved.ascii
  os.all fun s =>
    let g := s.placed.group
    let special := reserved.contains g.name
    if special || g.parts.any (fun p => reserved.contains p.name) then
      special && g.first.name == g.name && g.rest.isEmpty &&
        s.placed.stop == s.placed.addr + g.first.size && g.padding.all (· == 0)
    else true

namespace PieScript
open Relr.Dynamic Packing

/-- A script may place the synthetic inputs explicitly. Supply ordinary
output commands for the remaining ones after the user outputs. Keep
permission changes on separate pages, without padding the file. -/
def complete (j : Job) (src : String) : ResultOf String := do
  let some cs := Script.script src | throw "unsupported static PIE script"
  let some ts := Script.layoutTokens src | throw "invalid static PIE script"
  let commands := j.options.fileRules j.source.input cs
  let missing := (ScriptOrphans.unclaimed commands (j.parts.map Part.scriptInput)).map Script.spelling
  let emit := fun (names : List String) =>
    let extra := names.filter fun name =>
      missing.contains name && !cs.any (fun c => c.name == name)
    if extra.isEmpty then "" else
      " . = ALIGN(4096); " ++ String.join (extra.map fun n => n ++ " : { *(" ++ n ++ ") } ")
  let tail := emit [".pic.start"] ++ emit [".dynstr",".dynsym",".hash",".relr.dyn",".rela.dyn"] ++
    emit [".got",".dynamic"]
  if tail.isEmpty then return src
  need (ts.getLast? == some "}") "missing SECTIONS body"
  return String.intercalate " " ts.dropLast ++ tail ++ "}"

def resolveHeaders (j : Job) (src : String) (aux : Nat := 0) : ResultOf String := do
  let text ← complete j src
  if !text.contains "SIZEOF_HEADERS" then return text
  -- The shared script solver counts two ordinary headers. Ask it for
  -- one more for PT_DYNAMIC before freezing the value for this pass.
  let some p := ScriptLayout.plan text j (aux+1) j.extraHeaders
    | throw "unsupported static PIE header layout"
  let size := ScriptLayout.headerSize ((runs p.groups).length + (aux+1) + j.extraHeaders)
  let some ts := Script.layoutTokens text | throw "invalid static PIE script"
  let fixed := String.intercalate " " (ts.map fun t => if t == "SIZEOF_HEADERS" then toString size else t)
  let out := {j with options := {j.options with script := some fixed}}
  need (aux != 0 || noteStart out + 56 == size) "unstable static PIE header size"
  return fixed

/-- Replay the user's expressions at the actual header size. Only the
extra commands for missing synthetic sections may be added. This
guards against changes to addresses during token substitution. -/
def Replayed (src : Option String) (out : Job) (l : Layout) (size : Nat) : Prop :=
  ∀ original ∈ src.toList, ∃ full ∈ (complete out original).toOption.toList,
    ScriptAt {out with options := {out.options with script := some full}} l size

instance (src out l size) : Decidable (Replayed src out l size) := by
  unfold Replayed
  infer_instance

end PieScript

/-- Iterate the two measured byte counts. Never publish a guessed size.
A script that alternates between layouts is rejected. -/
def settle (j : Job) (relax pack : Bool) : Nat → Sizes → ResultOf PieShape
  | 0,_ => throw "unstable relative relocation size"
  | fuel+1,sizes => do
    let raw := extend j relax ⟨sizes,j.options.script⟩
    let script ← j.options.script.mapM (fun src => PieScript.resolveHeaders raw src)
    let out := {raw with options := {raw.options with script}}
    let next := measure j (layout out) relax pack
    if next == sizes then return ⟨sizes,script⟩
    settle j relax pack fuel next

def placement (j : Job) (relax pack : Bool) :=
  settle j relax pack 16 (measure j (layout (withGot j relax)) relax pack)

end LinkReference.Pic
