import LinkReferenceOverlay
import LinkReferenceScriptPhdrPacking
import LinkReferenceRuntimeImage
import DynRegionOverlay

/-! A ROM stores all the overlay members. One member at a time is
copied to the common virtual address. These loads must be separated
in the file and in ROM, but cannot satisfy a process loader's ordinary
non-overlapping virtual map. Use a separate image contract here. -/
namespace LinkReference.Overlay
open LinkObjects LinkPlan Relr.Elf
open Packing (Group Region OutputSection)

def name (r : Region) := ScriptPhdr.name r.run.first

def length (r : Region) := r.stop - r.addr

def location (r : Region) : Relr.Dynamic.Place.Row := ⟨r.addr,0,r.physical⟩

def window (spec : Spec) (rs : List Region) := rs.filter fun r => spec.names.contains (name r)

/-- Every member is live and initialized. The ROM ranges form the
ordered concatenation of the members, including their own padding. -/
def Window (spec : Spec) (rs : List Region) : Prop :=
  let ws := window spec rs
  ws.map name = spec.names ∧
  (∀ w ∈ ws, w.run.first.zero = false ∧ 0 < length w) ∧
  ∀ h ∈ ws.head?, ws.map location =
    Relr.Dynamic.Region.overlay h.addr h.physical (ws.map length)

instance (spec rs) : Decidable (Window spec rs) := by unfold Window; infer_instance

def disjoint (a n b m : Nat) := n = 0 ∨ m = 0 ∨ a+n ≤ b ∨ b+m ≤ a

instance (a n b m) : Decidable (disjoint a n b m) := by unfold disjoint; infer_instance

def Separate (xs : List Spec) (r s : Region) :=
  disjoint r.file r.load.filesz s.file s.load.filesz ∧
  disjoint r.physical r.load.filesz s.physical s.load.filesz ∧
  (disjoint r.addr r.load.memsz s.addr s.load.memsz ∨
    ∃ spec ∈ xs, name r ∈ spec.names ∧ name s ∈ spec.names)

instance (xs r s) : Decidable (Separate xs r s) := by unfold Separate; infer_instance

def program (r : Region) := {r.program with align := ScriptPhdr.width r.run}

def programs (rs : List Region) := rs.map program ++ [Program.linear ⟨0x6474e551,0,0,0,0⟩ 6 16]

def headerSize (n : Nat) := 64 + 56*(n+1)

def headers (opt : LinkOptions) (external : Option Nat) : Option Nat := do
  if opt.overlayMembers.isEmpty || external.isSome then return ← external
  let cs ← opt.script.bind Relr.Dynamic.Script.script
  return headerSize (cs.filter fun c => c.assignment.isNone && !Relr.Dynamic.Script.dropping c).length

def first (g : Group) : Packing.Run := ⟨g,[],by simp⟩

/-- Adjacent overlay groups can meet at a load boundary or share
a PT_LOAD. A candidate must translate both coordinates together. -/
def claims (p : Program) (r : Region) : Bool :=
  p.segment.kind == 1 && p.segment.vaddr ≤ r.addr &&
    (p.segment.vaddr == r.addr || r.addr < p.segment.vaddr + p.segment.filesz) &&
    p.physical + (r.addr - p.segment.vaddr) == r.physical

/-- External offsets are hints. Recover a member by both coordinates
because the VMA alone can identify several different payloads. -/
def region (ps : Option (List Program)) (g : Group) (disk : Nat) : Region :=
  let r : Region := ⟨first g,0,disk⟩
  match ps with
  | none => ScriptPhdr.adjusted r
  | some rows =>
    let p := rows.find? fun h => claims h r
    {r with disk := (p.map fun h => h.segment.offset + (r.addr - h.segment.vaddr)).getD 0}

def allocate (ps : Option (List Program)) : Nat → List Group → List Region
  | _,[] => []
  | disk,g::gs =>
    let r := region ps g disk
    r :: allocate ps (up r.fileStop) gs

def outputs (rs : List Region) := rs.flatMap Region.outputs

def slots (rs : List Region) := (outputs rs).indexed.flatMap members

def placement (j : Job) (rs : List Region) := (slots rs).map Slot.base ++ j.absoluteBases

def declared (j : Job) (rs : List Region) (key : Nat) : Option String := do
  let d ← LinkResolve.lookup j.source.input key
  if d.sectionId == 0 then
    let a ← j.options.definitions.find? (·.defn.key == key)
    let owner ← a.owner
    return String.ofList (owner.name.map Char.ofNat)
  let dest ← rs.find? fun r => r.run.first.parts.any (·.block.id == d.sectionId)
  return name dest

def Allowed (j : Job) (rs : List Region) (spec : Spec) (r : Region) (key : Option Nat) :=
  ∀ n ∈ key.bind (declared j rs), n ∉ spec.names ∨ n = name r

instance (j rs spec r key) : Decidable (Allowed j rs spec r key) := by unfold Allowed; infer_instance

/-- NOCROSSREFS restricts relocations between distinct members of the
same overlay. References from resident code and self references are
valid, including through a symbol assigned inside a member. A
symbol-bearing NONE record creates an edge even without a field. -/
def Isolated (j : Job) (rs : List Region) (spec : Spec) :=
  spec.noCross = true → ∀ r ∈ window spec rs, ∀ p ∈ r.run.first.parts,
    (∀ a ∈ p.block.sites, Allowed j rs spec r a.key) ∧
    ∀ m ∈ p.block.markers, Allowed j rs spec r (some m.key)

instance (j rs spec) : Decidable (Isolated j rs spec) := by unfold Isolated; infer_instance

def Valid (xs : List Spec) (j : Job) (rs : List Region) : Prop :=
  (∀ x ∈ xs, Window x rs ∧ Isolated j rs x) ∧ rs.Pairwise (Separate xs) ∧
  (rs.map name).Nodup ∧ 56*(rs.length+1) ≤ 65536 ∧
  (∀ r ∈ rs, r.run.first.requested = some r.addr ∧ r.stop < 2^47 ∧
    r.physical + r.load.filesz ≤ 2^64 ∧ r.fileStop ≤ Relr.Mapping.limit ∧
    r.file % (program r).align = r.addr % (program r).align) ∧
  (∀ o ∈ outputs rs, ∀ s ∈ o.placed.group.fills, ScriptFill.Inside o s) ∧
  (∀ p ∈ j.parts, (partPermissions p = 4 ∨ partPermissions p = 5 ∨ partPermissions p = 6) ∧
    max 1 p.alignment ∣ maxAlignment ∧ p.note = false) ∧
  (∃ p ∈ j.parts, p.block.id = j.start.sectionId ∧
    partPermissions p = 5 ∧ p.zeroFill = false ∧ j.start.value < p.size) ∧
  j.propertyRows.isEmpty = true ∧ Contained j

instance (xs j rs) : Decidable (Valid xs j rs) := by unfold Valid; infer_instance

def tables (j : Job) (rs : List Region) :=
  Runtime.tables j [] (outputs rs) (slots rs) 0 ((rs.map (fun r => up r.fileStop)).max?.getD 0)

def image (j : Job) (rs : List Region) (machine := 62) (flags := 0) : Runtime.Image :=
  let ps := programs rs
  let t := tables j rs
  let hdr := elfHeader t.osabi (target (placement j rs) j.start) ps.length t.shoff t.count 2 machine flags
  let ph := ps.indexed.flatMap fun (i,d) => programCells (64+i*56) d
  let dir := Directory.mk (up (headerSize rs.length)) t.start t.shoff t.count (hdr ++ ph) t.cells
    (ScriptFill.padding (outputs rs) (slots rs) machine)
  ⟨j.source,placement j rs,dir,[]⟩

def arrange (xs : List Spec) (j : Job) (external : Option ByteArray) : ResultOf (List Region) := do
  let some src := j.options.script | throw "missing overlay script"
  let some size := headers j.options (external.map Packing.ScriptLayout.tableSize)
    | throw "missing overlay headers"
  let some p := Packing.ScriptLayout.replay src j size | throw "invalid overlay script placement"
  let rs := allocate (external.map loads) (up (headerSize p.groups.length)) p.groups
  need (external.isSome || !src.contains "SIZEOF_HEADERS" || headerSize rs.length == size)
    "unstable overlay header size"
  need (decide (Valid xs j rs)) "invalid overlay members, load ranges or cross references"
  return rs

def prepare (xs : List Spec) (j : Job) (machine := 62) (flags := 0) : ResultOf Runtime.Image := do
  let rs ← arrange xs j none
  need ((tables j rs).encodable && (image j rs machine flags).dir.size ≤ Relr.Mapping.limit &&
    ScriptPhdr.affordable (up (headerSize rs.length)) rs) "invalid overlay file size"
  return image j rs machine flags

end LinkReference.Overlay
