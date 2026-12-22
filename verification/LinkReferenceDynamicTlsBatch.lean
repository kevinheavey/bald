import LinkReferenceDynamicTlsLibrary

/-! Allocate named TLS slots after ordinary GOT pointers. Both use
one GOT, including under RELRO. The TLS relocations also participate
in the layout pass that assigns RELATIVE addends and frame addresses. -/
namespace LinkReference.Dynamic.TlsUse
open Relr.Elf
open Relr.Dynamic.Tls (Module)
open Relr.Dynamic.Runtime (Record)

def target (m : Map) (us : List Use) (s : Slot) (base : Nat) :=
  addr m ".got" + (base+offsetOf us s)

def field (m : Map) (u : Use) := addr m ".text"+u.field

/-- Supply a witness placement to each TLS library. Actual runtime
module IDs and static TP offsets never appear in the file. -/
def providers (libs : List ByteArray) : Except String (List Supply) := do
  let mut result := []
  let mut pos := 0
  for (i,b) in libs.indexed do
    let d ← Relr.Dynamic.readDir b
    need (!d.soname.isEmpty) "empty TLS dependency"
    let [(index,h)] := d.ss.indexed.filter fun x => x.2.kind == 7 | throw "expected one TLS template"
    let align := number b (number b 32 8+index*56+48) 8
    pos := alignTo (pos+h.memsz) align
    let lib ← Dso.read b (i+1) pos
    need (lib.mod.name != loader && !lib.mod.name.contains 47) "invalid TLS dependency"
    result := lib :: result
  let names := (result.flatMap (·.mod.defs)).map (·.name)
  need (!names.contains resolverName &&
    (result.flatMap Supply.ordinary).all fun f => !names.contains f.name) "conflicting TLS and ordinary names"
  return result.reverse

/-- Only a real PT_TLS advances the static allocation cursor. All
retained libraries contribute to name lookup in command order. -/
structure Inventory where
  direct : List Name
  modules : List Module
  ordinary : List ByteArray
  offers : List Offer
  copyScope : List Relr.Dynamic.Mixed.Image

def hasTemplate (b : ByteArray) :=
  (Relr.Dynamic.readDir b).toOption.any fun d => d.ss.any (·.kind == 7)

def inventory (name : Name) (libs : List ByteArray) : Except String Inventory := do
  let typed ← libs.mapM fun b => do
    let d ← Relr.Dynamic.readDir b
    need (!d.soname.isEmpty && d.soname != loader && !d.soname.contains 47)
      "invalid TLS dependency"
    return (d.soname,d.ss.any (·.kind == 7),b)
  let direct := typed.map Prod.fst
  need (!name.isEmpty && !name.contains 0 && !name.contains 47 && name != loader &&
    decide ((name::direct).Nodup)) "invalid or repeated TLS SONAME"
  let (tls,plain) := typed.partition (·.2.1)
  let ds ← providers (tls.map (·.2.2))
  let modules := ds.map Supply.mod
  let ordinary := plain.map (·.2.2)
  let files ← (snapshots ordinary []).mapM readLibrary
  let mut table := []
  let mut copies := []
  for n in direct do
    if let some d := ds.find? (·.mod.name == n) then
      let tls := d.mod.defs.map fun s => Import.mk s.name 6 n none
      table := ((d.ordinary ++ tls).map (Offer.mk · false)) :: table
      if let some o := d.image then copies := o :: copies
    else
      let some o := files.find? (·.dir.soname == n) | throw "missing ordinary TLS dependency"
      table := Dynamic.offers o :: table
      copies := Provider.image o :: copies
  let scope := table.reverse.flatten
  let names := modules.flatMap fun m => m.defs.map (·.name)
  need (scope.all fun e => e.name != resolverName && (e.kind == 6 || !names.contains e.name))
    "conflicting TLS and ordinary names"
  return ⟨direct,modules,ordinary,scope,copies.reverse⟩

def Inventory.accepts (ds : Inventory) (i : Import) :=
  i == service || ds.offers.any (·.toImport == i)

/-- One private tuple for the LD module base and one per distinct
private GD target. Each fixed second word is installed at link time. -/
def moduleOffset (j : Job) (us : List Use) := first j + bytesFor (slots us)

abbrev PrivateSlot := TlsLocal.PrivateTarget

def privateSlot (u : TlsLocal.Access) : PrivateSlot :=
  if u.gd then some (u.label,u.withinPart) else none

def privateSlots (ls : List TlsLocal.Access) := (ls.map privateSlot).eraseDups

def privateValue (m : Map) : PrivateSlot → Nat
  | none => 0
  | some (label,v) => addr m label - tlsBase m + v

def privateOffset (j : Job) (us : List Use) (ls : List TlsLocal.Access) (k : PrivateSlot) :=
  moduleOffset j us + 16*(privateSlots ls).idxOf k

def moduleRows (j : Job) (us : List Use) (ls : List TlsLocal.Access) : List Rela :=
  (privateSlots ls).map fun k => ⟨".got",privateOffset j us ls k,16,0,0⟩

def staticKeys (ss : List TlsLocal.StaticAccess) :=
  ((ss.filter (!·.direct)).map (·.key)).eraseDups

def staticBytes (ks : List TlsLocal.StaticKey) := (ks.map (·.width)).sum

def staticStart (j : Job) (us : List Use) (ls : List TlsLocal.Access) :=
  moduleOffset j us + 16*(privateSlots ls).length

def staticOffset (j : Job) (us : List Use) (ls : List TlsLocal.Access)
    (ss : List TlsLocal.StaticAccess) (k : TlsLocal.StaticKey) :=
  let ks := staticKeys ss
  staticStart j us ls + staticBytes (ks.take (ks.idxOf k))

def staticRows (j : Job) (us : List Use) (ls : List TlsLocal.Access)
    (ss : List TlsLocal.StaticAccess) (m : Map) : List Rela :=
  (staticKeys ss).map fun k => ⟨".got",staticOffset j us ls ss k,k.kind,0,privateValue m k.target⟩

def inRange (m : Map) (ls : List TlsLocal.Access) (ss : List TlsLocal.StaticAccess) :=
  (ls.all fun u => u.lookup || u.offset m < 2^31) &&
    (ss.all fun u => !u.direct || privateValue m u.key.target < 2^31)

def extra (j : Job) (us : List Use) (ls : List TlsLocal.Access)
    (ss : List TlsLocal.StaticAccess) (m : Map) :=
  j.fixups.relas m j.output.packRelative ++ relocations j us ++ moduleRows j us ls ++
    staticRows j us ls ss m

def layout (us : List Use) (ls : List TlsLocal.Access) (ss : List TlsLocal.StaticAccess) (j : Job) :=
  planBy (extra j us ls ss) j

def reserve (j : Job) (us : List Use) (ls : List TlsLocal.Access)
    (ss : List TlsLocal.StaticAccess) : Job :=
  let size := staticStart j us ls + staticBytes (staticKeys ss)
  let got : Piece := ⟨".got",⟨0,1,3,0,size,0,0,0⟩,8,List.replicate size 0⟩
  let direct := us.map fun u =>
    Direct.mk ".text" u.field ".got" (first j + offsetOf us u.slot) (-4) false
  let ld := (ls.filter (·.lookup)).map fun u =>
    Direct.mk ".text" u.field ".got" (privateOffset j us ls (privateSlot u)) (-4) false
  let fixed := (ss.filter (!·.direct)).map fun u =>
    Direct.mk ".text" u.field ".got" (staticOffset j us ls ss u.key) (-4) false
  if size == 0 then j else
    {j with pieces := j.pieces.filter (·.label != ".got") ++ [got],
            direct := j.direct ++ direct ++ ld ++ fixed}

def patchLocal (m : Map) (j : Job) (us : List Use) (ls : List TlsLocal.Access)
    (ss : List TlsLocal.StaticAccess) (p : Piece) : Piece :=
  if ls.isEmpty && ss.isEmpty then p else
  if p.label == ".got" then
    let ws := (privateSlots ls).map fun k =>
      Relr.FileHistory.word 8 false (privateOffset j us ls k+8) (privateValue m k)
    {p with content := patched p.content ws}
  else if p.label != ".text" then p else
  let ws := (ls.filter (!·.lookup)).map fun u => Relr.FileHistory.word 4 false u.field (u.offset m)
  let ds := (ss.filter (·.direct)).map fun u =>
    Relr.FileHistory.word 4 false u.field (privateValue m u.key.target)
  {p with content := patched p.content (ws ++ ds)}

def row (m : Map) (r : Rela) : Record := ⟨addr m r.label+r.offset,r.kind,r.sym,r.addend,false⟩

def ordinaryRows (j : Job) (m : Map) : List Record :=
  (j.packedPointers m).map (fun p => ⟨p.site m,8,0,p.value m,false⟩) ++
    j.pointers.map (fun r => ⟨addr m r.source+r.offset,1,r.sym,r.addend,false⟩) ++
    (j.fixups.relas m j.output.packRelative).map (row m)

def jumps (j : Job) (m : Map) := j.jumps.indexed.map fun (i,sym) =>
  Record.mk (Relr.Dynamic.PltX86.slot (bases m) i) 7 sym 0 true

/-- An optional import can lack a provider, which needs no library. -/
def needed (names : List Name) (j : Job) :=
  let abi := j.imports.filter fun i =>
    i.kind != 6 && i != service && !i.provider.isEmpty && !names.contains i.provider
  (abi.map Import.provider).eraseDups ++ names ++ if j.imports.contains service then [loader] else []

def requestRows (j : Job) (us : List Use) (ls : List TlsLocal.Access)
    (ss : List TlsLocal.StaticAccess) (m : Map) : List Record :=
  ordinaryRows j m ++ (relocations j us).map (row m) ++
    ((moduleRows j us ls).map (row m) ++ (staticRows j us ls ss m).map (row m) ++
      j.copyRows.map (row m) ++ jumps j m)

/-- The layout and relocations of an image, which its checks read once
or more for every row. -/
structure Placed (j : Job) (us : List Use) (ls : List TlsLocal.Access)
    (ss : List TlsLocal.StaticAccess) where
  layout : Layout
  rows : List Record
  layout_eq : layout = TlsUse.layout us ls ss j
  rows_eq : rows = requestRows j us ls ss layout.spots

def place (j : Job) (us : List Use) (ls : List TlsLocal.Access)
    (ss : List TlsLocal.StaticAccess) : Placed j us ls ss :=
  let l := layout us ls ss j
  ⟨l,requestRows j us ls ss l.spots,rfl,rfl⟩

structure Image where
  job : Job
  sites : List Use
  modules : List Module
  localSites : List TlsLocal.Access
  staticSites : List TlsLocal.StaticAccess
  direct : List Name
  abi : List Import
  placed : Placed job sites localSites staticSites

def Image.width (x : Image) (r : Record) :=
  if r.kind == 5 then
    (x.job.exports[r.index-(x.job.imports.length+1)]?).map (·.size) |>.getD 0
  else TlsUse.width r

def Image.layout (x : Image) := TlsUse.layout x.sites x.localSites x.staticSites x.job

private def Image.placedLayout (x : Image) := x.placed.layout

@[csimp] theorem Image.layout_eq : Image.layout = Image.placedLayout :=
  funext fun x => x.placed.layout_eq.symm

def requests (x : Image) :=
  let m := x.layout.spots
  ordinaryRows x.job m ++ (relocations x.job x.sites).map (row m) ++
    ((moduleRows x.job x.sites x.localSites).map (row m) ++
      (staticRows x.job x.sites x.localSites x.staticSites m).map (row m) ++
      x.job.copyRows.map (row m) ++ jumps x.job m)

private def placedRequests (x : Image) := x.placed.rows

@[csimp] theorem requests_eq : requests = placedRequests := by
  funext x
  rw [placedRequests,x.placed.rows_eq,x.placed.layout_eq]
  rfl

/-- GNU ld can place descriptors in DT_JMPREL. The reference emits
them in DT_RELA. Both contain the same 16-byte request. -/
def RowsAt (m : Model) (p i : Nat) (plt : Bool) (rs : List Record) :=
  match m with
  | .gd => Record.mk p 16 i 0 false ∈ rs ∧ Record.mk (p+8) 17 i 0 false ∈ rs
  | .ie => Record.mk p 18 i 0 false ∈ rs
  | .desc => Record.mk p 36 i 0 plt ∈ rs

abbrev HasRows (m : Model) (p i : Nat) (rs : List Record) := RowsAt m p i false rs

instance (m p i plt rs) : Decidable (RowsAt m p i plt rs) := by
  cases m <;> unfold RowsAt <;> infer_instance

def Safe (x : TlsUse.Image) (o : Relr.Dynamic.Mixed.Image) (n p w : Nat) :=
  Relr.Mapping.mapRange o.dir.ss n p w = some p ∧
    ∀ r ∈ TlsUse.requests x, r.offset+x.width r ≤ p ∨ p+w ≤ r.offset

instance (x o n p w) : Decidable (Safe x o n p w) := by
  unfold Safe
  infer_instance

/-- Retain the source placement for comparisons with a second DSO.
An ordinary link only needs the first component. -/
def assemble (soname : Name) (objects libs : List ByteArray)
    (now : Bool := false) (runpath : Option Name := none)
    (output : OutputOptions := {}) (runtime : List ByteArray := []) : Except String (Image × Batch.Input) := do
  checkPath runpath
  let ds ← inventory soname libs
  let files ← objects.indexed.mapM fun (i,b) => Batch.read objects i b true
  let globals := files.flatMap Batch.globals
  need (globals.all fun s => s.kind != 6 || s.sect != 0 || TlsLocal.moduleSymbol s ||
    globals.any (fun t => t.sect != 0 && t.kind == 6 && t.name == s.name) ||
    ds.offers.any fun t => t.kind == 6 && t.name == s.name) "unresolved TLS import"
  let x ← Batch.assemble soname none none files (ds.ordinary.map InputFile.raw) (runtime.map InputFile.raw)
    {functions := [service], offers := some ds.offers}
  need (!x.job.extended) "unsupported indirect TLS dependency"
  let us := x.imported
  let ls := x.localSites
  let ss := x.staticSites
  let defs := x.job.exports.filter (·.kind == 6)
  need (x.tls.isEmpty && defs.all fun s =>
    s.info == 0x16 && s.other == 0 && s.size > 0 && !s.name.contains 64)
    "expected strong unversioned public TLS definitions"
  need (TlsLocal.complete ls &&
    (!us.isEmpty || !ls.isEmpty || !ss.isEmpty || !defs.isEmpty || !ds.modules.isEmpty) &&
    x.job.imports.all ds.accepts)
    "expected TLS accesses or definitions"
  let j := reserve {x.job with now, runpath, output, needed := needed ds.direct x.job} us ls ss
  let j ← FrameIndex.attach (layout us ls ss) j (files.flatMap Batch.ObjectFile.frames) x.bases
  let m := (layout us ls ss j).spots
  need (inRange m ls ss) "DTPOFF32 overflow"
  let j := {j with pieces := j.pieces.map (patchLocal m j us ls ss)}
  return (⟨j,us,ds.modules,ls,ss,ds.direct,[service],place j us ls ss⟩,x)

def prepare (soname : Name) (objects libs : List ByteArray)
    (now : Bool := false) (runpath : Option Name := none)
    (output : OutputOptions := {}) (runtime : List ByteArray := []) : Except String Image := do
  return (← assemble soname objects libs now runpath output runtime).1

end LinkReference.Dynamic.TlsUse
