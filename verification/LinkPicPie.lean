import LinkPicPlacement
import LinkPicAlignment

/-! A static PIE uses the same virtual places and fields as a static
executable. Only pointers to image-relative definitions move. Derive
a manifest before writing, measure both read-only tables before final
placement and check it independently through PT_DYNAMIC. -/
namespace LinkReference.Pic
open LinkObjects LinkPlan LinkLayout Relr.Elf

abbrev Manifest := List Relr.Mixed.Field

def wordSpec (pack relative : Bool) (f : Field) : Relr.Mixed.Field :=
  let kind : Relr.Mixed.Kind :=
    if !relative then .fixed else if pack && f.place % 2 == 0 then .implicit else .explicit
  ⟨f.place,kind,Form.wide.bits f.expression⟩

/-- Compilers guard a call to an optional function with a test of its
address. The call itself then names link-time address zero, which the
guard never reaches. A data reference has no such guard. -/
def absentCall (j : Job) (a : Site) (code : Option Nat) : Bool :=
  a.weakUndef && (a.key.bind (LinkResolve.lookup j.source.input)).isNone &&
    (a.kind == .plt32 || code == some 31)

def bodyWords (j : Job) (l : Layout) (pack : Bool) : ResultOf Manifest := do
  let mut words := []
  for p in j.parts do
    for a in p.block.sites do
      let relative := moving j a.key
      if let some code := p.got.lookup a.offset then
        -- Slot offsets, table-PC, and symbol-table differences are
        -- invariant. Only the pointed-to slots need loader actions.
        need (!fromGot code || relative || absentCall j a (some code)) "fixed address relative to GOT in static PIE"
        continue
      match a.kind with
      | .abs64 =>
        let f := place l (LinkResolve.lookup j.source.input) a
        need (!relative || partPermissions p == 6) "relative relocation needs a writable pointer"
        words := wordSpec pack relative f :: words
      | .abs32 | .signed32 =>
        need (!relative) "absolute 32-bit address in static PIE"
      | .abs8 | .abs16 =>
        need (!relative) "narrow absolute address in static PIE"
      | .pc8 | .pc16 | .pc32 | .plt32 | .pc64 =>
        need (relative || absentCall j a none) "PC-relative use of a fixed address"
      | .size32 | .size64 | .literal => pure ()
  return words

def manifest (j : Job) (l : Layout) (got : Base) (relax pack : Bool) : ResultOf Manifest := do
  let words ← bodyWords j l pack
  let keys := gotKeys j relax
  let slots := (keys ++ anchor j keys).map fun k => wordSpec pack (moving j k) (pointer j l got keys k)
  return (words ++ slots).mergeSort fun x y => decide (x.site ≤ y.site)

/-- Read the emitted program headers and the mapped words, without
using the section table, planned offsets or the bootstrap. -/
def verifyRelative (fs : Manifest) (b : ByteArray) : Bool :=
  match Relr.Elf.parse b with
  | .error _ => false
  | .ok e => e.width == 8 && certify b e fs (!(packedSites fs).isEmpty) true

def residual (fs : Manifest) :=
  fs.filter fun f => f.kind == .explicit

def relaBytes (fs : Manifest) :=
  Relr.serialize 8 false ((residual fs).flatMap fun f => [f.site,8,f.addend])

/-- There are no imports or exports. The SysV table has one empty bucket
and one chain entry, for the null symbol at index zero. -/
private def emptyHash := Relr.serialize 4 false [1,1,0,0]

def pieHeader (str sym : Nat) (s : AllocSection) : SectionHeader :=
  let h := OutputTables.allocatedHeader s
  if s.name == LinkReserved.ascii ".relr.dyn" then { h with kind := 19, stride := 8 }
  else if s.name == LinkReserved.ascii ".rela.dyn" then
    { h with kind := 4, stride := 24, link := sym }
  else if s.name == LinkReserved.ascii ".dynamic" then
    { h with kind := 6, stride := 16, link := str }
  else if s.name == LinkReserved.ascii ".dynstr" then { h with kind := 3 }
  else if s.name == LinkReserved.ascii ".dynsym" then
    { h with kind := 11, stride := 24, link := str, info := 1 }
  else if s.name == LinkReserved.ascii ".hash" then
    { h with kind := 5, stride := 4, link := sym }
  else h

def pieIndex (t : OutputTables) (name : String) :=
  (t.allocated.map AllocSection.name).idxOf (LinkReserved.ascii name) + 1

/-- Allocated sections must not depend on the removable .symtab or .strtab.
Use the final one-based section indices after packing. -/
def pieHeaders (t : OutputTables) :=
  let header := pieHeader (pieIndex t ".dynstr") (pieIndex t ".dynsym")
  t.firstHeader :: t.allocated.map header ++
    ([t.symtab,t.strtab] ++ t.indexHeaders ++ [t.shstrtab])

def pieDirectory (j : Job) (entry : Nat) (dyn : Base) (size : Nat) : Directory :=
  let off := noteStart j + 56
  let t := pieOutputTables j
  let ph := piePrograms j dyn size
  let count := t.count
  let hdr := elfHeader t.osabi entry ph.length t.shoff count 3
  let rows := ph.indexed.flatMap fun (i,d) => programCells (64+i*56) d
  ⟨beginAt j,t.start,t.shoff,count,hdr ++ rows ++ literalCells off j.propertyBytes,
    t.cellsWithHeaders (pieHeaders t),ScriptFill.padding (outputs j) (slots j)⟩

def LookupParts (j : Job) :=
  ∀ name ∈ [".dynamic",".dynstr",".dynsym",".hash"],
    LinkReserved.ascii name ∈ (pieOutputTables j).allocated.map AllocSection.name

instance (j : Job) : Decidable (LookupParts j) := by
  unfold LookupParts
  infer_instance

def TableLayout (j : Job) : Prop :=
  LookupParts j ∧ (∀ p ∈ j.parts, p.note = true → j.options.script = none) ∧
  intactTables (outputs j) = true

instance (j : Job) : Decidable (TableLayout j) := by
  unfold TableLayout
  infer_instance

structure Payload where
  entry : Nat
  code : List Field
  metadata : List Field

/-- Both plain and runtime PIEs use exactly the same bootstrap, table
addresses and dynamic directory, independent of the layout engine. -/
def piePayload (j : Job) (l : Layout) (id : Nat) (wire rows : List Nat) : Payload :=
  let size := wire.length
  let n := rows.length
  let stub := atId l (id+1)
  let table := atId l (id+2)
  let dyn := atId l (id+3)
  let rela := atId l (id+4)
  let str := atId l (id+5)
  let sym := atId l (id+6)
  let hash := atId l (id+7)
  let entry := target l j.start
  let start := if size + n == 0 then entry else stub.address
  let code := if size + n == 0 then [] else
    startup stub table.address size rela.address n entry
  let metadata := literals table 0 wire ++ literals rela 0 rows ++
    literals str 0 [0] ++ literals sym 0 (List.replicate 24 0) ++ literals hash 0 emptyHash ++
    literals dyn 0 (dynamicBytes table.address size rela.address n str.address sym.address hash.address)
  ⟨start,code,metadata⟩

/-- Recheck the final addresses, sizes and table extents before writing. -/
def piePlan (j : Job) (relax pack : Bool) : ResultOf (Plan × Manifest) := do
  let reserved := reservedInput j
  need reserved.isNone ("reserved static PIE section " ++ reserved.getD "")
  let shape ← placement j relax pack
  let id := freshId j
  let size := shape.sizes.relr
  let n := shape.sizes.rela
  let dynSize := (dynamicBytes 0 size 0 n 0 0 0).length
  let out := extend j relax shape
  let l := layout out
  need (decide (Supported out) && covered j.source l &&
    56*(phCount out+1) ≤ 65536 && headerEnd out + 56 ≤ beginAt out)
    "invalid static PIE placement"
  let got := atId l id
  let dyn := atId l (id+3)
  let fs ← manifest j l got relax pack
  let wire := Relr.emit 8 false (packedSites fs) 0
  let rows := relaBytes fs
  need (wire.length == size && rows.length == n && decide (TableLayout out))
    "invalid static PIE table layout or unstable relative relocation size"
  need (decide (Aligned j l (piePrograms out dyn dynSize) ∧
    PieScript.Replayed j.options.script out l (noteStart out + 56) ∧
    DynamicMapped (piePrograms out dyn dynSize)))
    "invalid static PIE load alignment or script replay"
  let image := piePayload j l id wire rows
  return (⟨pieDirectory out image.entry dyn dynSize,
    fields j l got relax ++ image.code ++ image.metadata,target l j.start⟩,fs)

end LinkReference.Pic
