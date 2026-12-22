import LinkPicGot
import LinkPicStartup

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

def bodyWords (j : Job) (l : Layout) (pack : Bool) : ResultOf Manifest := do
  let mut words := []
  for p in j.parts do
    need (p.alignment ≤ page) "static PIE requires at most page alignment"
    for a in p.block.sites do
      let relative := moving j a.key
      if let some code := p.got.lookup a.offset then
        -- Slot offsets, table-PC, and symbol-table differences are
        -- invariant. Only the pointed-to slots need loader actions.
        need (!fromGot code || relative) "fixed address relative to GOT in static PIE"
        continue
      match a.kind with
      | .abs64 =>
        let f := place l (LinkResolve.lookup j.source.input) a
        need (!relative || partPermissions p == 6) "relative relocation needs a writable pointer"
        words := wordSpec pack relative f :: words
      | .abs32 | .signed32 =>
        need (!relative) "absolute 32-bit address in static PIE"
      | .pc32 | .plt32 | .pc64 =>
        need relative "PC-relative use of a fixed address"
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

def dynamicBytes (table size rela n str sym hash : Nat) :=
  let tags := if size == 0 then [] else [36,table,35,size,37,8]
  -- DT_RELA, DT_RELASZ, DT_RELAENT and DT_RELACOUNT.
  let rest := if n == 0 then [] else [7,rela,8,n,9,24,0x6ffffff9,n/24]
  -- DT_STRTAB, DT_STRSZ, DT_SYMTAB, DT_SYMENT and DT_HASH.
  let lookup := [5,str,10,1,6,sym,11,24,4,hash]
  -- DT_FLAGS_1 = DF_1_PIE, DT_NULL
  Relr.serialize 8 false (tags ++ rest ++ lookup ++ [0x6ffffffb,0x08000000,0,0])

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
  -- Reserve one more Elf64_Phdr for PT_DYNAMIC before placing the
  -- note. Its section and both program headers share that offset.
  let off := noteStart j + 56
  let t := outputTables j off
  let ph := programs j off ++ [Program.linear ⟨2,dyn.file,dyn.address,size,size⟩ 6 8]
  let count := t.count
  let hdr := elfHeader t.osabi entry ph.length t.shoff count 3
  let rows := ph.indexed.flatMap fun (i,d) => programCells (64+i*56) d
  ⟨beginAt j,t.start,t.shoff,count,hdr ++ rows ++ literalCells off j.propertyBytes,
    t.cellsWithHeaders (pieHeaders t),Startup.padding (slots j)⟩

/-- Size both tables before adding them and the startup code.
They shift the writable run as a unit. Re-encode the final addresses
and check the size before emitting a single byte. -/
def piePlan (j : Job) (relax pack : Bool) : ResultOf (Plan × Manifest) := do
  need (!j.parts.any fun p => p.name == LinkReserved.ascii ".hash") "reserved static PIE section .hash"
  let base := withGot j relax
  let id := freshId j
  let initial ← manifest j (layout base) (atId (layout base) id) relax pack
  let size := 8 * (Relr.encode 8 (packedSites initial)).length
  let n := 24 * (residual initial).length
  let extra := if size + n == 0 then [] else
    [synthetic j (id+1) ".pic.start" (startupSize size n) 6 16] ++
    (if size == 0 then [] else [synthetic j (id+2) ".relr.dyn" size 2 8]) ++
    (if n == 0 then [] else [synthetic j (id+4) ".rela.dyn" n 2 8])
  let dynSize := (dynamicBytes 0 size 0 n 0 0 0).length
  let out := { base with parts := base.parts ++ extra ++
    [synthetic j (id+3) ".dynamic" dynSize 3 8,
     synthetic j (id+5) ".dynstr" 1 2 1,
     synthetic j (id+6) ".dynsym" 24 2 8,
     synthetic j (id+7) ".hash" emptyHash.length 2 4] }
  let l := layout out
  need (decide (Supported out) && covered j.source l &&
    56*(phCount out+1) ≤ 65536 && headerEnd out + 56 ≤ beginAt out)
    "invalid static PIE placement"
  let got := atId l id
  let stub := atId l (id+1)
  let table := atId l (id+2)
  let dyn := atId l (id+3)
  let rela := atId l (id+4)
  let str := atId l (id+5)
  let sym := atId l (id+6)
  let hash := atId l (id+7)
  let fs ← manifest j l got relax pack
  let wire := Relr.emit 8 false (packedSites fs) 0
  let rows := relaBytes fs
  need (wire.length == size && rows.length == n) "unstable relative relocation size"
  let entry := target l j.start
  let start := if size + n == 0 then entry else stub.address
  let code := if size + n == 0 then [] else
    startup stub table.address size rela.address n entry
  let metadata := literals table 0 wire ++ literals rela 0 rows ++
    literals str 0 [0] ++ literals sym 0 (List.replicate 24 0) ++ literals hash 0 emptyHash ++
    literals dyn 0 (dynamicBytes table.address size rela.address n str.address sym.address hash.address)
  return (⟨pieDirectory out start dyn dynSize,fields j l got relax ++ code ++ metadata⟩,fs)

end LinkReference.Pic
