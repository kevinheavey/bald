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

def dynamicBytes (table size rela n : Nat) :=
  let tags := if size == 0 then [] else [36,table,35,size,37,8]
  -- DT_RELA, DT_RELASZ, DT_RELAENT and DT_RELACOUNT.
  let rest := if n == 0 then [] else [7,rela,8,n,9,24,0x6ffffff9,n/24]
  -- DT_FLAGS_1 = DF_1_PIE, DT_NULL
  Relr.serialize 8 false (tags ++ rest ++ [0x6ffffffb,0x08000000,0,0])

def pieHeader (strtab : Nat) (s : AllocSection) : SectionHeader :=
  let h := OutputTables.allocatedHeader s
  if s.name == LinkReserved.ascii ".relr.dyn" then { h with kind := 19, stride := 8 }
  else if s.name == LinkReserved.ascii ".rela.dyn" then
    { h with kind := 4, stride := 24, link := strtab-1 }
  else if s.name == LinkReserved.ascii ".dynamic" then
    { h with kind := 6, stride := 16, link := strtab }
  else h

def pieDirectory (j : Job) (entry : Nat) (dyn : Base) (size : Nat) : Directory :=
  -- Reserve one more Elf64_Phdr for PT_DYNAMIC before placing the
  -- note. Its section and both program headers share that offset.
  let off := noteStart j + 56
  let t := outputTables j off
  let ph := programs j off ++ [Program.linear ⟨2,dyn.file,dyn.address,size,size⟩ 6 8]
  let count := t.allocated.length+4
  let hdr := elfHeader t.osabi entry ph.length t.shoff count 3
  let rows := ph.indexed.flatMap fun (i,d) => programCells (64+i*56) d
  let hs := OutputTables.nullHeader :: t.allocated.map (pieHeader (t.allocated.length+2)) ++
    [t.symtab,t.strtab,t.shstrtab]
  ⟨beginAt j,t.symoff,t.shoff,count,hdr ++ rows ++ literalCells off j.propertyBytes,
    t.cellsWithHeaders hs⟩

/-- Size both tables before adding them and the startup code.
They shift the writable run as a unit. Re-encode the final addresses
and check the size before emitting a single byte. -/
def piePlan (j : Job) (relax pack : Bool) : ResultOf (Plan × Manifest) := do
  let base := withGot j relax
  let id := freshId j
  let initial ← manifest j (layout base) (atId (layout base) id) relax pack
  let size := 8 * (Relr.encode 8 (packedSites initial)).length
  let n := 24 * (residual initial).length
  let extra := if size + n == 0 then [] else
    [synthetic j (id+1) ".pic.start" (startupSize size n) 6 16] ++
    (if size == 0 then [] else [synthetic j (id+2) ".relr.dyn" size 2 8]) ++
    (if n == 0 then [] else [synthetic j (id+4) ".rela.dyn" n 2 8])
  let dynSize := (dynamicBytes 0 size 0 n).length
  let out := { base with parts := base.parts ++ extra ++
    [synthetic j (id+3) ".dynamic" dynSize 3 8] }
  let l := layout out
  need (decide (Supported out) && covered j.source l &&
    56*(phCount out+1) ≤ 65536 && headerEnd out + 56 ≤ beginAt out)
    "invalid static PIE placement"
  let got := atId l id
  let stub := atId l (id+1)
  let table := atId l (id+2)
  let dyn := atId l (id+3)
  let rela := atId l (id+4)
  let fs ← manifest j l got relax pack
  let wire := Relr.emit 8 false (packedSites fs) 0
  let rows := relaBytes fs
  need (wire.length == size && rows.length == n) "unstable relative relocation size"
  let entry := target l j.start
  let start := if size + n == 0 then entry else stub.address
  let code := if size + n == 0 then [] else
    startup stub table.address size rela.address n entry
  let metadata := literals table 0 wire ++ literals rela 0 rows ++
    literals dyn 0 (dynamicBytes table.address size rela.address n)
  return (⟨pieDirectory out start dyn dynSize,fields j l got relax ++ code ++ metadata⟩,fs)

end LinkReference.Pic
