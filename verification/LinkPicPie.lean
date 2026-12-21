import LinkPicGot
import LinkPicStartup

/-! A static PIE uses the same virtual places and fields as a static
executable. Only pointers to image-relative definitions move. Derive
a manifest before writing, measure the read-only table before final
placement and check it independently through PT_DYNAMIC. -/
namespace LinkReference.Pic
open LinkObjects LinkPlan LinkLayout Relr.Elf

abbrev Manifest := List Relr.Mixed.Field

def wordSpec (relative : Bool) (f : Field) : Relr.Mixed.Field :=
  ⟨f.place,if relative then .implicit else .fixed,Form.wide.bits f.expression⟩

def manifest (j : Job) (l : Layout) (got : Base) (relax : Bool) : ResultOf Manifest := do
  let keys := gotKeys j relax
  let mut words := (keys ++ anchor j keys).map fun k => wordSpec (moving j k) (pointer j l got keys k)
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
        need (!relative || (partPermissions p == 6 && f.place % 2 == 0))
          "RELR needs an even writable pointer"
        words := wordSpec relative f :: words
      | .abs32 | .signed32 =>
        need (!relative) "absolute 32-bit address in static PIE"
      | .pc32 | .plt32 | .pc64 =>
        need relative "PC-relative use of a fixed address"
      | .size32 | .size64 | .literal => pure ()
  return words.mergeSort fun x y => decide (x.site ≤ y.site)

/-- Read the emitted program headers and the mapped words, without
using the section table, planned offsets or the bootstrap. -/
def verifyRelative (fs : Manifest) (b : ByteArray) : Bool :=
  match Relr.Elf.parse b with
  | .error _ => false
  | .ok e => e.width == 8 && certify b e fs (!(packedSites fs).isEmpty) false

def dynamicBytes (table size : Nat) :=
  let tags := if size == 0 then [] else [36,table,35,size,37,8]
  -- DT_FLAGS_1 = DF_1_PIE, DT_NULL
  Relr.serialize 8 false (tags ++ [0x6ffffffb,0x08000000,0,0])

def pieHeader (strtab : Nat) (s : AllocSection) : SectionHeader :=
  let h := OutputTables.allocatedHeader s
  if s.name == LinkReserved.ascii ".relr.dyn" then { h with kind := 19, stride := 8 }
  else if s.name == LinkReserved.ascii ".dynamic" then
    { h with kind := 6, stride := 16, link := strtab }
  else h

def pieDirectory (j : Job) (entry : Nat) (dyn : Base) (size : Nat) : Directory :=
  let t := outputTables j
  let ph := programs j ++ [Program.linear ⟨2,dyn.file,dyn.address,size,size⟩ 6 8]
  let count := t.allocated.length+4
  let hdr := elfHeader t.osabi entry ph.length t.shoff count 3
  let rows := ph.indexed.flatMap fun (i,d) => programCells (64+i*56) d
  let hs := OutputTables.nullHeader :: t.allocated.map (pieHeader (t.allocated.length+2)) ++
    [t.symtab,t.strtab,t.shstrtab]
  ⟨beginAt j,t.symoff,t.shoff,count,hdr ++ rows,t.cellsWithHeaders hs⟩

/-- Size RELR before adding the read-only table and startup code.
They shift the writable run as a unit. Re-encode the final addresses
and check the size before emitting a single byte. -/
def piePlan (j : Job) (relax : Bool) : ResultOf (Plan × Manifest) := do
  let base := withGot j relax
  let id := freshId j
  let initial ← manifest j (layout base) (atId (layout base) id) relax
  let size := 8 * (Relr.encode 8 (packedSites initial)).length
  let extra := if size == 0 then [] else
    [synthetic j (id+1) ".pic.start" startupSize 6 16,
     synthetic j (id+2) ".relr.dyn" size 2 8]
  let dynSize := (dynamicBytes 0 size).length
  let out := { base with parts := base.parts ++ extra ++
    [synthetic j (id+3) ".dynamic" dynSize 3 8] }
  let l := layout out
  need (decide (Supported out) && covered j.source l &&
    56*((programs out).length+1) ≤ 65536 && 64+56*((programs out).length+1) ≤ beginAt out)
    "invalid static PIE placement"
  let got := atId l id
  let stub := atId l (id+1)
  let table := atId l (id+2)
  let dyn := atId l (id+3)
  let fs ← manifest j l got relax
  let wire := Relr.emit 8 false (packedSites fs) 0
  need (wire.length == size) "unstable RELR size"
  let entry := target l j.start
  let start := if size == 0 then entry else stub.address
  let code := if size == 0 then [] else startup stub table.address size entry
  let metadata := literals table 0 wire ++ literals dyn 0 (dynamicBytes table.address size)
  return (⟨pieDirectory out start dyn dynSize,fields j l got relax ++ code ++ metadata⟩,fs)

end LinkReference.Pic
