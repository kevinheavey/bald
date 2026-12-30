import SystemLinkMeaningOwn
import SystemLinkCompare

/-! Where another linker put everything, for the check of `Meaning.Means`. The comparison searches, and nothing depends on how:
the check looks at every place itself. -/
namespace SystemLink.Meaning
open Std Relr.Elf

/-- Where strings and constants are, and the PLT entries that stand for indirect functions: the first place that a reference leads to. -/
def spots (c : Case) : HashMap (Section × Nat) Nat := Id.run do
  let mut out := {}
  for (i,base) in c.present do
    let d := c.data i
    for r in d.relocs do
      let some rule := X86.rule r.code | continue
      let k := c.link.key c.program.atoms[i]!.file r.symbol
      let .inside g n off := c.place k | continue
      let s := c.link.source.files[g]!.sections[n]!
      if Case.threadCode r.code || !(Case.mergeable s || c.indirect k) then continue
      let some raw := c.number (base+r.offset) rule.width | continue
      let there := Case.signed rule.width raw
      let less := fun (n : Int) => (n % 2^64).toNat
      let target := less ((base+r.offset : Nat)+there-r.addend)
      let places := match rule.value with
        | .address => match c.view.word c.bytes (base+r.offset) with
          | some (.moved n) => [(less (n-r.addend),r.addend)]
          -- A resolver or the loader fills it, whatever is there now.
          | none | some (.found ..) => []
          | _ => [(less (raw-r.addend),r.addend),(less (there-r.addend),r.addend)]
        | .relative => [(target,if d.code then r.addend+4 else r.addend)]
        -- Code of the large model counts from the start of the table.
        | .fromTable => [(less ((c.table.getD 0 : Nat)+there-r.addend),r.addend)]
        | .slotOffset .address => (match c.view.word c.bytes (less ((c.table.getD 0 : Nat)+there-r.addend)) with
          | some (.moved n) | some (.fixed n) => [(n,(0 : Int))]
          | _ => [])
        -- The word in the GOT, or what replaced it.
        | _ => (match c.view.word c.bytes target with | some (.moved n) | some (.fixed n) => [n] | _ => []).map (·,(0 : Int)) ++ [(target,0),(less there,0)]
      for (a,addend) in places do
        if Case.mergeable s then
          let addend := if c.plan.kind k == 3 then max 0 addend else 0
          -- The end of an entry counts for it.
          for back in [0,1] do
            let (offset,a) := ((off+addend).toNat-back,less (a+addend)-back)
            let first := Case.entryStart s offset
            if offset < s.size && offset-first ≤ a && c.keeps s first (a-(offset-first)) then
              if (offset == (off+addend).toNat || offset+1 == s.size) then
                out := out.insertIfNew ((g,n),first) (a-(offset-first))
        -- A call through the GOT can become a direct one, which doesn't show the address of the function.
        else if r.code != 4 && !([9,41].contains r.code && r.offset ≥ 2 && Relr.Elf.bytes d.data (r.offset-2) == 0xff) && c.calls a k true then out := out.insertIfNew ((g,n),off) a
  -- Other modules can find a constant or an indirect function that no reference here leads to.
  for k in if c.loaded then exportable c.options c.link else [] do
    let .inside g n off := c.place k | continue
    let s := c.link.source.files[g]!.sections[n]!
    let some y := (c.places.row[k]?).bind (c.view.symbol c.bytes) | continue
    if c.indirect k && c.calls y.value k true then out := out.insertIfNew ((g,n),off) y.value
    let first := Case.entryStart s off
    if Case.mergeable s && off < s.size && off-first ≤ y.value && c.keeps s first (y.value-(off-first)) then
      out := out.insertIfNew ((g,n),first) (y.value-(off-first))
  -- Other files can use the address of a function that this one only calls.
  for (k,row) in c.places.row do
    if let .inside g n off := c.place k then
      if c.indirect k then
        if let some s := c.view.symbol c.bytes row then
          if c.calls s.value k true then out := out.insertIfNew ((g,n),off) s.value
  return out

/-- How many dynamic symbols there are. The hash table of GNU ld says too few if the file defines no name, but relocations show them. A wrong
file can ask for more than its size allows. -/
def symbolCount (v : View) (b : ByteArray) : Nat := min (b.size/24) <| v.entries.foldl (init := Compare.count v b) fun n e => max n (if e.row == 0 then 0 else e.row+1)

/-- The places in a file that agrees with a plan. -/
def ofAgreement {x : Image} {b : ByteArray} {f : Option Compare.Folding} (a : Compare.Agreement x b f) (p : Selection) : Places :=
  let count := symbolCount a.view b
  { base := a.report.sections.fold (fun m i base => m.insert (x.plan.atoms[i]!.file,x.plan.atoms[i]!.data.index) base) {}
    edge := a.report.edges, row := exportRows p a.view b count, count, startup := a.startup }

/-- The same with the places of merged constants. -/
def found {x : Image} {b : ByteArray} {f : Option Compare.Folding} (a : Compare.Agreement x b f) (p : Selection) : Places :=
  let w := (ofAgreement a p).paired
  match File.open b w.startup with
  | .ok file => {w with spot := spots ⟨p,w,file⟩}
  | .error _ => w

end SystemLink.Meaning
