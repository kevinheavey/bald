import UnwindRegistered
import SystemLinkMeaningFind
import LinkReferenceDriver
import LinkReferenceUnfold

/-! Find the unwind records of finished files, and check that a `Listing` describes them. Then change single bytes of records and of
the search table, which has to be noticed. The arguments are files, `--` and those of the linker. -/
namespace SystemLink.Stages
open Std Relr LinkReference LinkReference.Command Meaning

/-- The records as the search table has them, or else all in the output section. GNU ld can leave out the zero word at its end if
no code walks it. Then nothing leads to them. -/
def Listing.ofFile (c : Case) (ds : List Described) : Listing :=
  let rows := match c.view.unwind c.bytes with
    | some (_,rows) => rows
    | none => match LinkFinish.Image.read c.bytes with
      | .ok i => ((i.rows.find? (·.name == ".eh_frame".toUTF8)).bind fun r => c.listing r.addr).getD #[]
      | .error _ => #[]
  ds.map fun d => ((Listing.codeOf c d).map fun code => if rows.isEmpty then 0 else (Unwind.lookup rows code).2).getD 0

private def failed (c : Case) (l : Listing) (ds : List Described) : List String := (l.conditions c ds).filterMap fun x => if x.2 then none else some x.1

/-- Other files, each with one byte changed where it matters: the address and the length of the code, an instruction, and a row of the table. -/
def damages (c : Case) (l : Listing) (ds : List Described) : List (String × ByteArray) :=
  let flip := fun (what : String) (p : Option Nat) => p.toList.map fun p => (what,c.bytes.set! p (c.bytes[p]! ^^^ 0x11))
  let step := max 1 (ds.length/6)
  let some_ := ((ds.zip l).zipIdx.filter (·.2 % step == 0)).map (·.1)
  some_.flatMap (fun (d,a) =>
    let first := (Frames.instructions (c.data d.atom).data d.header.start d.encoding d.record.start).toOption
    flip "address" (c.near (a+8) 1) ++ flip "header" (c.near (a+4-((c.number (a+4) 4).getD 0)+12) 1) ++
      flip "rules" (first.bind fun n => if n < d.record.size then c.near (a+n) 1 else none)) ++
    if !c.options.frameHeader then [] else match c.view.segments.find? (·.kind == 0x6474e550), c.view.unwind c.bytes with
      | some s, some (_,rows) => some_.flatMap fun (d,_) => (Listing.codeOf c d).toList.flatMap fun code =>
        flip "row" (c.near (s.vaddr+12+8*Unwind.search rows code rows.size 0 rows.size+4) 1)
      | _, _ => []

/-- The sizes of `.eh_frame` and of its table, and what they should be: the `room` for the inputs, the records that a linker makes for its own
PLT, the end marker, and the head of the table. This is about all sections that the command selects, since the search for places finds only those that
the program can reach. The last list has the parts. -/
def measured (c : Case) : SystemLink.Result (List Nat × List Nat × List Nat) := do
  let ds ← described c.program fun _ => true
  let i ← LinkFinish.Image.read c.bytes
  let section_ := fun (name : String) => i.rows.find? (·.name == name.toUTF8)
  let some frames := section_ ".eh_frame" | return ([],[],[])
  let some at_ := c.near frames.addr frames.size | .error ".eh_frame is not loaded"
  let all := (← Frames.index c.bytes at_ frames.addr frames.size).toList
  let header := fun (r : Nat) => r+4-((c.number (r+4) 4).getD 0)
  let length := fun (r : Nat) => 4+((c.number r 4).getD 0)
  let (made,inputs) := all.partition fun r => i.rows.any fun s => s.name.toList.take 4 == ".plt".toUTF8.toList && s.addr ≤ r.code && r.code < s.addr+s.size
  if c.options.gc && inputs.length != ds.length then .error "other sections stay than those of the Lean linker"
  let used := inputs.map (header ·.record)
  let extra := ((made.map (header ·.record)).eraseDups.filter (!used.contains ·)).map length
  let (bytes,rows) := room c.program ds
  let own := (made.map (length ·.record)).sum+extra.sum
  let table := (section_ ".eh_frame_hdr").toList
  return (frames.size :: table.map (·.size),(bytes+own+4) :: table.map fun _ => 12+8*(rows+made.length),[bytes,own,rows,made.length])

/-- The records from `start` on as the hypotheses of `registered_of_follows` have them, and whether all these hold. -/
partial def pieces (b : ByteArray) (off addr stop p : Nat) : Option (List Frames.Piece) := do
  if p+4 > stop then none
  let n := Relr.Elf.number b p 4
  if n == 0 then return []
  if n < 4 then none
  let id := Relr.Elf.number b (p+4) 4
  let found : Option Frames.Row := do
    let enc ← (Frames.encoding b (p+4-id)).toOption
    let code ← (Frames.address b enc (p+8) (addr+(p+8-off))).toOption
    let size ← (Frames.extent b enc (p+8)).toOption
    return ⟨code,size,addr+(p-off)⟩
  let row ← if id == 0 then some none else found.map some
  let rest ← pieces b off addr stop (p+4+n)
  return ⟨n+4,row⟩ :: rest

/-- Whether functions in this order share no address. -/
def apart (ss : List Span) : Bool := (ss.zip (ss.drop 1)).all fun (s,t) => s.code < t.code && s.code+s.size ≤ t.code

/-- What the theorems about the search table and about the registered records assume of a file. The first number counts the places looked at. -/
def assumed (c : Case) (ds : List Described) (l : Listing) : Nat × List String := Id.run do
  let mut bad := []
  let mut seen := 0
  let has := fun (ss : List Span) (xs : List (Described × Nat)) => let all : HashSet (Nat × Nat × Nat) := .ofList (ss.map fun s => (s.code,s.size,s.record))
    xs.all fun (d,a) => (Listing.codeOf c d).any fun code => all.contains (code,d.size,a)
  if c.options.frameHeader then if let some s := c.view.segments.find? (·.kind == 0x6474e550) then
    seen := seen+1
    match c.view.unwind c.bytes with
    | some (_,rows) =>
      let extent := fun (record : Nat) => (do
        let at_ ← c.near (record+8) 8
        let enc ← (Frames.encoding c.bytes (← c.near (record+4-(← c.number (record+4) 4)) 16)).toOption
        (Frames.extent c.bytes enc at_).toOption : Option Nat)
      let spans := rows.toList.map fun (code,record) => (⟨code,(extent record).getD 0,record⟩ : Span)
      if s.filesz != 12+8*rows.size then bad := "the size of the table" :: bad
      if !apart spans then bad := "rows that share an address" :: bad
      if !has spans (ds.zip l) then bad := "a record without a row" :: bad
    | none => bad := "no table" :: bad
  if c.options.static then for (i,start) in c.present do
    if !Frames.named (c.data i) then continue
    seen := seen+1
    match (do
      let room ← c.view.segments.findSome? fun s => if s.kind == 1 && s.vaddr ≤ start && start < s.vaddr+s.filesz then some (s.vaddr+s.filesz-start) else none
      let p ← c.near start room
      let xs ← pieces c.bytes p start (p+room) p
      let ss := spans xs
      return Frames.total xs+4 ≤ room && p+room ≤ c.bytes.size && ss.all (0 < ·.size) && apart (ordered ss) &&
        has ss ((ds.zip l).filter fun (d,_) => c.program.atoms[i]!.file ≤ c.program.atoms[d.atom]!.file)) with
    | some true => pure ()
    | _ => bad := s!"what follows the records of file {c.program.atoms[i]!.file}" :: bad
  return (seen,bad)

/-- The search for places finds only what the program can reach. The linkers keep the order of the inputs, so the records of the other functions follow from their
number, and each names its code. The references of code and records lead further. `strange` lists sections that are not there after all. -/
def extended (c : Case) : Case × List String := Id.run do
  let some (ds,rows) := (do
    let ds ← (described c.program fun _ => true).toOption
    let i ← (LinkFinish.Image.read c.bytes).toOption
    let s ← i.rows.find? (·.name == ".eh_frame".toUTF8)
    let all := (← (Frames.index c.bytes (← c.near s.addr s.size) s.addr s.size).toOption).toList
    let rows := all.filter fun r => !i.rows.any fun s => s.name.toList.take 4 == ".plt".toUTF8.toList && s.addr ≤ r.code && r.code < s.addr+s.size
    guard (ds.length == rows.length)
    -- A member of an archive can come earlier or later, so take the known places first.
    let known := ds.filterMap fun d => (Listing.codeOf c d).bind fun code => (rows.find? (·.code == code)).map (d,·)
    let taken : HashSet Nat := .ofList (known.map (·.2.code))
    let rest := (ds.filter fun d => (Listing.codeOf c d).isNone).zip (rows.filter fun r => !taken.contains r.code)
    let all := known ++ rest
    return (all.map (·.1),all.map (·.2)) : Option (List Described × List Frames.Row)) | return (c,[])
  let atoms : HashMap Section Nat := c.program.atoms.zipIdx.foldl (fun m (a,i) => m.insert (a.file,a.data.index) i) {}
  let mut w := c.places
  for (d,r) in ds.zip rows do
    if !w.base.contains d.code && d.offset ≤ r.code then w := {w with base := w.base.insert d.code (r.code-d.offset.toNat)}
  -- Their references and those of the records lead to more sections.
  let leads := fun (file site : Nat) (d : Contribution) (r : Reloc) => (do
    let k := c.link.key file r.symbol
    let .inside f m off := c.place k | none
    let next ← atoms[(f,m)]?
    if !Case.whole (c.data next) || c.indirect k then none
    let near := fun (width : Nat) => (c.displacement site width).map fun d => (site : Int)+d-r.addend
    let word := fun (a : Nat) => match c.view.word c.bytes a with
      | some (.fixed n) | some (.moved n) => some (n : Int)
      | _ => none
    let start ← match r.code with
      | 2 | 4 => near 4
      | 24 => near 8
      | 1 => (word site).map (·-r.addend)
      | 9 | 41 | 42 =>
        -- Another instruction no longer uses the word of the GOT.
        if !d.code || c.has (site-2) ((List.range 2).map fun n => Elf.bytes d.data (r.offset-2+n)) then (near 4).bind fun a => word a.toNat
        else if c.has (site-2) [0xc7] || c.has (site-2) [0x81] then (c.number site 4).map fun n => (n : Int) else near 4
      | _ => none
    if off ≤ start then return ((f,m),next,(start-off).toNat) else none : Option (Section × Nat × Nat))
  let mut work := (List.range c.program.atoms.size).toArray
  for (d,r) in ds.zip rows do
    let a := c.program.atoms[d.atom]!
    let header := r.record+4-((c.number (r.record+4) 4).getD 0)
    for (start,x) in d.record.relocs.toList.map (((r.record : Int)-d.record.start),·) ++ d.header.relocs.toList.map (((header : Int)-d.header.start),·) do
      if let some (s,_,base) := leads a.file (start+x.offset).toNat a.data x then
        if !w.base.contains s then w := {w with base := w.base.insert s base}
  let mut n := 0
  let mut done_ : HashSet Nat := {}
  while n < work.size do
    let i := work[n]!
    n := n+1
    let a := c.program.atoms[i]!
    let some base := w.base[(a.file,a.data.index)]? | continue
    if done_.contains i || !Case.whole (c.data i) then continue
    done_ := done_.insert i
    for r in (c.data i).relocs do
      if let some (s,next,base) := leads a.file (base+r.offset) (c.data i) r then
        if !w.base.contains s then
          w := {w with base := w.base.insert s base}
          work := work.push next
  let e : Case := {c with places := w}
  let e : Case := {c with places := {w with spot := spots e}}
  let mut strange := []
  for i in [:c.program.atoms.size] do
    let a := c.program.atoms[i]!
    if let some base := w.base[(a.file,a.data.index)]? then
      -- Without the place of all that it refers to, the section can't be compared.
      let known := (c.data i).relocs.all fun r => match c.place (c.link.key a.file r.symbol) with
        | .inside f m _ => w.base.contains (f,m) || !Case.whole c.link.source.files[f]!.sections[m]!
        | _ => true
      if known && !c.places.base.contains (a.file,a.data.index) && Case.whole (c.data i) && !e.holds i base then strange := s!"{a.data.name} at {base}" :: strange
  return (e,strange)

private def judge (x : SystemLink.Image) (p : Selection) (b : ByteArray) : SystemLink.Result (Nat × Nat × List String × String) := do
  let a ← Compare.run (Compare.unloaded x b) b ⟨none,false⟩
  let w := found a p
  let f ← File.open b w.startup
  let (c,strange) := extended ⟨p,w,f⟩
  let ds ← described p c.places.base.contains
  if !separate ds then .error "two records for the same code"
  let l := Listing.ofFile c ds
  if !ds.isEmpty && !c.options.frameHeader && l.all (· == 0) then .error "no list of the records"
  let sizes := match measured c with
    | .ok (a,b,parts) => s!"sizes {if a == b then "fit" else "differ"} {a} {b} {parts}"
    | .error e => s!"sizes unknown {e}"
  let (seen,bad) := assumed c ds l
  let sizes := s!"{sizes}; assumed {if bad.isEmpty then "holds" else "fails"} {seen} {bad}"
  match failed c l ds ++ strange with
  | [] =>
    let bad := if c.options.frameHeader || c.options.static then damages c l ds else []
    let missed := bad.filter fun (_,b) => match File.open b w.startup with
      | .ok f => (failed {c with file := f} l ds).isEmpty
      | .error _ => false
    return (ds.length,bad.length,missed.map fun x => s!"missed another {x.1}",sizes)
  | reasons => return (ds.length,0,reasons,sizes)

def check (args : List String) : IO UInt32 := do
  let (files,rest) := args.span (· != "--")
  let (inv,raw) := LinkReference.Invocation.checker (rest.drop 1)
  let state ← inv.interpret raw
  let (x,_,notes) ← LinkReference.System.plan state.job.unfolded
  let p := Selection.ofPlan x.plan notes.named
  let mut bad := 0
  for path in files do
    match judge x p (← IO.FS.readBinFile path) with
    | .ok (all,changes,[],sizes) => IO.println s!"lists {path}: {all} records, {changes} changes; {sizes}"
    | .ok (all,_,reasons,_) => IO.println s!"wrong {path}: {all} records, {", ".intercalate (reasons.take 4)}"; bad := 1
    | .error e => IO.println s!"unknown {path}: {e.replace "\n" " "}"; bad := 1
  return bad

end SystemLink.Stages

def main (args : List String) : IO UInt32 := do
  try SystemLink.Stages.check args
  catch e => IO.eprintln s!"link-reference: {e}"; return 2
