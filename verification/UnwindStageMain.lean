import UnwindRegistered
import SystemLinkMeaningFind
import LinkReferenceCommand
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

private def judge (x : SystemLink.Image) (p : Selection) (b : ByteArray) : SystemLink.Result (Nat × Nat × List String × String) := do
  let a ← Compare.run (Compare.unloaded x b) b ⟨none,false⟩
  let w := found a p
  let f ← File.open b w.startup
  let c : Case := ⟨p,w,f⟩
  let ds ← described p w.base.contains
  if !separate ds then .error "two records for the same code"
  let l := Listing.ofFile c ds
  if !ds.isEmpty && !c.options.frameHeader && l.all (· == 0) then .error "no list of the records"
  let sizes := match measured c with
    | .ok (a,b,parts) => s!"sizes {if a == b then "fit" else "differ"} {a} {b} {parts}"
    | .error e => s!"sizes unknown {e}"
  let (seen,bad) := assumed c ds l
  let sizes := s!"{sizes}; assumed {if bad.isEmpty then "holds" else "fails"} {seen} {bad}"
  match failed c l ds with
  | [] =>
    let bad := if c.options.frameHeader || c.options.static then damages c l ds else []
    let missed := bad.filter fun (_,b) => match File.open b w.startup with
      | .ok f => (failed ⟨p,w,f⟩ l ds).isEmpty
      | .error _ => false
    return (ds.length,bad.length,missed.map fun x => s!"missed another {x.1}",sizes)
  | reasons => return (ds.length,0,reasons,sizes)

def check (args : List String) : IO UInt32 := do
  let (files,rest) := args.span (· != "--")
  let state ← interpret (rest.drop 1)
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
