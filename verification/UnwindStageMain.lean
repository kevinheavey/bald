import UnwindStage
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

private def judge (x : SystemLink.Image) (p : Selection) (b : ByteArray) : SystemLink.Result (Nat × Nat × List String) := do
  let a ← Compare.run (Compare.unloaded x b) b ⟨none,false⟩
  let w := found a p
  let f ← File.open b w.startup
  let c : Case := ⟨p,w,f⟩
  let ds ← described p w.base.contains
  if !separate ds then .error "two records for the same code"
  let l := Listing.ofFile c ds
  if !ds.isEmpty && !c.options.frameHeader && l.all (· == 0) then .error "no list of the records"
  match failed c l ds with
  | [] =>
    let bad := if c.options.frameHeader || c.options.static then damages c l ds else []
    let missed := bad.filter fun (_,b) => match File.open b w.startup with
      | .ok f => (failed ⟨p,w,f⟩ l ds).isEmpty
      | .error _ => false
    return (ds.length,bad.length,missed.map fun x => s!"missed another {x.1}")
  | reasons => return (ds.length,0,reasons)

def check (args : List String) : IO UInt32 := do
  let (files,rest) := args.span (· != "--")
  let state ← interpret (rest.drop 1)
  let (x,_,notes) ← LinkReference.System.plan state.job.unfolded
  let p := Selection.ofPlan x.plan notes.named
  let mut bad := 0
  for path in files do
    match judge x p (← IO.FS.readBinFile path) with
    | .ok (all,changes,[]) => IO.println s!"lists {path}: {all} records, {changes} changes"
    | .ok (all,_,reasons) => IO.println s!"wrong {path}: {all} records, {", ".intercalate (reasons.take 4)}"; bad := 1
    | .error e => IO.println s!"unknown {path}: {e.replace "\n" " "}"; bad := 1
  return bad

end SystemLink.Stages

def main (args : List String) : IO UInt32 := do
  try SystemLink.Stages.check args
  catch e => IO.eprintln s!"link-reference: {e}"; return 2
