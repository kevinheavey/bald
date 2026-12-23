import CoreLinkCommand
import MachoLinkAudit

/-! Link, then change one byte at a time and see whether the audit
notices. A damaged copy of a signed image gets a new signature, as the old one would give
it away. The first argument says how many bytes to change, and the rest
are the linker's. This prints the section or table of each change that passes. -/
open CoreLink MachoLink

def main : List String → IO Unit
  | count::args => do
    let some count := count.toNat? | throw (IO.userError "the first argument is not a number")
    let o ← get (Options.parse (← Command.expand .llvm 16 args))
    let j ← Job.read o
    let x ← get (do Write.arrange (← Plan.make j))
    let b ← get x.link
    let v ← get (check b)
    let limit := if j.signed then (v.tables.toList.map (·.offset)).foldl max 0 else b.size
    -- The space before an aligned piece.
    let padding := fun (s : OutputSection) (k : Nat) =>
      (x.layout.parts.any fun p => (p.segment,p.name) == (s.segment,s.name) && !p.pieces.isEmpty) &&
        !x.spans.any fun (a,n) => a ≤ s.address+k && s.address+k < a+n
    -- Padding means nothing, so choose from what the image names.
    let parts := [("header",0,v.headers)] ++
      (v.sections.toList.filter (!·.zero)).map (fun s => (s.segment++","++s.name,s.offset,s.size)) ++
      (v.tables.toList.filter (·.offset < limit)).map fun t => (t.name,t.offset,t.size)
    let places := (parts.flatMap fun (name,p,n) => (List.range n).map fun k => (name,k,p+k)).toArray
    let count := min count places.size
    let tasks ← (List.range count).mapM fun i => IO.asTask do
      let (name,k,p) := places[(2*i+1)*places.size/(2*count)]!
      let damaged := (b.extract 0 limit).set! p (b.get! p ^^^ (1 <<< UInt8.ofNat (i%8)))
      let unnoticed := match (if j.signed then Write.sign x damaged else .ok .empty) with
        | .ok signature => (x.audit (damaged ++ signature)).isOk
        | .error _ => false
      let gap := v.sections.any fun s => !s.zero && s.offset ≤ p && p < s.offset+s.size && padding s (p-s.offset)
      return if unnoticed then some s!"{name}{if gap then " padding" else ""} {k}" else none
    let mut passed := 0
    for t in tasks do
      if let some p ← IO.ofExcept t.get then
        IO.println p
        passed := passed+1
    IO.println s!"{count-passed} of {count} changes noticed"
  | [] => throw (IO.userError "missing arguments")
