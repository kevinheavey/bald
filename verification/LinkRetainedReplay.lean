import LinkRetainedNative
import LinkSnapshot
import LinkHistorySections

open LinkObjects LinkReference LinkRetained LinkPlan
open System (FilePath)

private def save (path : FilePath) (b : ByteArray) : IO Unit :=
  IO.FS.withFile path .writeNew fun f => f.write b

private def checked {α : Type} (label : String) (res : Except String α) : IO α :=
  match res with
  | .ok x => pure x
  | .error msg => throw (IO.userError s!"{label}: {msg}")

private def readNative (j : Job) (objects : List ByteArray) (file : ByteArray) :
    Except String (Native j file) := do
  let l ← if j.parts.any (·.block.unwind) then do
      let l ← LinkHistoryNative.Sections.locate j objects file false
      Unwind.audit objects j l file
      pure l
    else placements j file
  inspect j file l

private def compare (r : Request) (j : Job) (s : LinkRetained.State) (u : LinkDelta.Update s)
    (b : ByteArray) (out cold : String) : IO Unit := do
  let objects := r.regular ++ (← checked out r.members)
  let warm ← checked out (readNative j objects (← IO.FS.readBinFile out))
  let fresh ← checked cold (readNative j objects (← IO.FS.readBinFile cold))
  let l := u.cache.placement
  let ref := observed j.source (layout j) b
  let kept := observed j.source l u.file
  unless verifyAt j l u.file && verifyAt j (layout j) b &&
      observations warm.out == observations ref && observations fresh.out == observations ref &&
      observations kept == observations ref do
    throw (IO.userError s!"{out}: incompatible observations")
  if j.parts.any (·.block.unwind) then
    -- Ordinary images have CFI but no search index. Check the runtime
    -- constructor's index separately, at its own recovered addresses.
    let runtime ← checked out (Runtime.link r)
    let loc ← checked out (LinkHistoryNative.Sections.audit j objects runtime true)
    checked out (Unwind.audit objects j loc runtime true)
  let same := (LinkDelta.resize s.input u.file.size).data == u.file.data
  unless u.patch.writes.isEmpty == same do
    throw (IO.userError s!"{out}: wrong store count")
  let pinned := if u.cache.reserved then
    (j.parts.filter fun p => (previous s.cache p).isSome).length else 0
  let moved := (j.parts.filter fun p =>
    (atId l p.block.id).address != (atId (layout j) p.block.id).address).length
  let route := if u.cache.reserved then "reserved" else "canonical"
  if !u.cache.reserved && u.file.data != b.data then
    throw (IO.userError s!"{out}: wrong fallback")
  IO.println s!"{route} {pinned} {moved} {u.patch.writes.length} {warm.via}"

def main (args : List String) : IO Unit := do
  let (outDir,base) ← match args with
    | [dest] => pure (FilePath.mk dest,none)
    | [dest,"--baseline",path] => pure (FilePath.mk dest,some (← IO.FS.readBinFile path))
    | _ => throw (IO.userError "usage: LinkRetainedReplay DIRECTORY [--baseline FILE]")
  let stdin ← IO.getStdin
  let mut s : LinkRetained.State := ⟨base,{}⟩
  let mut last := none
  let mut i := 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let route :: out :: cold :: dir :: args := line.trimAscii.toString.splitOn " "
      | throw (IO.userError "incomplete link command")
    let v ← snapshot dir args
    let e : Edit := ⟨← checked dir (LinkHistoryReference.request v),[]⟩
    -- No output file from either native run or the fresh Lean run
    -- enters the repair. All comparisons start after this decision.
    let a := repair s e
    match a, LinkRetained.fresh e with
    | .error msg, .error why =>
      unless route == "rejected" && msg == why && why == "unresolved symbol or duplicate definition" do
        throw (IO.userError s!"{dir}: unexpected refusal: {msg}, {why}")
      let before ← IO.FS.readBinFile out
      let after ← IO.FS.readBinFile cold
      IO.ofExcept (follows last (.rejected before after))
      unless before.data == after.data do
        throw (IO.userError s!"{dir}: failed edit changed the file")
      IO.println "rejected"
    | .ok u, .ok b =>
      unless ["full","patch","replace","null"].contains route do
        throw (IO.userError s!"{dir}: unexpected route")
      let j ← checked dir (prepare e.request)
      compare e.request j s u b out cold
      save (outDir / s!"{i}.retained") u.file
      save (outDir / s!"{i}.fresh") b
      last := some (← IO.FS.readBinFile out)
    | _, _ => throw (IO.userError s!"{dir}: disagreement on acceptance")
    s := LinkDelta.commit a
    i := i+1
