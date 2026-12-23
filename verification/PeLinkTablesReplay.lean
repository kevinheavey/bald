import PeLinkTablesImports
import PeLinkTablesExports
import PeLinkTablesRelocations
import PeLinkTablesUnwind
import PeLinkTablesThunks

/-! Read the tables of a linked image, write them again elsewhere, and
print both. `pe_link_tables.py` puts the new tables into the image. -/
open CoreLink PeLink PeLink.Tables

/-! What the writers must refuse, since a loader would misread it. -/
private def refuses {α : Type} (r : Result α) : Bool := !r.toOption.isSome
private def one (n : ImportName) : Import := ⟨"a.dll",false,#[(4096,n)]⟩
private def named (names : List String) (target : ExportTarget) : Exports :=
  ⟨"a.dll",[⟨1,names,target⟩,⟨3,["m"],.address 64⟩]⟩

#guard !refuses (writeImports .x64 8192 [one (.named "f" 0),one (.ordinal 65535)])
#guard refuses (writeImports .x64 8192 [one (.named "f\x00g" 0)])
#guard refuses (writeImports .x64 8192 [one (.ordinal 65536)])
#guard refuses (writeImports .x64 8192 [⟨"a.dll",false,#[]⟩])
#guard refuses (writeImports .x64 8192 [⟨"a.dll",false,#[(4096,.ordinal 1),(4100,.ordinal 2)]⟩])
#guard refuses (writeImports .x64 8192 [{ one (.ordinal 1) with delayed := true }])
#guard !refuses (writeExports 4096 (named ["a","b"] (.address 32)))
#guard !refuses (writeExports 4096 (named ["a"] (.forward "b.f")))
#guard refuses (writeExports 4096 (named ["b","a"] (.address 32)))
#guard refuses (writeExports 4096 (named ["m"] (.address 32)))
#guard refuses (writeExports 4096 (named ["a"] (.address 4100)))
#guard !refuses (writeRelocations 4096 [(8,10),(16,10),(8192,10)])
#guard refuses (writeRelocations 4096 [(8,10),(8,10)])
#guard refuses (writeRelocations 4096 [(8,4)])
#guard !refuses (writeUnwind .x64 4096 [⟨16,32,64,false⟩,⟨32,48,64,false⟩])
#guard refuses (writeUnwind .x64 4096 [⟨16,33,64,false⟩,⟨32,48,64,false⟩])
#guard refuses (writeUnwind .x64 4096 [⟨16,32,65,false⟩])
#guard refuses (writeUnwind .arm64 4096 [⟨16,32,1,true⟩])
#guard refuses (writeUnwind .i386 4096 [⟨16,32,64,false⟩])
#guard refuses (writeThunk .arm64 0 4096 8196)
#guard refuses (writeThunk .i386 0xffff0000 4096 0x10000)

private structure Request where
  machine : Machine
  base : Nat
  /-- Address and size of the export, import, exception, base relocation
  and delay import directories, in the order of IMAGE_DIRECTORY_ENTRY_*. -/
  directories : List (Nat × Nat)
  /-- Where the new tables go. -/
  address : Nat
  thunks : List Nat

private def name : ImportName → String
  | .ordinal n => s!"#{n}"
  | .named s hint => s!"{s} {hint}"

private def showImport (i : Import) : List String :=
  s!"import {i.library} {i.delayed}" :: i.slots.toList.map fun (a,n) => s!"slot {a} {name n}"

private def report (r : Request) (m : Memory) : Result (List String × List String) := do
  let [exports,imports,unwind,relocations,delayed] := r.directories | throw "five directories expected"
  let w := r.machine
  let present {α} (d : Nat × Nat) (read : Result (List α)) := if d.1 = 0 then .ok [] else read
  let is ← label "imports" (present imports (m.imports w imports.1))
  let ds ← label "delay imports" (present delayed (m.delayImports w r.base delayed.1))
  let us ← label "unwind" (present unwind (m.unwind w unwind.1 unwind.2))
  let rs ← label "relocations" (present relocations (m.relocations relocations.1 relocations.2))
  let es ← label "exports" (if exports.1 = 0 then .ok none else some <$> m.exports exports.1 exports.2)
  let ts ← r.thunks.mapM fun a => return (a,← m.thunk w r.base a)
  let mut out := (is.flatMap showImport).toArray
  for d in ds do
    out := out ++ showImport d.imports |>.push s!"handle {d.handle}" |>.push s!"stubs {d.stubs}"
  for u in us do out := out.push s!"unwind {u.start} {u.stop} {u.data} {u.packed}"
  for (a,k) in rs do out := out.push s!"relocation {a} {k}"
  if let some x := es then
    out := out.push s!"library {x.library}"
    for e in x.exports do
      let target := match e.target with
        | .address rva => s!"{rva}"
        | .forward s => s!"={s}"
      out := out.push s!"export {e.ordinal} {target} {" ".intercalate e.names}"
  for (a,s) in ts do out := out.push s!"thunk {a} {s}"
  if r.address = 0 then return (out.toList,[])
  -- Lay the new tables out one after another.
  let next (a size : Nat) := (a+size+15)/16*16
  let delayAt := next r.address (importSize w is)
  let exportAt := next delayAt (delayImportSize w ds)
  let unwindAt := next exportAt ((es.map exportSize).getD 0)
  let relocationAt := next unwindAt (w.unwindStride*us.length)
  let mut pieces := #[]
  let mut directories := #[]
  let empty : Table := ⟨(0,0),[]⟩
  for t in [← if let some x := es then label "exports" (writeExports exportAt { x with exports := arrangeExports x.exports }) else pure empty,
      ← if is.isEmpty then pure empty else label "imports" (writeImports w r.address is),
      ← if us.isEmpty then pure empty else label "unwind" (writeUnwind w unwindAt us),
      ← if rs.isEmpty then pure empty else label "relocations" (writeRelocations relocationAt rs),
      ← if ds.isEmpty then pure empty
        else label "delay imports" (writeDelayImports w r.base delayAt ds)] do
    directories := directories.push s!"directory {t.directory.1} {t.directory.2}"
    pieces := pieces ++ t.pieces
  for (a,s) in ts do pieces := pieces.push (← writeThunk w r.base a s)
  let digit (n : Nat) := (Nat.toDigits 16 n).head!
  let hex (p : Piece) := String.ofList
    (p.data.toList.flatMap fun b => [digit (b.toNat/16),digit (b.toNat%16)])
  return (out.toList,directories.toList ++ (pieces.map fun p => s!"piece {p.address} {hex p}").toList)

/-- Arguments are the image as it is in memory, the machine, the image
base, an address for the new tables or 0, ten numbers for the
directories, and the addresses of thunks. -/
def main (args : List String) : IO UInt32 := do
  let image :: machine :: rest := args | IO.eprintln "image and machine expected"; return 2
  let machine := match machine with | "i386" => .i386 | "arm64" => .arm64 | _ => .x64
  let some (base :: address :: numbers) := rest.mapM (·.toNat?) | IO.eprintln "bad number"; return 2
  let rec pairs : List Nat → List (Nat × Nat)
    | a :: b :: r => (a,b) :: pairs r
    | _ => []
  let request := ⟨machine,base,pairs (numbers.take 10),address,numbers.drop 10⟩
  match report request (.flat (← IO.FS.readBinFile image)) with
  | .error e => IO.eprintln e; return 1
  | .ok (old,new) =>
    old.forM IO.println
    new.forM IO.println
    return 0
