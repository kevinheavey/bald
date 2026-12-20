import IndexedList
import DynLtoArchive
import DynMixedElf

open Relr Relr.Dynamic Lto Flow.Input

private def rust (line : String) : IO Nat := do
  let some [a,b,n,probe,mask,u,v] := (line.splitOn " ").mapM String.toNat?
    | throw (IO.userError "invalid Rust answers")
  let bit := mask.testBit
  let lld := bit 0
  let present := n != 0 && !(bit 12) && bit 13
  let cfg : Native := {definition := if present then some (n,⟨2,0⟩) else none,
                       redefined := bit 9,dynamicCommon := bit 7 && bit 8}
  let rows := [a,b].indexed
  let defs := rows.filterMap fun (i,k) =>
    if rank k == 0 then none else some (Candidate.mk i
      ⟨1+i*2,if bit 2 then 2-i else 0⟩ (i == 1 && probe != 0) (rank k) (if bit (3+i) then 8 else 4))
  let w := winner lld cfg defs
  let conflict := !(bit 16) && ((a == 0 && b == 0 && probe == 0) ||
    (!(bit 9) && present && n == 3 && (a == 0 || (b == 0 && probe == 0))))
  let values := rows.map fun (i,k) =>
    let f : Facts := {
      lld, gcc := i == 1 && probe == 1,probe := i == 1 && probe != 0,
      foreign := bit 1 && w == some (.ir (1-i)), excluded := bit (5+i), preserve := bit 15,
      exportAll := bit 14, nativeRef := bit 11,sharedLater := bit 10 && i == 0,
      native := present, dynamic := bit 7,rawDynamic := bit 7,changed := bit 9,rawChanged := bit 9}
    if conflict then 0 else answer f w i k
  unless values == [u,v] do throw (IO.userError s!"{line} expected {values}")
  return conflict.toNat

private def probe (root : String) : IO Unit := do
  let cases := (← IO.FS.readFile (root ++ "/rust")).trimAscii.toString.splitOn "\n"
  unless cases.length == 9600 do throw (IO.userError "missing Rust cases")
  let errors ← cases.foldlM (fun n line => do return n + (← rust line)) 0
  IO.println s!"LTO resolution: {cases.length} Rust settlement cases, {errors} duplicate errors"

private def parse (line : String) : IO Response := do
  let [file,slot,sym,code] := line.splitOn " " | throw (IO.userError "bad resolution")
  let some i := slot.toNat? | throw (IO.userError "bad GCC slot")
  let some k := code.toNat? | throw (IO.userError "bad GCC answer")
  return (file,i,string sym,k)

private def caseRun (root line : String) : IO (Nat × Nat) := do
  let path := fun x => root ++ "/" ++ x
  let [name,lib,mode,style,dso] := line.splitOn " " | throw (IO.userError "bad link manifest")
  let entry ← IO.FS.readBinFile (path "entry.o")
  let ar ← IO.FS.readBinFile (path lib)
  let us ← IO.ofExcept (read entry ar)
  let c : Lto.Options := ⟨mode == "ld.lld",style == "exclude",
    fun n => style != "local" || n == string "run",if dso == "1" then [string "helper"] else [],[]⟩
  let live := selected c us
  let rows ← ((← IO.FS.readFile (path (name ++ ".rows"))).trimAscii.toString.splitOn "\n").mapM parse
  unless verify c us rows do
    throw (IO.userError s!"{line}: got {rows}, predicted {replies c us}")
  let why := (← IO.FS.readFile (path (name ++ ".why"))).trimAscii.toString.splitOn "\n"
  let mut causes := []
  for x in live do
    for s in x.file.syms do
      if s.2 != .strongRef then continue
      for y in live do
        if y.file.syms.any (fun t => t.1 == s.1 && t.2 == .strongCode) then
          let label := fun u : UnitInfo => if u.file.eager then u.label else lib ++ "(" ++ u.label ++ ")"
          causes := (string (label x ++ "\t" ++ label y ++ "\t") ++ s.1)::causes
  unless decide ((why.tail.map string).Perm causes) && causes.length+1 == live.length do
    throw (IO.userError s!"{line}: wrong member reasons {why}")
  let b ← IO.FS.readBinFile (path name)
  let img ← IO.ofExcept (Mixed.image ⟨b,0,none⟩)
  let exports := live.flatMap fun u => u.file.syms.filterMap fun sym =>
    if sym.2 == .strongCode && c.exports sym.1 && (!c.exclude || u.file.eager)
    then some sym.1 else none
  let actual := img.raw.filterMap fun s => if s.shndx == 0 then none else some s.name
  unless decide (actual.Perm exports) &&
      img.dir.needed == (if dso == "1" then [string "helper.so"] else []) do
    throw (IO.userError s!"{line}: wrong ELF exports or dependency list")
  for (i,(f,k,n,t)) in rows.indexed do
    if verify c us (rows.set i (f,k,n,t%9+1)) || verify c us (rows.eraseIdx i) then
      throw (IO.userError "accepted altered or missing plugin answer")
  return (rows.length,causes.length)

def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected directory")
  probe root
  let cases := (← IO.FS.readFile (root ++ "/links")).trimAscii.toString.splitOn "\n"
  unless cases.length == 24 do throw (IO.userError "missing links")
  let mut replies := 0
  let mut causes := 0
  for line in cases do
    let (n,r) ← caseRun root line
    replies := replies+n
    causes := causes+r
  IO.println s!"GCC slim LTO: {cases.length} links, {replies} answers, {causes} causes and {replies*2} rejected changes"
