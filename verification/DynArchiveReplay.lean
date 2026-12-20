import IndexedList
import DynArchiveInput
open Relr Relr.Dynamic Relr.Dynamic.Archive Flow.Input

private def require (ok : Bool) (reason : String) : IO Unit :=
  unless ok do throw (IO.userError reason)

private def loadInput (dir name : String) : IO (List (String × List Sym)) := do
  let file ← IO.FS.readBinFile (dir ++ "/" ++ name)
  if name.endsWith ".o" then
    return [(name,← IO.ofExcept (symbols file true))]
  require (name.endsWith ".a" && (file.extract 0 8).data == "!<arch>\n".toUTF8.data) "expected archive"
  let index::objects ← IO.ofExcept (members file (file.size/60+1) 8)
    | throw (IO.userError "empty archive")
  require (index.name == "/") "expected GNU ar directory"
  let mut result := []
  for m in objects do
    require (m.name.endsWith ".o/") "expected short name"
    let syms ← IO.ofExcept (symbols m.bytes true)
    result := (s!"{name}({m.name.dropEnd 1 |>.toString})",syms)::result
  return result.reverse

private def lines (path : String) : IO (List String) := do
  return (← IO.FS.readFile path).trimAscii.toString.splitOn "\n"

private def production (dir : String) : IO Nat := do
  let records ← lines (dir ++ "/records")
  let mut expected := []
  for f in [:32] do
    for k in [Kind.strongRef,.weakRef,.strongData,.weakDef,.common] do
      let (bits,changed) := act f k
      expected := s!"{bits} {if changed then 1 else 0}"::expected
  let ranks : Array Nat := #[1,2,2,2,2,3]
  let starts : Array Nat := #[0,1,1,3,3,5]
  for lld in [false,true] do
    for i in [:ranks.size] do
      for j in [:ranks.size] do
        for counter in [0,1,2,2^32-2] do
          let fromVisit := Mir.Visit.mk ranks[j]! counter starts[j]!
          let (v,sweep) := Mir.sweep ranks[i]! starts[i]! i j fromVisit counter
          let cls := Mir.classOf lld ranks[i]! ranks[j]! i j starts[i]! starts[j]!
          let blocked := if cls == 3 then 1 else 0
          expected := s!"{cls} {i} {v.rank} {v.pass} {v.start} {sweep} {blocked}"::expected
  require (records == expected.reverse) "scan-order or group-flag drift"
  return records.length

private def markerOffset (b : ByteArray) : Except String Nat := do
  let ss ← sections b false
  let names ← find ss ".strtab" 3
  let table ← find ss ".symtab" 2
  for i in [table.info:table.size/24] do
    let row ← symbol b table names i
    if marker row then return names.off + Elf.number b (table.off+i*24) 4
  throw "no physical marker"

private def one (dir : String) (index : Nat) (line : String) : IO (Nat × Nat) := do
  let mode::args := line.splitOn " " | throw (IO.userError "no driver")
  let lld := mode == "ld.lld"
  let mut policy := Policy.mk lld (!lld)
  let mut rank := 0
  let mut group := false
  let mut whole := false
  let mut forced := false
  let mut roots := []
  let mut fs : List Archive.File := []
  let mut labels : Array String := #[]
  let mut files := []
  for a in args do
    if forced then
      roots := string a :: roots
      forced := false
    else if a == "-u" then forced := true
    else if a == "--whole-archive" then whole := true
    else if a == "--no-whole-archive" then whole := false
    else if a == "--start-group" then
      require (!group) "nested group"
      group := true
      rank := rank+1
    else if a == "--end-group" then
      require group "unmatched group end"
      group := false
    else if a == "--fortran-common" then policy := {policy with upgrade := true}
    else if a == "--no-fortran-common" then policy := {policy with upgrade := false}
    else
      if !group then rank := rank+1
      files := files ++ [a]
      let start := labels.size+1
      for (label,syms) in ← loadInput dir a do
        labels := labels.push label
        fs := fs ++ [⟨labels.size,rank,start,whole || a.endsWith ".o",syms⟩]
  require (!group && !forced) "incomplete invocation"
  let file ← IO.FS.readBinFile s!"{dir}/out{index}"
  IO.ofExcept (Archive.verify policy roots fs file)
  let out ← IO.ofExcept (symbols file false)
  let r := run policy fs.length (initial roots) fs
  let label := fun x : Archive.File => labels[x.id-1]!
  require (validate policy roots fs out)
    s!"{index}: {line}, expected {r.chosen.map label}, got {namesOf out}"
  let actual ← lines s!"{dir}/trace{index}"
  let expected := if lld then (fs.filter r.chosen.contains).map label else files
  require (actual == expected) s!"unexpected trace {line}: {actual} vs {expected}"
  let header::why ← lines s!"{dir}/why{index}" | throw (IO.userError "empty report")
  require (header == "reference\textracted\tsymbol") "bad extraction report"
  let mut state := initial roots
  let mut before : List Archive.File := []
  let mut changes := 0
  let mut reports := []
  for x in r.chosen do
    if !x.eager then
      let some row := x.syms.find? (offers policy state x)
        | throw (IO.userError "no extraction witness")
      let sym := String.ofList (row.1.map Char.ofNat)
      let source := before.find? fun prior => prior.syms.any fun y =>
        y.1 == row.1 && (y.2 == .strongRef || y.2 == .common)
      let caller := if roots.contains row.1 then "<internal>" else (source.map label).getD ""
      reports := s!"{caller}\t{label x}\t{sym}"::reports
    let next := Archive.load policy state x
    if next.atVisit.pass > state.atVisit.pass || next.sweep > state.sweep then changes := changes+1
    state := next
    before := before ++ [x]
  require (reports.isPerm why) s!"{line}: extraction mismatch {reports} vs {why}"
  let off ← IO.ofExcept (markerOffset file)
  let wrong ← IO.ofExcept (symbols (file.set! off 110) false)
  require (!validate policy roots fs wrong) "accepted changed physical output marker"
  let labelsOut := namesOf out
  let some tag := labelsOut.head? | throw (IO.userError "no marker")
  let missing := out.filter fun row => row.1 != tag
  require (!validate policy roots fs missing && !validate policy roots fs (out ++ out))
    "accepted deleted or duplicated markers"
  return (reports.length,changes)

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected directory")
  let count ← production dir
  let cases ← lines (dir ++ "/cases")
  let mut pulls := 0
  let mut rescans := 0
  for (i,line) in cases.indexed do
    let (p,r) ← one dir i line
    pulls := pulls+p
    rescans := rescans+r
  require (cases.length ≥ 184 && pulls > 400 && rescans > 50) "missing archive coverage"
  IO.println s!"Archive extraction matched {count} Rust decisions, {cases.length} linked images, {pulls} pull reasons, {rescans} modeled revisits, {3*cases.length} rejected changes"
