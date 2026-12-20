import IndexedList
import DynRustNested
open Relr Relr.Dynamic Select

private def name (s : String) : NameBytes := s.toList.map Char.toNat

private def check (b : Bool) (msg : String) : IO Unit :=
  unless b do throw (IO.userError msg)

private def readImage (path : String) : IO Mixed.Image := do
  let b ← IO.FS.readBinFile path
  IO.ofExcept (Mixed.image ⟨b,0,none⟩)

private def code (ids : List Nat) := ids.foldl (fun n i => n * 10 + i + 1) 0

private def compareProbe (inputs : List Mixed.Image) (lines : Array String) : IO Nat := do
  let mut line := 0
  for mask in [:2^inputs.length] do
    let ds := inputs.indexed.map fun (i,o) => library o i (mask.testBit i)
    let ids := ds.filterMap (identity ds)
    let scope := retained ds
    let .stopped cursor := Rust.Nested.load none ds | throw (IO.userError "MIR retention failed")
    check (cursor.kept == scope) "MIR retention disagrees"
    let kept := cursor.kept.map Library.id
    check (lines[line]? == some s!"{code ids} {code kept}") s!"retention mismatch {mask}"
    line := line+1
    for lld in [false,true] do
      for strong in [false,true] do
        for prior in [:inputs.length+1] do
          let old := if prior == 0 then none else some (Meta.mk (some (prior-1)) 5 73)
          for sym in ["f","f@OLD","f@CUR","f@@CUR","f@@OLD","g","missing","ref"] do
            let query : Query := ⟨name sym,lld,strong,6,old⟩
            let some m := Rust.Nested.select none ds query | throw (IO.userError "missing return value")
            check (m == metadata scope query) "MIR lookup disagrees"
            let want := s!"{(m.provider.map Nat.succ).getD 0} {m.kind} {m.size}"
            check (lines[line]? == some want)
              s!"selection {mask} {lld} {strong} {prior} {sym}: {lines[line]?} expected {want}"
            line := line+1
  check (lines.size == line) "trailing probe output"
  return line - 2^inputs.length

private def agrees (o : Mixed.Image) (ds : List Library) (qs : List Query)
    (asNeeded : Bool) : Bool := Id.run do
  let scope := direct ds qs asNeeded
  if o.dir.needed != scope.map Library.soname then return false
  let ws := LayoutWriter.words 0 false ((qs.map (item scope)) ++ [.definition false false none none])
  let some va := o.dir.ts.lookup 0x6ffffff0 | return false
  let some off := Mapping.mapRange o.dir.ss o.src.bytes.size va (o.raw.length*2) | return false
  if ws != (List.range o.raw.length).map (fun i => Elf.number o.src.bytes (off+i*2) 2) then
    return false
  let mut reqs := []
  for (i,q) in qs.indexed do
    let some (lib,s) := resolve scope q | return false
    let some v := s.version | return false
    let some r := o.raw[i+1]? | return false
    if r.name != q.name.takeWhile (· != 64) || r.info != 16 + (metadata scope q).kind || r.shndx != 0 then
      return false
    let some ver := o.ver.entries[i+1]?.join | return false
    if ver.provider != some lib.soname || ver.name != v then return false
    reqs := (lib.soname,v)::reqs
  return o.ver.requirements.length == reqs.length && o.ver.weakRequirements.isEmpty &&
    reqs.all (fun d => o.ver.requirements.contains d)

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected fixture directory")
  let inputs ← (List.range 4).mapM (fun i => readImage s!"{dir}/{i}.so")
  let lines ← IO.FS.readFile (dir ++ "/results")
  let count ← compareProbe inputs (lines.trimAscii.toString.splitOn "\n").toArray
  let client ← IO.FS.readBinFile (dir ++ "/client.o")
  let mut n := 0
  for mode in ["ld.bfd","ld.lld"] do
    let qs ← IO.ofExcept (queries client (mode == "ld.lld"))
    check (qs.length == 2) "missing client reference"
    for (a,b) in [(0,1),(1,0),(0,2),(2,0)] do
      for needed in ["--as-needed","--no-as-needed"] do
        let path := s!"{dir}/{mode}{a}{b}{needed}"
        let root ← readImage path
        let some x := inputs[a]? | throw (IO.userError path)
        let some y := inputs[b]? | throw (IO.userError path)
        let ds := [library x a false,library y b false]
        let policy := needed == "--as-needed"
        check (agrees root ds qs policy) s!"version or dependency mismatch {path}"
        check (!agrees root [] qs policy) "missing provider accepted"
        let some va := root.dir.ts.lookup 0x6ffffff0 | throw (IO.userError path)
        let file := root.src.bytes
        let some p := Mapping.mapRange root.dir.ss file.size va (root.raw.length*2)
          | throw (IO.userError path)
        let swapped := (file.set! (p+2) (file.get! (p+4))).set! (p+4) (file.get! (p+2))
        let wrong ← IO.ofExcept (Mixed.image ⟨swapped,0,none⟩)
        check (!agrees wrong ds qs policy) "swapped version bindings accepted"
        n := n+1
  IO.println s!"DSO selection: {count} Rust decisions, {n} versioned links, {2*n} rejected changes"
