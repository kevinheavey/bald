import IndexedList
import DynRegionImage
open Relr Relr.Dynamic Relr.Dynamic.Region

private def check (dir : String) : IO Unit := do
  let src ← IO.FS.readFile (dir ++ "/region.mir")
  let some parts := Rust.extract src signature | throw (IO.userError "missing RegionChecks::place")
  unless Rust.decode src signature dictionary == some program do
    throw (IO.userError "region MIR differs")
  let mut edits := 0
  for (i,bb) in parts.indexed do
    for (j,s) in bb.indexed do
      if Rust.decodeBlock dictionary (bb.set j ("invalid " ++ s)) == program[i]? then
        throw (IO.userError "accepted instruction change")
      edits := edits+1
    if let some s := bb.getLast? then
      if s.startsWith "switchInt" then
        if Rust.decodeBlock dictionary (bb.set (bb.length-1) (s.replace "otherwise: bb" "otherwise: bb93")) ==
            program[i]? then throw (IO.userError "accepted edge change")
        edits := edits+1
  let lines := (← IO.FS.readFile (dir ++ "/expected")).trimAscii.toString.splitOn "\n"
  let mut nv := 0
  let mut no := 0
  for line in lines do
    let nums := ((line.splitOn " ").drop 1).filterMap String.toNat?
    match nums with
    | [a,len,v,n,flags,reset,defer,cur,err] =>
      let x : Visit := ⟨v,n,flags.testBit 0,flags.testBit 1,flags.testBit 2⟩
      let b : Bank := ⟨a,len⟩
      let m := machine x b (x.below b) (x.inside b)
      let got := observe (Rust.steps m program 32 (.pending 0 {cursor := a+4}))
      let xs := if reset == 1 then [x,⟨a,0,true,false,x.lld⟩] else [x]
      let result := walk b (a+4) false xs
      let want := if err == 1 then none else some cur
      unless got == some (place b (a+4) x) && result.1 == cur && finish (defer == 1) result == want do
        throw (IO.userError s!"MEMORY decision mismatch {line}")
      nv := nv+1
    | [seed,i,l,dot,stop] =>
      let sizes := (List.range (i+1)).map (fun j => (seed*41+j*7)%31)
      let v := seed * 16
      let some row := (overlay v 1024 sizes)[i]? | throw (IO.userError line)
      unless row.lma == l && endV v sizes == dot && 1024 + total sizes == stop do
        throw (IO.userError s!"overlay mismatch {line}")
      no := no+1
    | _ => throw (IO.userError line)
  unless nv == 7680 && no == 1024 do throw (IO.userError "incomplete region cases")
  IO.println s!"MEMORY: {parts.length} MIR blocks, {edits} rejected changes, {nv} Rust cursor decisions and {no} overlay updates"

private def flipAt (b : ByteArray) (off : Nat) := b.set! off (b.get! off ^^^ 1)

private def images (dir : String) : IO Unit := do
  let lines := (← IO.FS.readFile (dir ++ "/manifest")).trimAscii.toString.splitOn "\n"
  let mut fields := 0
  let mut slots := 0
  let mut rows := 0
  for line in lines do
    let [mode,script,obj,name] := line.splitOn " " | throw (IO.userError line)
    let lld := mode == "ld.lld"
    let src ← IO.FS.readFile (dir ++ "/" ++ script)
    let b ← IO.FS.readBinFile (dir ++ "/" ++ obj)
    let disk ← IO.FS.readBinFile (dir ++ "/" ++ name)
    let some ts := Script.tokens src | throw (IO.userError "lexer")
    let some input := parse ts | throw (IO.userError s!"parser {name}")
    let some state := plan lld b input | throw (IO.userError s!"plan {name}")
    unless (verify lld src b disk).isSome do
      for (i,h) in (headers lld [] input.ph state.os).indexed do
        if h != readHeader disk i then IO.println s!"header {i} expected {repr h}, found {repr (readHeader disk i)}"
      let ss ← IO.ofExcept (Flow.Input.sections disk false)
      for o in state.os do
        unless placed ss o do IO.println s!"section mismatch {repr o}"
      throw (IO.userError s!"file mismatch {name}")
    let n := input.ph.length
    let ss ← IO.ofExcept (Flow.Input.sections disk false)
    let mut offsets := [32,54,56]
    for i in [:n] do
      for d in [0,4,8,16,24,32,40,48] do offsets := (Headers.offset false i+d)::offsets
    for o in state.os do
      let sec ← IO.ofExcept (Flow.Input.find ss o.name (if o.nobits then 8 else 1))
      let h := Elf.number disk 40 8 + 64*sec.idx
      for d in [4,16,24,32] do offsets := (h+d)::offsets
    for off in offsets do
      if matchesFile lld input.ph state (flipAt disk off) then throw (IO.userError s!"accepted edit {off}")
    slots := slots + n
    rows := rows + state.os.length
    fields := fields + offsets.length
  unless lines.length == 48 do throw (IO.userError "incomplete image matrix")
  IO.println s!"Declared PHDRS: {lines.length} links, {slots} headers, {rows} placed sections and {fields} rejected field edits"

def main : List String → IO Unit
  | ["check",dir] => check dir
  | ["images",dir] => images dir
  | _ => throw (IO.userError "expected check or images plus directory")
