import ImageStageEdges
import ImageStageFewer
import SystemLinkMeaningFind
import LinkReferenceCommand
import LinkReferenceUnfold

/-! Check a layout that Bald writes with `BALD_INTERNAL_TEST_LAYOUT_DUMP` against the claim about this stage. The request
comes from the inputs and from the tables that earlier stages ask for. `--program` compares the parts of one layout with those that
`LayoutInput.of` takes from the command, and checks what `ImageStageJoin` and `ImageStageEdges` assume about other stages. -/
open SystemLink SystemLink.Stages

private structure Dump where
  image : List String := []
  sections : Array (List String) := #[]
  tables : List (Table × Nat) := []
  /-- Table, size, alignment and address. -/
  copies : List (Table × Nat × Nat × Nat) := []
  pieces : Array Piece := #[]
  files : Array String := #[]
  pools : List String := []
  headers : Array Header := #[]
  names : List (String × Nat) := []

private def tables : List (String × Table) := [
  ("interpreter",.interpreter),("dynamic",.dynamic),("symbols",.symbols),("strings",.strings),("hashes",.hashes),("gnuHashes",.gnuHashes),
  ("versions",.versions),("needs",.needs),("defines",.defines),("relocations",.relocations),("packed",.packed),("callRelocations",.callRelocations),
  ("startupRelocations",.startupRelocations),("words",.words),("callWords",.callWords),("reserved",.reserved),("resolverWords",.resolverWords),
  ("callCode",.callCode),("lazyCode",.lazyCode),("resolverCode",.resolverCode),("properties",.properties),("identity",.identity),("frames",.frames),
  ("frameIndex",.frameIndex)]

private def numbers (l : List String) : Option (List Nat) := l.mapM (·.toNat?)

private def parse (text : String) : IO Dump := do
  let mut d : Dump := {}
  let mut file := 0
  let mut named := false
  for line in text.splitOn "\n" do
    let bad := throw <| .userError s!"unexpected line: {line}"
    match line.splitOn "\t" with
    | "image"::fields => d := {d with image := fields}
    | "section"::fields => d := {d with sections := d.sections.push fields}
    | ["table",name,id] =>
      let some t := tables.lookup name | bad
      d := {d with tables := (t,id.toNat!)::d.tables}
    | "copy"::fields =>
      let some [constant,size,align,addr] := numbers fields | bad
      d := {d with copies := (if constant == 1 then .constantCopy else .copy,size,align,addr)::d.copies}
    | ["file",path,kind] => file := file+1; named := kind == "named"; d := {d with files := d.files.push path}
    | ["input",index,name,flags,kind,align,size,room,offset,link] =>
      let some [index,flags,kind,align,size,room,offset,link] := numbers [index,flags,kind,align,size,room,offset,link] | bad
      if flags &&& 2 == 0 || name == ".eh_frame" then continue
      if flags &&& 0x10 != 0 then
        d := {d with pools := outputName name::d.pools}
        continue
      let owner := if flags &&& 0x80 != 0 then some link else none
      let piece : Piece := {file,index,named,name,size,align := max align 1,code := flags &&& 4 != 0,writes := flags &&& 1 != 0,zero := kind == 8
                            thread := flags &&& 0x400 != 0,note := kind == 7,owner,room,offset}
      d := {d with pieces := d.pieces.push piece}
    | "header"::fields =>
      let some [kind,flags,offset,vaddr,filesz,memsz,align] := numbers fields | bad
      d := {d with headers := d.headers.push ({kind,offset,vaddr,filesz,memsz},flags,align)}
    | ["name",name,value] => d := {d with names := (name,value.toNat!)::d.names}
    | [""] => pure ()
    | _ => bad
  return d

/-- What the options say: RELRO, functions bound at the start, a dynamic section that stays, and a stack with code. -/
private structure Choices where
  relro : Bool
  now : Bool
  still : Bool
  stack : Option Bool

/-- What Bald gets and what it answers, with new numbers for the rooms. A room without inputs has the size of its table. -/
private def read (d : Dump) (o : Choices) : Option (LayoutInput × LayoutResult) := do
  let [kind,page,finish,pointer] := d.image | none
  let setting := {shared := kind == "shared",moves := kind != "exec",page := ← page.toNat?,relro := o.relro,now := o.now,still := o.still,stack := o.stack}
  let mut rooms := #[]
  let mut places := #[]
  let mut extras := []
  let mut number : Std.HashMap Nat Nat := {}
  let mut copies := d.copies
  for fields in d.sections do
    let id::name::rest := fields | none
    let [flags,type,align,size,addr,offset,kept] ← numbers rest | none
    let id ← id.toNat?
    -- Rooms are only the output sections that take part.
    if flags &&& 2 == 0 || kept == 0 then continue
    let writes := flags &&& 1 != 0
    let used := d.pieces.any (·.room == id) || d.pools.contains name
    let own := (d.tables.filter (·.2 == id)).map (·.1)
    -- Without a loader, the words for it stay as they are.
    let own := if own.isEmpty && name == ".got.plt" && !used then [.reserved] else own
    let change := match own.find? fun t => t.change setting != .never with
      | some t => if writes then t.change setting else .never
      | none => LayoutRooms.change {(default : LayoutPart) with name,writes,thread := flags &&& 0x400 != 0}
    number := number.insert id rooms.size
    if !used then extras := own.map (fun table => (({table,size,align} : Extra),rooms.size,0)) ++ extras
    -- `.tbss` has addresses, but nothing is there.
    let here := fun (a : Nat) => flags &&& 0x400 == 0 && addr ≤ a && a < addr+size
    extras := (copies.filter (here ·.2.2.2)).map (fun (table,extent,step,a) => ({table,size := extent,align := step},rooms.size,a-addr)) ++ extras
    copies := copies.filter (!here ·.2.2.2)
    rooms := rooms.push {name,size,align,code := flags &&& 4 != 0,zero := type == 8,thread := flags &&& 0x400 != 0,note := type == 7
                         change,head := (own.map (·.head setting)).foldl max 0,pool := d.pools.contains name}
    places := places.push ⟨addr,offset,size⟩
  let pieces := d.pieces.toList.filterMap fun p => (number[p.room]?).map fun k => {p with room := k}
  return ({setting,parts := pieces.map (·.toLayoutPart),extras := extras.map (·.1),names := d.names.map (·.1)},
    {rooms,pieces,seats := extras.map (·.2),names := d.names,image := {places,headers := d.headers.toList,finish := ← finish.toNat?,pointer := ← pointer.toNat?}})

private def judge (path : String) (o : Choices) : IO Bool := do
  let d ← parse (← IO.FS.readFile path)
  let some (x,l) := read d o | throw <| .userError s!"{path}: incomplete"
  let failed := ((l.conditions x).filter (!·.2)).map (·.1)
  IO.println s!"{if failed.isEmpty then "serves" else "differs"} {path}: {", ".intercalate failed}"
  return failed.isEmpty

/-- What Bald and the reference have in common, and what 122 has to supply. -/
private def compare (d : Dump) (p : Meaning.Selection) (number : Nat → Nat → Nat) : List String := Id.run do
  let mut out := []
  let atoms := List.range p.atoms.size
  let label := fun (i : Nat) => let a := p.atoms[i]!; s!"{p.link.source.files[a.file]!.path}:{a.data.name}"
  let keys := atoms.map fun i => (p.atoms[i]!.file,p.atoms[i]!.data.index)
  if (Std.HashSet.ofList keys).size != keys.length then out := "a section is there twice"::out
  for (a,b) in keys.zip (keys.drop 1) do
    if a.1 == b.1 && b.2 ≤ a.2 then out := s!"sections out of order: {a} {b}"::out
  -- Bald numbers its files in its own way. A name can be there twice.
  let short := fun (path : String) => if path.startsWith "./" then (path.drop 2).toString else path
  let paths := p.link.source.files.map (short ·.path)
  let files := d.files.map short
  let turn := fun (l : Array String) (k : Nat) => (l[k]!,((l.toList.take k).filter (· == l[k]!)).length)
  let theirs := Std.HashMap.ofList ((List.range paths.size).map fun k => (turn paths k,k))
  let mut kept : Std.HashMap (Nat × Nat) Piece := {}
  for s in d.pieces do
    match theirs[turn files (s.file-1)]? with
    | some f => kept := kept.insert (f,s.index) s
    | none => out := s!"unknown file {files[s.file-1]!}"::out
  let mut known : Std.HashSet (Nat × Nat) := {}
  for i in atoms do
    let a := p.atoms[i]!
    let one := whole (Slots.source p a)
    if one != whole a.data then out := s!"changed kind: {label i}"::out
    if !one then continue
    match kept[(a.file,number a.file a.data.index)]? with
    | some s =>
      known := known.insert (a.file,number a.file a.data.index)
      let t := {LayoutPart.of p i with index := s.index}
      if {s.toLayoutPart with file := t.file,named := t.named} != t then out := s!"{label i}: {(reprStr s.toLayoutPart).replace "\n" ""} is not {(reprStr t).replace "\n" ""}"::out
    | none =>
      if a.data.size != 0 && !a.data.zero && Live.implicit a.data then out := s!"a root is not kept: {label i}"::out
      let name := outputName a.data.name
      if a.data.size != 0 && d.names.any fun (n,_) => n == "__start_"++name || n == "__stop_"++name then out := s!"a part of a range is not kept: {label i}"::out
  for (key,s) in kept do
    -- `LayoutResult.Serves.fewer` leaves out sections that nothing in the program looks for.
    if !known.contains key && (!LayoutRooms.unnamed s.toLayoutPart ||
      s.writes && atoms.any (fun i => let a := LayoutPart.of p i; !a.writes && outputName a.name == outputName s.name) || d.pieces.any fun t => t.file == s.file && t.owner == some s.index) then out := s!"the program does not have {paths[key.1]!}:{s.name} (section {s.index}, {s.size} bytes)"::out
  for name in [".tm_clone_table",".ctors",".dtors",".jcr"] do
    let own := atoms.filter fun i => p.atoms[i]!.data.name == name
    let there := own.filter fun i => kept.contains (p.atoms[i]!.file,number p.atoms[i]!.file p.atoms[i]!.data.index)
    if !there.isEmpty && there.length != own.length then out := s!"only some parts of {name}"::out
  -- What `Edged` says about rooms, tables and headers.
  let room := fun (id : Nat) => ((d.sections.find? fun f => f[0]? == some (toString id)).bind (·[1]?)).getD ""
  for s in d.pieces do
    if s.size == 0 || !s.writes || s.thread then continue
    for name in [".bss",".ldata"] do
      if (room s.room == name) != (outputName s.name == name) then out := s!"{s.name} is in {room s.room}"::out
  for (t,id) in d.tables do
    if t != .dynamic && t != .frameIndex then continue
    let some f := d.sections.find? fun f => f[0]? == some (toString id) | continue
    -- Rooms that are not kept have no place.
    if f[5]? == some "0" && f[8]? != some "0" then out := s!"{room id} is empty"::out
  if d.names.any fun (n,_) => n == "__ehdr_start" || n == "__executable_start" then
    for (s,_) in d.headers do
      if s.kind == 1 && s.offset == 0 && s.filesz < 64+56*d.headers.size then out := "a segment has only some of the headers"::out
  return out.reverse

private def program (path : String) (args : List String) : IO UInt32 := do
  let d ← parse (← IO.FS.readFile path)
  let s ← LinkReference.Command.interpret args
  let job := s.job.unfolded
  let (x,_,notes) ← LinkReference.System.plan job
  let p := Meaning.Selection.ofPlan x.plan notes.named
  let mut number : Std.HashMap (Nat × Nat) Nat := {}
  if !job.finish.wrap.isEmpty || !job.finish.excludeLibs.isEmpty then
    -- The reference changes the objects for these options before it reads them, and their sections get other numbers. The loaded ones stay in order.
    let (y,_,_) ← LinkReference.System.plan {job with finish := {job.finish with wrap := [],excludeLibs := []}}
    let loaded := fun (f : ObjectFile) => f.sections.toList.filter (·.flags &&& 2 != 0)
    for (f,k) in p.link.source.files.toList.zipIdx do
      if f.path.startsWith "<" then continue
      let some g := y.plan.link.source.files.find? (·.path == f.path) | throw (IO.userError s!"{f.path} is only there because of --wrap")
      let (now,before) := (loaded f,loaded g)
      if now.map (fun s => (s.name,s.size,s.flags)) != before.map fun s => (s.name,s.size,s.flags) then
        IO.println s!"the edit of {f.path} changes its sections"
        return 1
      for (s,t) in now.zip before do number := number.insert (k,s.index) t.index
  let differences := compare d p fun f i => number.getD (f,i) i
  for line in differences do IO.println line
  return if differences.isEmpty then 0 else 1

def main : List String → IO UInt32
  | "--program"::path::"--"::args => program path args
  | relro::now::still::stack::paths => do
    let o := {relro := relro == "relro",now := now == "now",still := still == "rodynamic",stack := if stack == "any" then none else some (stack == "code")}
    let mut good := true
    for path in paths do good := (← judge path o) && good
    return if good then 0 else 1
  | _ => do IO.eprintln "usage: ImageStageMain relro|norelro now|lazy dynamic|rodynamic any|plain|code DUMP..."; return 2
