import ImageStage

/-! Check a layout that Bald writes with `BALD_INTERNAL_TEST_LAYOUT_DUMP` against the claim about this stage. The request
comes from the inputs and from the tables that earlier stages ask for. -/
open SystemLink SystemLink.Stages

private structure Dump where
  image : List String := []
  sections : Array (List String) := #[]
  tables : List (Table × Nat) := []
  /-- Table, size, alignment and address. -/
  copies : List (Table × Nat × Nat × Nat) := []
  pieces : Array Piece := #[]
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
    | ["file",_,kind] => file := file+1; named := kind == "named"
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

def main : List String → IO UInt32
  | relro::now::still::stack::paths => do
    let o := {relro := relro == "relro",now := now == "now",still := still == "rodynamic",stack := if stack == "any" then none else some (stack == "code")}
    let mut good := true
    for path in paths do good := (← judge path o) && good
    return if good then 0 else 1
  | _ => do IO.eprintln "usage: ImageStageMain relro|norelro now|lazy dynamic|rodynamic any|plain|code DUMP..."; return 2
