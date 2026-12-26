import SystemLinkCompareDebugPlace

/-! Check the static symbol table. Each row names a definition of the inputs at
its place, or something that linkers define, and no definition is missing. -/
namespace SystemLink.Debug
open LinkObjects Relr.Elf LinkEdit LinkFinish

/-- Names that some linker defines by itself without being asked. -/
def customary : List String :=
  ["_DYNAMIC","_GLOBAL_OFFSET_TABLE_","_PROCEDURE_LINKAGE_TABLE_","__GNU_EH_FRAME_HDR","_TLS_MODULE_BASE_",
   "__bss_start","_edata","edata","_end","end","_etext","etext","__etext","__executable_start","__ehdr_start","__dso_handle",
   "__preinit_array_start","__preinit_array_end","__init_array_start","__init_array_end","__fini_array_start",
   "__fini_array_end","__rela_iplt_start","__rela_iplt_end","__data_start","_init","_fini"]

/-- Names that a linker defines only for a program that uses them. -/
def provided : List String := ["edata","end","etext","__etext"]

/-- What the options do to local names. -/
structure Wanted where
  /-- `-s` -/
  stripped : Bool
  /-- All local names that are not made up by a compiler are wanted. -/
  locals : Bool
  temporaries : Bool
  /-- With -s -q only names needed by retained records survive. -/
  reduced : Bool

private abbrev Row' := Name × Nat × Nat × Nat

private def rowOf (s : Symbol) (value : Nat) : Row' := (s.name,value,s.size,s.kind)

/-- The value of an input symbol in the output, if its section has a known place. -/
def Context.moved (c : Context) (at_ : Std.HashMap Key Nat) (i : Nat) (s : Symbol) : Option Nat := do
  if s.sect == absolute then return s.value
  guard (s.sect != 0 && s.sect < 0x100000000)
  let d ← c.section? (i,s.sect-1)
  let a ← at_[(i,s.sect-1)]?
  return a+s.value-(if d.flags &&& 0x400 != 0 then c.file.tlsBase else 0)

def bare (n : Name) : Name :=
  match n.data.findIdx? (· == 64) with
  | some i => n.extract 0 i
  | none => n

private def Context.contains (c : Context) (s : Symbol) : Bool :=
  s.sect == absolute || match c.file.rows[s.sect]? with
    | none => false
    | some r =>
      let a := if r.tls && s.kind == 6 then s.value+c.file.tlsBase else s.value
      -- The empty section behind a symbol can be aligned.
      r.addr ≤ a && a+s.size ≤ (if s.size == 0 then CoreLink.Layout.alignUp (r.addr+r.size) 64 else r.addr+r.size)

/-- Whether the loader copies a variable of a shared library here. -/
def File.copied (f : File) (a : Nat) : Bool :=
  f.rows.any fun r => r.kind == 4 && r.allocated && (List.range (r.size/24)).any fun i =>
    number f.bytes (r.start+24*i) 8 == a && number f.bytes (r.start+24*i+8) 4 == 5

/-- The name of the object file, without its folder or archive. -/
def member (name : String) : String :=
  let file := ((name.splitOn "/").getLast?).getD name
  match file.splitOn "(" with
  | _::rest@(_::_) => ((String.intercalate "(" rest).dropEnd 1).toString
  | _ => file

/-- `own` is the table that our link would write. Returns the number of rows that
name a definition of the inputs. -/
def Context.table (c : Context) (at_ : Std.HashMap Key Nat) (own : Array Symbol) (want : Wanted) : Check Nat := do
  let part := "symbol table"
  if want.stripped && !want.reduced then
    must c.symbols.isEmpty part "none was asked for"
    return 0
  must (!c.symbols.isEmpty) part "missing"
  must (decide (c.symbols[0]? = some ⟨.empty,0,0,0,0,0⟩)) part "invalid first row"
  let mut expected : Std.HashMap Row' (List Symbol) := {}
  -- Names in sections without a known place, such as merged constants.
  let mut loose : Std.HashMap Name (List (Nat × Symbol)) := {}
  let mut files : Std.HashSet Name := {}
  let mut locals : Std.HashSet Name := {}
  let mut used : Std.HashSet Name := {}
  let mut commons : Std.HashSet Name := {}
  for h : i in [:c.units.size] do
    -- GNU ld names the file itself if its symbols do not.
    if c.units[i].object.symbols.all (·.kind != 4) then files := files.insert (ascii (member c.units[i].name))
    for s in c.units[i].object.symbols do
      if s.kind == 4 then files := files.insert s.name
      if s.isLocal then locals := locals.insert s.name
      if !s.isLocal then used := used.insert (bare s.name)
      if s.name.isEmpty || s.kind == 3 || s.kind == 4 || s.sect == 0 then continue
      if !s.isLocal && !(c.owners[s.name]?).any (fun (j,t) => j == i && t == s) then continue
      if s.sect == common then commons := commons.insert s.name; continue
      match c.moved at_ i s with
      | some v => expected := expected.insert (rowOf s v) (s::expected.getD (rowOf s v) [])
      | none => loose := loose.insert s.name ((i,s)::loose.getD s.name [])
  let ours : Std.HashMap Name Symbol := own.foldl (fun m s => if s.isLocal && !s.hidden then m else m.insert s.name s) {}
  let mut resolvers : Std.HashMap Name (List (Nat × Symbol)) := {}
  for h : i in [:c.units.size] do
    for s in c.units[i].object.symbols do
      if s.kind == 10 && s.isLocal then
        if let some v := c.moved at_ i s then resolvers := resolvers.insert s.name ((v,s)::resolvers.getD s.name [])
  let mut count := 0
  let mut present : Std.HashSet Row' := {}
  for (s,n) in c.symbols.toList.zipIdx do
    if n == 0 || s.kind == 3 then continue
    if s.kind == 4 then
      -- A nameless file stands in front of the names that the linker itself makes local.
      let rest := (c.symbols.toList.drop (n+1)).takeWhile (·.isLocal)
      let last := s.name.isEmpty && !rest.isEmpty && rest.all fun t => t.kind != 4 && (t.kind == 3 || !locals.contains t.name)
      -- GNU ld removes the names that LLVM and GCC give the output of link-time optimization.
      let made := c.linker == .gnu && s.name.isEmpty && ["ld-temp.o","<artificial>"].any (files.contains <| ascii ·)
      must (files.contains s.name || last || made) part s!"no input has the file name `{text s.name}'"
      continue
    if s.sect == 0 then
      must (used.contains (bare s.name) || s.name.isEmpty) part s!"`{text s.name}' is not a name of the inputs"
      -- The address of a function of a library is that of its PLT entry.
      must (s.value == 0 || s.kind == 2 && (c.file.offset s.value 1 1).isSome) part s!"`{text s.name}' is undefined but has the value {s.value}"
      must (!((c.owners[s.name]?).any fun (i,t) => (c.moved at_ i t).isSome)) part s!"`{text s.name}' is undefined"
      continue
    let named := fun (t : Symbol) => s.isLocal == t.isLocal && (s.isLocal || s.binding == t.binding) ||
      -- Hidden names, and those that a version script hides, can become local.
      s.isLocal && ([1,2].contains (t.other%4) || (ours[s.name]?).all fun o => o.hidden || o.isLocal)
    let key := rowOf s s.value
    let resolver := do
      guard (s.kind == 2)
      if s.isLocal then
        -- LLD does this to local functions too.
        if let some v := c.file.resolver s.value then
          if let some t := (resolvers.getD s.name []).find? fun t => t.1 == v then return (t.2,v)
      let (i,t) ← c.owners[s.name]?
      guard (t.kind == 10)
      let v ← c.moved at_ i t
      -- Another function can have the same name in its own file.
      guard (!s.isLocal || c.file.resolver s.value == some v)
      return (t,v)
    if let some (t,v) := resolver then
      must (c.file.resolver s.value == some v) part s!"`{text s.name}' does not lead to its resolver"
      expected := expected.insert (rowOf t v) ((expected.getD (rowOf t v) []).erase t)
      count := count+1
      continue
    match expected[key]? with
    | some ts =>
      let some t := ts.find? named | wrong part s!"`{text s.name}' has another binding"
      must (c.contains s) part s!"`{text s.name}' is not in its section"
      expected := expected.insert key (ts.erase t)
      present := present.insert key
      count := count+1
    | none =>
      -- A variable of a shared library with a copy in the program.
      let copied := !(c.owners.contains s.name) && used.contains (bare s.name) && c.file.copied s.value
      let near := (loose.getD s.name []).any fun (i,t) => alike t s && named t && t.sect != 0 &&
        ((c.section? (i,t.sect-1)).any fun d => !solid d || d.size == 0 || !c.kept (i,t.sect-1) || s.isLocal)
      if !c.owners.contains s.name then
        must (!provided.any (s.name == ascii ·) || used.contains s.name) part s!"nothing asks for `{text s.name}'"
      let made := customary.any (s.name == ascii ·) || (ours[s.name]?).any fun o => !(c.owners.contains s.name) || o.sect == s.sect && commons.contains s.name
      -- Section boundaries such as `__start_name`.
      let edge := hasPrefix s.name "__start_" || hasPrefix s.name "__stop_"
      must (near || copied || edge && used.contains s.name || (made || commons.contains s.name) && !(c.owners[s.name]?).any fun (i,t) => (c.moved at_ i t).isSome) part
        s!"`{text s.name}' differs from the inputs"
  -- Storage for variables without a section is empty, aligned and not shared.
  let shared := c.symbols.filter fun s => s.sect != 0 && commons.contains s.name && !expected.contains (rowOf s s.value) &&
    (c.owners[s.name]?).any fun (_,t) => t.sect == common
  for s in shared do
    let mut align := 1
    let mut size := 0
    for u in c.units do
      for t in u.object.symbols do
        if t.sect == common && t.name == s.name then
          align := max align t.value
          size := max size t.size
    let storage := s.kind == 6 || (c.file.rows[s.sect]?).any fun r => r.flags &&& 2 != 0
    must (s.size == size && (s.kind == 6 || s.value % align == 0) && storage && c.contains s) part s!"`{text s.name}' has no storage of its own"
  let variables := if shared.isEmpty then #[] else c.symbols.filter fun t => t.kind == 1 && t.sect != 0 && t.size != 0
  for s in shared do
    if let some t := variables.find? fun t => s.kind != 6 && t.name != s.name && s.value < t.value+t.size && t.value < s.value+s.size then
      wrong part s!"`{text s.name}' and `{text t.name}' overlap"
  -- Every surviving definition was checked above. The records require the remaining names.
  if want.reduced then return count
  -- Bald as GNU ld leaves out the local names of folded functions, except for those of one.
  let mut spared : Std.HashSet Row' := {}
  if c.linker != .lld then
    for (_,ks) in (c.crowds at_).toList do
      let rows := ks.map fun (i,j) => (((c.units[i]?).map (·.object.symbols)).getD #[]).toList.filterMap fun s =>
        if !s.isLocal || s.sect != j+1 || s.name.isEmpty || s.kind == 3 then none else (c.moved at_ i s).map (rowOf s)
      if rows.any fun r => r.all present.contains then spared := spared.insertMany rows.flatten
  for (row,ts) in expected.toList do
    for s in ts do
      if s.isLocal && spared.contains row then continue
      let optional := s.isLocal && (!want.locals || temporary s.name && !want.temporaries) || temporary s.name
      must (optional || s.sect == absolute) part s!"missing `{text s.name}'"
  for (_,ts) in loose.toList do
    for (i,s) in ts do
      let k := (i,s.sect-1)
      if !s.isLocal && s.sect < 0x100000000 && (c.section? k).any (fun d => solid d && d.size > 0) && c.kept k then
        wrong part s!"missing `{text s.name}'"
  return count

end SystemLink.Debug
