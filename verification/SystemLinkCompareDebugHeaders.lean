import SystemLinkCompareDebugSymbols

/-! Check what the loader skips in the headers of a file: its section headers and
their names, the fields of symbols that only tools read, and unused space. -/
namespace SystemLink.Debug
open LinkObjects Relr.Elf LinkEdit LinkFinish

/-- Sections that linkers make. The number says which type each has. -/
private def made : List (String × Nat) :=
  [(".interp",1),(".hash",5),(".gnu.hash",0x6ffffff6),(".dynsym",11),(".dynstr",3),(".gnu.version",0x6fffffff),
   (".gnu.version_r",0x6ffffffe),(".gnu.version_d",0x6ffffffd),(".rela.dyn",4),(".rela.plt",4),(".rela.iplt",4),(".relr.dyn",19),
   (".plt",1),(".plt.got",1),(".plt.sec",1),(".iplt",1),(".igot",1),(".got",1),(".got.plt",1),(".igot.plt",1),(".dynamic",6),(".eh_frame_hdr",1),(".eh_frame",1),
   (idName,7),(".note.gnu.property",7),(".symtab",2),(".strtab",3),(".shstrtab",3),(".relro_padding",8),(".bss.rel.ro",8),
   (".dynbss",8),(".copyrel",8),(".copyrel.rel.ro",8),(".data.rel.ro",1),(".comment",1),(".gnu_debuglink",1)]

/-- The usual section for the parts of an input section, such as `.text` for `.text.f`. -/
def gathers (out own : Name) : Bool :=
  out == own || hasPrefix own (text out ++ ".") ||
    [(".init_array",[".ctors"]),(".fini_array",[".dtors"]),(".data.rel.ro",[".data.rel.ro"]),(".bss",[".dynbss","COMMON"]),
      (".text",[".gnu.linkonce.t"]),(".rodata",[".gnu.linkonce.r"]),(".data",[".gnu.linkonce.d"])].any fun (o,starts) =>
        out == ascii o && starts.any (hasPrefix own ·)

private def power (n : Nat) : Bool := n == 0 || n &&& (n-1) == 0

/-- Bytes outside the headers and sections. Linkers fill the rest of a page of code. -/
def File.unused (f : File) : Bool := Id.run do
  let b := f.bytes
  let spans := (0,64)::(number b 32 8,56*number b 56 2)::(number b 40 8,64*f.rows.size)::
    (f.rows.toList.filterMap fun r => if r.kind == 8 || r.kind == 0 then none else some (r.start,r.size))
  let sorted := spans.mergeSort fun s t => s.1 ≤ t.1
  let code := (f.programs.filter fun p => p.kind == 1 && p.flags &&& 1 != 0).map fun p =>
    (p.offset,CoreLink.Layout.alignUp (p.offset+p.filesz) 0x1000)
  let mut p := 0
  for (start,size) in sorted ++ [(b.size,0)] do
    for q in [p:start] do
      let n := b.get! q
      -- A trap or an instruction without effect.
      if n != 0 && !((n == 0xcc || n == 0x90) && code.any fun (s,e) => s ≤ q && q < e) then return false
    p := max p (start+size)
  return true

def File.header (f : File) : Check Unit := do
  let b := f.bytes
  let part := "ELF header"
  must (number b 6 1 == 1 && [0,3].contains (number b 7 1) && number b 8 8 == 0 && number b 20 4 == 1 && number b 48 4 == 0 &&
    number b 52 2 == 64 && (number b 56 2 == 0 || number b 32 8 == 64) && number b 58 2 == 64) part "invalid field"
  must (f.kind == 2 || f.kind == 3) part "expected a program or shared library"

/-- One section header by itself. -/
private def File.row (f : File) (r : Row) (stackEnd : Option Nat) : Check Unit := do
  let part := "section headers"
  let name := text r.name
  must (power r.align) part s!"invalid alignment of {name}"
  let linked := fun (kinds : List Nat) => (f.rows[r.link]?).any (kinds.contains ·.kind)
  let strings := r.flags &&& 0x20 != 0
  let ok := match r.kind with
    | 2 => linked [3] && r.stride == 24 && r.align == 8 && r.flags == 0
    | 11 => linked [3] && r.stride == 24 && r.info ≤ r.size/24
    | 5 | 0x6ffffff6 | 0x6fffffff => linked [11] && r.info == 0
    | 0x6ffffffe | 0x6ffffffd => linked [3] && r.info > 0
    | 4 => (r.link == 0 || linked [2,11]) && r.stride == 24 && r.info < f.rows.size && (r.info == 0 || r.flags &&& 0x40 != 0)
    | 6 => linked [3] && r.stride == 16 && r.info == 0
    | 19 => r.link == 0 && r.info == 0 && r.stride == 8
    | 3 => r.flags &&& (2^64-1-2) == 0 && r.link == 0 && r.info == 0 && r.stride == 0 && r.size > 0 && f.bytes.get! r.start == 0 && f.bytes.get! (r.start+r.size-1) == 0
    | 1 | 7 | 8 | 14 | 15 | 16 | 0x70000001 =>
      (r.link == 0 || r.flags &&& 0x80 != 0) && r.info == 0 && (if r.allocated then r.stride ≤ 64 else r.stride == if strings then 1 else 0)
    | _ => false
  must ok part s!"invalid fields of {name}"
  -- GNU ld can keep the empty input stack marker with --emit-relocs.
  -- Its nonzero address is the location counter, not a mapping.
  if r.name == ascii ".note.GNU-stack" && r.addr != 0 then
    must (stackEnd == some r.addr && r.kind == 1 && r.flags == 0 && r.size == 0 &&
      r.link == 0 && r.info == 0 && r.align == 1 && r.stride == 0) part "invalid .note.GNU-stack marker"
    return
  if !r.allocated then
    must (r.addr == 0 && r.flags &&& (2^64-1-(if r.kind == 4 then 0x870 else 0x830)) == 0) part s!"{name} has an address or flags of a loaded section"
    return
  must (r.flags &&& (2^64-1-0x102004f7) == 0) part s!"unknown flags of {name}"
  must (r.addr % max 1 r.align == 0) part s!"{name} is not aligned"
  if r.size == 0 then return
  let maps := fun (p : Program) => p.kind == (if r.kind == 8 && r.tls then 7 else 1) && p.vaddr ≤ r.addr && r.addr+r.size ≤ p.vaddr+p.memsz &&
    (r.kind == 8 || r.addr+r.size ≤ p.vaddr+p.filesz && r.start-p.offset == r.addr-p.vaddr && p.offset ≤ r.start) &&
    -- Relocated read-only data and `W` of thread-local templates aside, permissions agree.
    (r.flags &&& 4 == 0 || p.flags &&& 1 != 0) && (r.flags &&& 1 == 0 || p.flags &&& 2 != 0 || p.kind == 7)
  must (f.programs.any maps) part s!"no segment holds {name}"

def Context.headers (c : Context) (at_ : Std.HashMap Key Nat) (emitRelocs : Bool) : Check Unit := do
  let f := c.file
  let part := "section headers"
  f.header
  let b := f.bytes
  let null := number b 40 8
  must ((List.range 64).all fun i => b.get! (null+i) == 0 || i ≥ 32 && f.rows.size ≥ 0xff00) part "the first one is not empty"
  let placed := (at_.toList.filterMap fun (k,a) => (c.section? k).bind fun s => if s.size == 0 then none else some (a,s,k)).toArray
  let inputs := c.units.foldl (init := ({} : Std.HashSet Name)) fun m u => u.object.sections.foldl (fun m s => m.insert s.name) m
  let covered := (f.rows.toList.filter fun r => r.kind != 8 && r.kind != 0 && r.size > 0).map fun r => (r.start,r.size)
  let sorted := ((64,56*number b 56 2)::(null,64*f.rows.size)::covered).mergeSort fun s t => s.1 ≤ t.1
  must (CoreLink.Layout.separate 64 sorted) part "sections or headers share bytes of the file"
  -- A string table is what refers to it. By their types alone, two of them could swap names.
  let tables := (Objects.sectionNames b,".shstrtab")::
    f.rows.toList.filterMap fun r => if r.kind == 2 && !r.allocated then some (r.link,".strtab") else if r.kind == 11 then some (r.link,".dynstr") else none
  for (i,name) in tables do
    must ((f.rows[i]?).any (·.name == ascii name)) part s!"{name} has another name"
  must (f.rows.toList.zipIdx.all fun (r,i) => r.kind != 3 || tables.any (·.1 == i) || inputs.contains r.name) part "nothing refers to a string table"
  let mut held := 0
  let mut stackEnd : Option Nat := none
  for r in f.rows.toList.drop 1 do
    let name := text r.name
    must (!r.name.isEmpty) part s!"a section of type {r.kind} has no name"
    f.row r stackEnd
    -- Retained RELA tables do not advance the location counter.
    if r.kind == 4 && !r.allocated then continue
    stackEnd := if emitRelocs && c.linker == .gnu && r.allocated then some (r.addr+r.size) else none
    match made.find? (·.1 == name) with
    | some (_,kind) => must (r.kind == kind || inputs.contains r.name) part s!"{name} has the type {r.kind}"
    | none =>
      -- File.carried has already inflated and compared these bytes.
      let own := if !r.allocated && r.kind == 1 && r.flags &&& 0x800 == 0 && hasPrefix r.name ".zdebug" then
        (legacyName? r.name (f.data r)).getD r.name
        else r.name
      must (inputs.contains own || inputs.any (gathers own ·)) part s!"unknown name {name}"
    if !r.allocated then continue
    -- Other flags than the usual ones, and sizes of entries, come from the contents. Linkers give them to their own tables too.
    let extras := fun (usual : Nat) (ss : List LinkEdit.Section) =>
      must (r.flags &&& (2^64-1-(if r.kind == 4 then 0x47 else usual)) &&& (2^64-1-ss.foldl (fun n s => n ||| s.flags) 0) == 0) part s!"{name} has flags that its contents lack" *>
      must (![1,7,8,14,15,16,0x70000001].contains r.kind || r.stride == 0 || ss.any (·.stride == r.stride) ||
        ss.isEmpty && name != ".eh_frame" && [8,16].contains r.stride || [14,15,16].contains r.kind && r.stride == 8) part s!"{name} has entries of {r.stride} bytes"
    -- Merged strings and notes are only known by their names.
    let named := c.units.toList.flatMap fun u => u.object.sections.toList.filter fun s => gathers r.name s.name
    if r.size == 0 then
      extras 3 named
      continue
    let own := placed.filter fun (a,s,_) => r.addr ≤ a && a < r.addr+r.size && s.flags &&& 0x400 == r.flags &&& 0x400 && (r.kind == 8 → s.kind == 8)
    held := held+own.size
    extras 7 (own.toList.map (·.2.1) ++ named)
    if name == ".eh_frame" then must ([4,8].contains r.align) part s!"invalid alignment of {name}"
    if own.isEmpty then
      must (made.any (·.1 == name) || named.any (·.size > 0)) part s!"{name} has no contents from an input"
      continue
    let flags := own.foldl (fun n (_,s,_) => n ||| s.flags) 0
    must (flags &&& 5 == r.flags &&& 5) part s!"{name} has other permissions than its contents"
    must (own.all fun (a,s,_) => a+s.size ≤ r.addr+r.size && max 1 r.align % max 1 s.align == 0) part s!"{name} is not aligned like its contents, or too short"
    must (own.any fun (_,s,_) => s.kind == r.kind || r.kind == 1 || gathers r.name s.name && [14,15].contains r.kind) part s!"{name} has the type {r.kind}"
    must (own.any fun (_,s,_) => gathers r.name s.name) part s!"{name} has the contents of other sections"
  must (held == placed.size) part "contents outside every section"
  must f.unused "unused space" "it is not empty"

/-- Whether a name that linkers define by themselves can have this value. Those of
no fixed meaning can have any. -/
def File.marks (f : File) (name : String) (v : Nat) : Bool :=
  let rows := f.rows.toList.filter fun r => r.allocated && !(r.tls && r.kind == 8)
  let ends := rows.map fun r => r.addr+r.size
  let last := fun (p : Row → Bool) => (rows.filter p).foldl (fun n r => max n (r.addr+r.size)) 0
  let row := fun (n : String) (p : Row → Nat) => (rows.find? (·.name == ascii n)).all fun r => p r == v
  let start := fun (r : Row) => r.addr
  let stop := fun (r : Row) => r.addr+r.size
  let data := last fun r => r.kind != 8
  let final := last fun _ => true
  -- GNU ld starts the data segment on the next page, as far into it, even if it is empty.
  let next := if rows.any fun r => r.kind != 8 && r.size > 0 && r.flags &&& 1 != 0 then data else data+0x1000
  match name with
  | "_end" | "end" => final ≤ v && v ≤ CoreLink.Layout.alignUp final 0x1000 ||
    final == data && v == CoreLink.Layout.alignUp next 8
  | "_edata" | "edata" => ends.contains v || data ≤ v && v ≤ CoreLink.Layout.alignUp data 0x1000 || v == next
  | "__bss_start" => (v ≤ CoreLink.Layout.alignUp final 0x1000 || v == next) &&
    ((rows.any fun r => r.kind == 8 && r.addr == v) || data ≤ v && !(rows.any fun r => r.kind == 8 && r.size > 0 && r.addr < v))
  | "_etext" | "etext" | "__etext" => rows.any fun r => r.flags &&& 4 != 0 && r.addr+r.size == v
  | "__executable_start" | "__ehdr_start" => f.programs.any fun p => p.kind == 1 && p.vaddr == v
  | "_DYNAMIC" => row ".dynamic" start
  | "__GNU_EH_FRAME_HDR" => row ".eh_frame_hdr" start
  | "__init_array_start" => row ".init_array" start
  | "__init_array_end" => row ".init_array" stop
  | "__fini_array_start" => row ".fini_array" start
  | "__fini_array_end" => row ".fini_array" stop
  | "_GLOBAL_OFFSET_TABLE_" => rows.any fun r => [".got",".got.plt"].any (r.name == ascii ·) && r.addr == v
  | _ => true

/-- The visibility of a name is the strictest that any input asks for. -/
private def strictest (a b : Nat) : Nat := if a == 0 then b else if b == 0 then a else min a b

/-- Section numbers, visibility and order of the static symbol table. -/
def Context.fieldsOfSymbols (c : Context) : Check Unit := do
  let part := "symbol table"
  let mut seen : Std.HashMap Name (List Nat) := {}
  for u in c.units do
    for s in u.object.symbols do
      if !s.name.isEmpty then seen := seen.insert s.name ((s.other%4)::seen.getD s.name [])
  let some r := c.file.rows.toList.find? (·.kind == 2) | return
  let mut global := false
  for (s,n) in c.symbols.toList.zipIdx do
    let name := text s.name
    if n == 0 then continue
    must (s.isLocal == decide (n < r.info)) part s!"`{name}' is on the wrong side of the first global name"
    global := global || !s.isLocal
    must (s.other < 4) part s!"unknown flags of `{name}'"
    if s.kind == 4 then
      must (s.isLocal && s.sect == absolute && s.value == 0 && s.size == 0 && s.other == 0) part s!"invalid file name `{name}'"
      continue
    let wanted := seen.getD s.name []
    let strict := wanted.foldl strictest 0
    -- Linkers and options differ on section boundaries such as `__start_name`.
    let edge := (name.startsWith "__start_" || name.startsWith "__stop_") && !c.owners.contains s.name && [0,2,3].contains s.other
    if !wanted.isEmpty && !customary.contains name && !edge then
      must (s.other == strict || s.isLocal && wanted.contains s.other || s.isLocal && [0,2].contains s.other || s.other == 0 && s.sect == 0) part s!"`{name}' has another visibility"
    if s.sect == 0 then continue
    if customary.contains name && !c.owners.contains s.name then
      must (c.file.marks name s.value) part s!"`{name}' is at {s.value}"
      let kinds := if name == "_TLS_MODULE_BASE_" then [0,6] else if ["_DYNAMIC","_GLOBAL_OFFSET_TABLE_","_PROCEDURE_LINKAGE_TABLE_","__dso_handle"].contains name then [0,1] else [0]
      let plain := ["_edata","edata","_end","end","__bss_start","_etext","etext","__etext"].contains name
      must (s.other == 0 || s.other == strict || !plain && s.other == 2) part s!"`{name}' has another visibility"
      must (s.size == 0 && kinds.contains s.kind) part s!"`{name}' has another type or size"
    if s.sect ≥ 0x100000000 then continue
    let some r := c.file.rows[s.sect]? | wrong part s!"`{name}' is in no section"
    let a := if r.tls && s.kind == 6 then s.value+c.file.tlsBase else s.value
    must (r.addr ≤ a && a ≤ (if s.size == 0 then CoreLink.Layout.alignUp (r.addr+r.size) 64 else r.addr+r.size) && (r.tls == (s.kind == 6) || r.size == 0 || s.kind == 3 || s.kind == 0) || customary.contains name && r.allocated) part s!"`{name}' is not in its section"

end SystemLink.Debug
