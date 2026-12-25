import SystemLinkScript

/-! Program headers and file offsets for sections that a script has
placed. Without PHDRS, sections share a load segment under the rules of
GNU ld. Different permissions only share one on a common page. -/
namespace SystemLink.Scripted
open Std
open Relr.Dynamic.Script (Tree)

/-- Consecutive sections in one load segment, by index. -/
private structure Run where
  members : Array Nat
  flags : Nat
  first : Nat
  stop : Nat
  /-- Physical minus virtual address. -/
  shift : Int
  /-- The last section with memory has no contents. -/
  bare : Bool
  deriving Inhabited

/-- `-N` makes code writable. -/
private def access (o : Options) (s : OutputSection) : Nat :=
  4 + (if s.flags &&& 1 != 0 || o.magic == .omagic && s.flags &&& 4 != 0 then 2 else 0) + if s.flags &&& 4 != 0 then 1 else 0

private def joins (o : Options) (page : Nat) (r : Run) (s : OutputSection) : Bool :=
  let shared := s.addr/page == (r.stop-1)/page
  -- Memory without contents does not need its load address.
  (s.zero || (s.load : Int)-s.addr == r.shift) && s.addr ≥ r.stop &&
    (shared || ((o.magic == .omagic || access o s == r.flags) && s.addr-r.stop < page && !(r.bare && !s.zero)))

private def sortedBy (ss : Array OutputSection) (members : Array Nat) : Array Nat :=
  (members.toList.mergeSort fun a b => decide (ss[a]!.addr ≤ ss[b]!.addr)).toArray

/-- Loaders want the segments in the order of their addresses. -/
private def runs (o : Options) (page : Nat) (ss : Array OutputSection) : Array Run := Id.run do
  let mut out : Array Run := #[]
  for i in sortedBy ss (Array.range ss.size) do
    let s := ss[i]!
    if !s.solid || s.size == 0 then continue
    let row := ⟨#[i],access o s,s.addr,s.addr+s.size,(s.load : Int)-s.addr,s.zero⟩
    match out.back? with
    | some r =>
      if joins o page r s then
        out := out.pop.push {r with members := r.members.push i, flags := r.flags ||| access o s, stop := s.addr+s.size, bare := s.zero}
      else out := out.push row
    | none => out := #[row]
  return out

/-- No two sections share memory or load addresses. -/
private def disjoint (ss : Array OutputSection) : Result Unit := do
  for (what,key) in [("address",OutputSection.addr),("load address",OutputSection.load)] do
    let live := ss.toList.filter fun s => s.solid && s.size != 0 && (what == "address" || !s.zero)
    let sorted := live.mergeSort fun a b => decide (key a ≤ key b)
    for (a,b) in sorted.zip sorted.tail do
      require (key a+a.size ≤ key b) s!"section {b.name} overlaps section {a.name} at {what} {key b}"

private structure Build where
  sections : Array OutputSection
  /-- The end of the file contents so far. -/
  file : Nat
  /-- The address of the file header, once a segment holds it. -/
  base : Option Nat := none
  segments : Array Segment := #[]

/-- Give one load segment its file range. `lead` asks for the headers in
front, and `stretch` for memory up to an address. -/
private def Build.load (x : Build) (page headers : Nat) (r : Run) (flags : Nat) (physical : Option Nat)
    (lead : Bool) (stretch : Nat) : Result Build := do
  let members := sortedBy x.sections r.members
  let align := members.foldl (fun n i => max n x.sections[i]!.align) page
  let rest := r.first % align
  let from_ := if lead then headers else x.file
  let offset := from_ + (rest+align-from_%align)%align
  require (!lead || offset ≤ r.first) "linker script: no room for the program headers before the first section"
  let start := if lead then r.first-offset else r.first
  let first := if lead then 0 else offset
  let mut ss := x.sections
  -- Zero-filled sections before others need zeros in the file.
  let last := (members.toList.filter fun i => !ss[i]!.zero).getLast?
  let stop := (last.map fun i => ss[i]!.addr+ss[i]!.size).getD (if lead then start+headers else r.first)
  let load := (physical.getD (r.first+r.shift-(r.first-start : Nat)).toNat)
  for i in members do
    let s := ss[i]!
    let kind := if s.zero && s.addr < stop then 1 else s.kind
    ss := ss.set! i {s with offset := first+(s.addr-start), kind, load := load+(s.addr-start)}
  let memory := max (max r.stop stretch) stop
  return {x with
    sections := ss, file := max x.file (first+(stop-start)), base := if lead then some start else x.base
    segments := x.segments.push ⟨1,flags,first,start,stop-start,memory-start,align,load⟩}

/-- Sections without memory of their own follow the previous one. -/
private def Build.trail (x : Build) : Build := Id.run do
  let mut ss := x.sections
  let mut last := 0
  for i in [:ss.size] do
    let s := ss[i]!
    if !s.solid || s.size == 0 then ss := ss.set! i {s with offset := last}
    else last := s.offset + if s.zero then 0 else s.size
  return {x with sections := ss}

/-- A view of some sections, such as PT_DYNAMIC. -/
private def viewOf (kind flags align : Nat) (members : List OutputSection) : Segment :=
  match members with
  | [] => ⟨0,0,0,0,0,0,0,0⟩
  | s::rest =>
    let first := rest.foldl (fun a b => if b.addr < a.addr then b else a) s
    let end_ := fun (t : OutputSection) => t.addr+t.size
    let stop := members.foldl (fun n t => if t.zero then n else max n (end_ t)) first.addr
    let memory := members.foldl (fun n t => max n (end_ t)) first.addr
    ⟨kind,flags,first.offset,first.addr,stop-first.addr,memory-first.addr,align,first.load⟩

private def madeIn (name : String) (s : OutputSection) : Bool := s.made.any (·.1 == name)

/-- The exact range of a linker-made block, which can share its section. -/
private def Build.block (x : Build) (kind flags align : Nat) (name : String) : Option Segment := do
  let s ← x.sections.find? (madeIn name)
  let (_,off,size) ← s.made.find? (·.1 == name)
  return ⟨kind,flags,s.offset+off,s.addr+off,size,size,align,s.load+off⟩

private def thread (x : Build) (c : Context) (flags : Nat) : Result Segment := do
  let ss := x.sections.toList.filter (·.tls)
  let s := viewOf 7 flags c.tlsAlign ss
  for t in x.sections do
    require (t.tls || t.size == 0 || t.addr+t.size ≤ s.addr || s.addr+s.memsz ≤ t.addr || t.addr ≥ s.addr+s.filesz)
      s!"section {t.name} lies between thread-local sections"
  return s

/-- The headers alone, on the pages in front of the image, if there are any. -/
private def Build.apart (x : Build) (page headers lowest : Nat) : Build :=
  let room := alignUp headers page
  let start := lowest/page*page
  if start < room then x else
    {x with base := some (start-room), segments := x.segments.push ⟨1,4,0,start-room,headers,headers,page,start-room⟩}

/-- The segments that GNU ld makes without PHDRS. `loaded` says that the script leaves room for the headers.
They get pages of their own then if the first section moves away from them. -/
private def automatic (o : Options) (c : Context) (loaded : Bool) (s : State) (headers : Nat) : Result Build := do
  let mut x : Build := {sections := s.sections, file := headers}
  let paged := o.magic == .demand
  let rs := runs o c.page s.sections
  -- Sections that are only written before the program starts. The place
  -- of zero-filled TLS data is not memory.
  let covered := fun (t : OutputSection) => o.relro && s.guarded != 0 && t.region == .data &&
    (!t.solid || (s.data ≤ t.addr && t.addr+t.size ≤ s.guarded))
  let sealed := fun (t : OutputSection) => covered t && t.solid && t.size != 0
  -- With a section at an address of its own, these can end up in several segments.
  let together := fun (r : Run) => rs.all fun q => q.first == r.first || !q.members.any fun i => sealed s.sections[i]!
  for i in [:rs.size] do
    let r := rs[i]!
    let align := r.members.foldl (fun n i => max n s.sections[i]!.align) c.page
    -- The headers come along if they fit on the page in front.
    let lead := i == 0 && paged && r.first % align ≥ headers &&
      s.sections.all fun t => !t.solid || t.size == 0 || t.addr ≥ r.first || t.addr+t.size ≤ r.first-r.first%align
    if i == 0 && !lead && loaded && paged then x := x.apart c.page headers r.first
    let stretch := if together r && r.members.any fun i => sealed s.sections[i]! then s.guarded else 0
    -- Linux can map a segment only if its file offset fits.
    x ← x.load (if paged then c.page else 4096) headers r r.flags none lead stretch
    if !paged then
      let align := r.members.foldl (fun n i => max n s.sections[i]!.align) 1
      x := {x with segments := x.segments.modify i fun g => {g with align}}
  let loads := x.segments
  let first := o.machine.format.header
  let mut front := #[]
  if (x.block 3 4 1 ".interp").isSome then
    if let some base := x.base then
      front := front.push ⟨6,4,first,base+first,headers-first,headers-first,o.machine.word,(loads[0]!).load+first⟩
  front := front ++ (x.block 3 4 1 ".interp").toArray
  let mut back := (x.block 2 6 o.machine.word ".dynamic").toArray
  for t in x.sections do
    if t.kind == 7 && t.size != 0 then back := back.push (viewOf 4 4 t.align [t])
  for t in x.sections do
    if o.machine.unwindTable == some t.kind && t.size != 0 then back := back.push (viewOf 0x70000001 4 4 [t])
  back := back ++ (x.block 0x6474e553 4 o.machine.word propertyName).toArray ++ (x.block 0x6474e550 4 4 ".eh_frame_hdr").toArray ++
    (x.block 0x6474e554 4 8 ".sframe").toArray
  if x.sections.any (·.tls) then back := back.push (← thread x c 4)
  back := back.push ⟨0x6474e551,if o.execStack then 7 else 6,0,0,0,o.stack,16,0⟩
  let guarded := x.sections.toList.filter sealed
  if !guarded.isEmpty then
    let v := viewOf 0x6474e552 4 1 guarded
    if loads.any fun l => l.addr ≤ v.addr && s.guarded ≤ l.addr+l.memsz then
      x := {x with sections := x.sections.map fun t => if covered t then {t with region := .sealed} else t}
      back := back.push {v with memsz := s.guarded-v.addr}
  return {x with segments := front ++ loads ++ back}

/-- The segments that PHDRS declares. A section without segment names
goes into those of the section before it. -/
private def declared (o : Options) (c : Context) (s : State) (hs : List Header) (headers : Nat) : Result Build := do
  let names := s.segments
  let within := fun (h : Header) => (Array.range s.sections.size).filter fun i => names[i]!.contains h.name
  let live := fun (i : Nat) => s.sections[i]!.solid && s.sections[i]!.size != 0
  for i in [:s.sections.size] do
    if live i then
      let n := (hs.filter fun h => h.kind == 1 && names[i]!.contains h.name).length
      require (n == 1) s!"section {s.sections[i]!.name} is in {n} PT_LOAD segments"
  let lowest := (s.sections.filter fun t => t.solid && t.size != 0).foldl (fun n t => min n t.addr) (2^64)
  let mut x : Build := {sections := s.sections, file := headers}
  let mut loads := #[]
  for h in hs do
    if h.kind != 1 then continue
    let members := (within h).filter live
    let lead := h.file || h.table
    require (!lead || x.base.isNone) "linker script: two segments hold the headers"
    if members.isEmpty then
      -- Headers alone go on the pages in front of the image.
      let room := alignUp headers c.page
      let start := lowest/c.page*c.page
      if lead then
        require (room ≤ start) "linker script: no room for the program headers before the first section"
        let start := start-room
        let row : Segment := ⟨1,h.flags.getD 4,0,start,headers,headers,c.page,h.load.getD start⟩
        x := {x with base := some start, segments := x.segments.push row}
      else x := {x with segments := x.segments.push ⟨0,0,0,0,0,0,0,0⟩}
    else
      let ss := members.map (s.sections[·]!)
      let first := ss.foldl (fun a b => if b.addr < a.addr then b else a) ss[0]!
      let stop := ss.foldl (fun n t => max n (t.addr+t.size)) 0
      let flags := h.flags.getD (ss.foldl (fun f t => f ||| access o t) 4)
      let shift := (first.load : Int)-first.addr
      if h.load.isNone then
        for t in ss do
          require ((t.load : Int)-t.addr == shift || t.zero)
            s!"section {t.name} is too far from the load address of segment {h.name}"
      x ← x.load c.page headers ⟨members,flags,first.addr,stop,shift,false⟩ flags h.load lead 0
    loads := loads.push x.segments.back!
  let start := o.machine.format.header
  let mut out := #[]
  let mut next := 0
  for h in hs do
    let all := ((within h).map (x.sections[·]!)).toList
    let ss := all.filter fun t => t.size != 0
    let flags := h.flags.getD (ss.foldl (fun f t => f ||| access o t) 4)
    let align := ss.foldl (fun n t => max n t.align) 1
    let row ← match h.kind with
      | 1 =>
        next := next+1
        pure loads[next-1]!
      | 6 =>
        let some base := x.base | throw s!"linker script: segment {h.name} needs a PT_LOAD with the headers"
        let load := ((loads.find? fun l => l.addr == base).map (·.load)).getD base
        pure ⟨6,h.flags.getD 4,start,base+start,headers-start,headers-start,o.machine.word,load+start⟩
      | 7 => if ss.any (·.tls) then thread x c flags else pure (viewOf 7 flags 1 [])
      | 0x6474e551 => pure ⟨h.kind,h.flags.getD (if o.execStack then 7 else 6),0,0,0,o.stack,16,0⟩
      | 0x6474e552 =>
        let v := viewOf h.kind (h.flags.getD 4) 1 ss
        -- The loader rounds the end down to a page.
        let stop := (v.addr+v.memsz)/c.page*c.page
        if stop ≤ v.addr then pure (viewOf 0 0 0 []) else
        x := {x with sections := x.sections.mapIdx fun i t =>
          if names[i]!.contains h.name && t.region == .data && (!t.solid || t.addr+t.size ≤ stop) then {t with region := .sealed} else t}
        pure {v with memsz := stop-v.addr, filesz := min v.filesz (stop-v.addr)}
      | kind => pure (viewOf kind flags align ss)
    out := out.push row
  let has := fun (kind : Nat) => out.any (·.kind == kind)
  let made := fun (name : String) => x.sections.any (madeIn name)
  for (needed,kind,name) in [(made ".dynamic",2,"PT_DYNAMIC"),(made ".interp",3,"PT_INTERP"),(x.sections.any (·.tls),7,"PT_TLS"),
      (made ".eh_frame_hdr",0x6474e550,"PT_GNU_EH_FRAME")] do
    require (!needed || has kind) s!"linker script: PHDRS has no {name} segment for this program"
  return {x with segments := out}

/-- The names that expressions read from the inputs. -/
def imports (p : Plan) (s : Source) : List (String × (Nat ⊕ (Nat × Nat))) := Id.run do
  let own := s.assignments.map (·.1.name)
  let mut at_ : HashMap (Nat × Nat) Nat := {}
  for i in [:p.atoms.size] do at_ := at_.insert (p.atoms[i]!.file,p.atoms[i]!.data.index) i
  let rec tested : Tree → List String
    | .atom _ => []
    | .unary _ a => tested a
    | .infixOp _ a b | .pair _ a b => tested a ++ tested b
    | .branch a b c => tested a ++ tested b ++ tested c
    | .call fn a => match fn, a with
      | "DEFINED", .atom k => [Relr.Dynamic.Script.unquote k]
      | _, _ => tested a
  let names := (s.expressions.flatMap fun t => references t ++ tested t).eraseDups.filter (!own.contains ·)
  names.filterMap fun name =>
    match (p.link.source.index[name]?).map p.link.place with
    | some (.absolute v) => some (name,.inl v)
    | some (.inside f n off) => (at_[(f,n)]?).map fun a => (name,.inr (a,off))
    | _ => none

private def build (o : Options) (c : Context) (loaded : Bool) (headers : Option (List Header)) (s : State) (size : Nat) : Result Build :=
  match headers with
  | none => automatic o c loaded s size
  | some hs => declared o c s hs size

/-- Repeat the script until nothing that it reads changes. The number of
program headers can grow, but it never shrinks again. -/
private def settle (o : Options) (c : Context) (loaded : Bool) (hs : Option (List Header)) : Nat → Option Relr.Dynamic.Script.Later → Nat →
    Result (Final × State × Build)
  | 0, later, size => .error (((c.run later size).problem.map (s!"linker script: {·}")).getD "linker script: the layout does not settle")
  | fuel+1, later, size => do
    let s := c.run later size
    let results := c.results s
    let x := build o c loaded hs s size
    let need := match x with
      | .ok x => o.machine.headers x.segments.size
      | .error _ => size
    if later != some results || size < need then
      return ← settle o c loaded hs fuel (some results) (max size need)
    if let some m := s.problem then throw s!"linker script: {m}"
    disjoint s.sections
    return (⟨c,results,size⟩,s,← x)

/-- The extent of the unwind records, which a reader walks in one go. -/
private def frames (p : Plan) (l : Layout) : Result (Option (Nat × Nat)) := do
  if !l.has ".eh_frame.end" then return none
  let mut first := l.addr ".eh_frame.end"
  let mut size := 4
  for i in [:p.atoms.size] do
    if Frames.named p.atoms[i]!.data then
      first := min first l.atoms[i]!
      size := size+p.atoms[i]!.data.size
  require (first+size == l.stop ".eh_frame.end") "linker script: the .eh_frame records are not kept together"
  return some (first,size)

/-- Put sections that describe others (SHF_LINK_ORDER), such as the unwind table of ARM, in the order of these. -/
def indexed (p : Plan) (steps : List Step) : List Step := Id.run do
  let describes := fun (m : Member) => match m.piece with
    | .atom i => p.atoms[i]!.data.flags &&& 0x80 != 0 || p.machine.unwindTable == some m.kind
    | _ => false
  if !steps.any (·.members.any describes) then return steps
  let mut rank : HashMap (Nat × Nat) Nat := {}
  for s in steps do
    for m in s.members do
      if let .atom i := m.piece then
        if !describes m then rank := rank.insert (p.atoms[i]!.file,p.atoms[i]!.data.index) rank.size
  let place := fun (m : Member) => match m.piece with
    | .atom i => rank.getD (p.atoms[i]!.file,p.atoms[i]!.data.link) 0
    | _ => 0
  return steps.map fun
    | .output o ps => .output o <| ps.map fun
      | .members ms =>
        .members (if ms.all describes then ms.mergeSort fun a b => decide (place a ≤ place b) else ms)
      | q => q
    | s => s

/-- Place the atoms of the plan and the linker's own sections. Also
return the names of sections that the script does not mention. -/
def arrange (o : Options) (source : Source) (p : Plan) (made : Array OutputSection) :
    Result (Layout × Final × List String) := do
  let all := membersOf p made
  for m in all do
    if let .atom i := m.piece then
      require (!reserved.contains m.name)
        s!"{p.link.source.files[p.atoms[i]!.file]!.path}: input section {m.name} is reserved for the linker"
      require (!m.tls || m.writes) s!"read-only thread-local section {m.name}"
  let table := tableOf source p.link.source.files (made.toList.flatMap fun s => aliases o.machine o.static s.name)
  for s in made do
    if let some slot := ((aliases o.machine o.static s.name).flatMap (table.slots table.linker)).head? then
      require (!(table.output slot).discards) s!"linker script: /DISCARD/ takes {s.name}, which the output needs"
  let (steps,orphans) := distribute table o.machine o.static all
  let steps := settled o.starts source (indexed p steps)
  let tlsAlign := all.foldl (fun n m => if m.tls then max n m.align else n) 1
  let c : Context := ⟨steps,source.banks,o.pageSize,o.relro,imports p source,tlsAlign,o.machine⟩
  let start := (source.headers.map fun hs => o.machine.headers hs.length).getD o.machine.format.header
  let (final,s,x) ← settle o c source.countsHeaders source.headers 60 none start
  let x := x.trail
  let l := Layout.make p (x.base.getD 0) final.headers x.sections x.segments tlsAlign
  -- An empty output still has a start, which is also its end.
  let vacant := s.env.sections.filter fun (n,_) => !l.has n
  let bounds : List (String × Nat) := vacant.flatMap fun (n,v) => [("__start_"++n,v.addr),("__stop_"++n,v.addr)]
  let l := {l with defined := HashMap.ofList (bounds ++ s.env.symbols.map fun (n,v,_) => (n,v))}
  let l := match ← frames p l with
    | none => l
    | some extent => {l with parts := l.parts.insert ".eh_frame" extent
                             at_ := l.at_.insert ".eh_frame" (l.at_.getD ".eh_frame.end" 0)}
  -- Tools and other linkers find the dynamic symbols by section header.
  for name in [".dynsym",".dynstr"] do
    for s in l.sections do
      require (!madeIn name s || (s.made.size == 1 && s.pieces.isEmpty)) s!"linker script: {name} needs an output section of its own"
  if x.base.isNone then
    for g in p.link.source.globals do
      if g.owner == .layout true && ["__ehdr_start","__executable_start"].contains g.name && !l.defined.contains g.name then
        require (!g.strong && !o.kind.pic) s!"undefined reference to `{g.name}': the script leaves no room for the headers"
  return (l,final,(orphans.filter fun m => match m.piece with | .atom _ => true | _ => false).map fun m =>
    s!"orphan section `{m.name}' from `{(p.link.source.files[m.file]!).path}'")

end SystemLink.Scripted
