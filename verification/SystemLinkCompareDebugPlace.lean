import SystemLinkCompareDebugOrder

/-! Where a finished file has each section of the inputs. Symbols and debug
information say so. What they say counts only if the contents are there, no two
sections overlap, and references between the sections lead to the same places. -/
namespace SystemLink.Debug
open LinkObjects Relr.Elf LinkEdit LinkFinish

/-- Whether an input section is one of the program's own, in one piece. -/
def solid (s : LinkEdit.Section) : Bool :=
  s.allocated && s.kind != 7 && s.name != ascii ".eh_frame" && s.flags &&& 0x10 == 0

/-- Whether `--icf` can give the section the address of an equal one: nothing writes to it after the loader. -/
def foldable (s : LinkEdit.Section) : Bool :=
  solid s && s.size > 0 && s.kind != 8 && s.flags &&& 0x400 == 0 &&
    (s.flags &&& 1 == 0 || s.name == ascii ".data.rel.ro" || hasPrefix s.name ".data.rel.ro.")

/-- Bytes near a relocation that a linker may change, as offsets. It can replace
the instruction of a GOT or thread-local access. `SystemLinkCompare` says by what. -/
def slack (r : Reloc) : Nat × Nat :=
  if [19,20].contains r.kind then (r.offset-4,r.offset+16)
  else if [9,22,34,41,42,43,44,45,50,51].contains r.kind then (r.offset-6,r.offset+4)
  else if r.kind == 35 then (r.offset,r.offset+2)
  else (r.offset,r.offset+fieldWidth r.kind)

def touched (s : LinkEdit.Section) : Std.HashSet Nat :=
  s.relocs.foldl (init := {}) fun m r =>
    let (a,b) := slack r
    (List.range (b-a)).foldl (fun m i => m.insert (a+i)) m

/-- The section is at this address, apart from relocated fields. An empty one needs
no alignment, but it is inside or next to another section. -/
def File.Has (f : File) (s : LinkEdit.Section) (base : Nat) : Prop :=
  if s.size = 0 then f.rows.any (fun r => r.allocated && r.addr ≤ base && base ≤ r.addr+r.size) = true else
  base % max 1 s.align = 0 ∧
    if s.kind = 8 ∧ s.flags &&& 0x400 ≠ 0 then
      f.programs.any (fun p => p.kind == 7 && p.vaddr+p.filesz ≤ base && base+s.size ≤ p.vaddr+p.memsz) = true
    else match f.offset base s.size 4 with
      | none => s.kind = 8 ∧ f.zeros base s.size = true
      | some p => (f.offset base s.size (4 ||| (if s.flags &&& 1 != 0 then 2 else 0) ||| (if s.flags &&& 4 != 0 then 1 else 0))).isSome = true ∧
        (let free := touched s
        (List.range s.size).all (fun q => (if s.kind == 8 then 0 else s.data.get! q) == f.bytes.get! (p+q) || free.contains q)) = true

instance (f : File) (s base) : Decidable (f.Has s base) := by
  unfold File.Has
  have : Decidable (if s.kind = 8 ∧ s.flags &&& 0x400 ≠ 0 then
      f.programs.any (fun p => p.kind == 7 && p.vaddr+p.filesz ≤ base && base+s.size ≤ p.vaddr+p.memsz) = true
    else match f.offset base s.size 4 with
      | none => s.kind = 8 ∧ f.zeros base s.size = true
      | some p => (f.offset base s.size (4 ||| (if s.flags &&& 1 != 0 then 2 else 0) ||| (if s.flags &&& 4 != 0 then 1 else 0))).isSome = true ∧
        (let free := touched s
        (List.range s.size).all (fun q => (if s.kind == 8 then 0 else s.data.get! q) == f.bytes.get! (p+q) || free.contains q)) = true) := by
    split
    · infer_instance
    · split <;> infer_instance
  split <;> infer_instance

/-! ## Names -/

/-- What a global name means: the unit and row that define it. -/
abbrev Owners := Std.HashMap Name (Nat × Symbol)

/-- A strong definition wins over tentative ones, and those win over weak ones. -/
def owners (us : Array Input) (dead : Std.HashMap Key (Option Key)) : Owners := Id.run do
  let rank := fun (s : Symbol) => if s.sect == common then 2 else if s.binding == 2 then 1 else 3
  let mut out : Owners := {}
  for h : i in [:us.size] do
    for s in us[i].object.symbols do
      if s.isLocal || s.sect == 0 || dead.contains (i,s.sect-1) then continue
      let better := match out[s.name]? with
        | none => true
        | some (_,t) => rank t < rank s
      if better then out := out.insert s.name (i,s)
  return out

structure Context where
  file : File
  /-- The input objects in link order, with expanded debug sections. -/
  units : Array Input
  /-- Copies of COMDAT groups that are left out, with those that stay. -/
  dead : Std.HashMap Key (Option Key)
  owners : Owners
  symbols : Array Symbol
  /-- Defined rows of the symbol table by name. -/
  rows : Std.HashMap Name (Array Symbol)
  linker : Linker
  /-- `--icf` lets equal sections share an address. -/
  folds : Bool

def Context.make (file : File) (units : Array Input) (symbols : Array Symbol) (linker : Linker) (folds : Bool) : Context :=
  let dead := duplicates units
  let rows := symbols.foldl (init := {}) fun m s =>
    if s.sect == 0 || s.kind == 3 || s.kind == 4 then m else m.insert s.name ((m.getD s.name #[]).push s)
  ⟨file,units,dead,Debug.owners units dead,symbols,rows,linker,folds⟩

def Context.section? (c : Context) (k : Key) : Option LinkEdit.Section := (c.units[k.1]?).bind (·.object.sections[k.2]?)

def Context.label (c : Context) (k : Key) : String :=
  s!"{((c.units[k.1]?).map (·.name)).getD "input"}:({((c.section? k).map (text ·.name)).getD "?"})"

/-- Whether our own link of the same command has the section. -/
def Context.kept (c : Context) (k : Key) : Bool := ((c.units[k.1]?).bind fun u => u.place k.2 0).isSome

/-! ## Evidence -/

/-- Addresses that parts of the file give for a section. -/
abbrev Evidence := Std.HashMap Key (List (Nat × String))

def Evidence.add (e : Evidence) (k : Key) (base : Nat) (part : String) : Evidence :=
  let old := e.getD k []
  if old.contains (base,part) then e else e.insert k ((base,part)::old)

/-- The start of the section that holds a symbol with this value. -/
def Context.origin (c : Context) (k : Key) (value inside : Nat) : Option Nat := do
  let s ← c.section? k
  let a := value+(if s.flags &&& 0x400 != 0 then c.file.tlsBase else 0)
  if inside ≤ a then some (a-inside) else none

def alike (s t : Symbol) : Bool := s.kind == t.kind && s.size == t.size

/-- The inputs in the order of their code. One without code of its own stays behind its neighbour. -/
def Context.sorted (c : Context) (e : Evidence) : Array Input := Id.run do
  let special := [".text.unlikely",".text.startup",".text.exit",".text.hot"]
  let mut rows := #[]
  let mut last := 0
  for h : i in [:c.units.size] do
    let u := c.units[i]
    let own := u.object.sections.toList.zipIdx.findSome? fun (s,j) =>
      if s.size == 0 || !(s.name == ascii ".text" || hasPrefix s.name ".text.") || special.any (hasPrefix s.name ·) then none
      else match e.getD (i,j) [] with
        | [(a,_)] => some a
        | _ => none
    last := own.getD last
    rows := rows.push (last,i)
  return (rows.toList.mergeSort fun s t => s.1 < t.1 || s.1 == t.1 && s.2 ≤ t.2).toArray.filterMap fun (_,i) => c.units[i]?

/-- If the code at `a` jumps to what some resolver returns, that resolver. A
program that takes the address of such a function needs one fixed address for it. -/
def File.resolver (f : File) (a : Nat) : Option Nat := do
  let p ← f.offset a 6 5
  let b := f.bytes
  let mark := if number b p 4 == 0xfa1e0ff3 then 4 else 0
  let bound := if number b (p+mark) 1 == 0xf2 then 1 else 0
  let q := p+mark+bound
  guard (number b q 2 == 0x25ff)
  let slot := (a+(q-p)+6+CoreLink.signed 4 (number b (q+2) 4)).toNat
  f.rows.toList.findSome? fun r =>
    if r.kind != 4 || !r.allocated then none else (List.range (r.size/24)).findSome? fun i =>
      let e := r.start+24*i
      if number b e 8 == slot && number b (e+8) 8 == 37 then some (number b (e+16) 8) else none

/-- Names that only one symbol has tell where its section is. -/
def Context.named (c : Context) : Evidence := Id.run do
  let mut locals : Std.HashMap Name Nat := {}
  for u in c.units do
    for s in u.object.symbols do
      if s.isLocal && s.kind != 3 && s.kind != 4 && s.sect != 0 && s.sect < 0x100000000 then
        locals := locals.insert s.name (locals.getD s.name 0+1)
  let mut out : Evidence := {}
  for h : i in [:c.units.size] do
    for s in c.units[i].object.symbols do
      if s.sect == 0 || s.sect ≥ 0x100000000 || s.name.isEmpty || s.kind == 3 then continue
      let k := (i,s.sect-1)
      if !(c.section? k).any solid || c.dead.contains k then continue
      let rows := c.rows.getD s.name #[]
      let row := if s.isLocal then if locals.getD s.name 0 == 1 then rows.filter (·.isLocal) else #[]
        else if (c.owners[s.name]?).any (·.1 == i) then
          -- A hidden name can be local in the output, like that of another file.
          let strong := rows.filter (!·.isLocal)
          if strong.isEmpty then rows.filter fun t => alike s t || s.kind == 10 && t.kind == 2 && (c.file.resolver t.value).isSome else strong
        else #[]
      if row.size == 1 then
        let t := row[0]!
        let value := if s.kind == 10 && t.kind == 2 then (c.file.resolver t.value).getD t.value else t.value
        if let some base := c.origin k value s.value then out := out.add k base "symbol table"
  return out

/-! ## The verdict -/

structure Placement (c : Context) where
  at_ : Std.HashMap Key Nat

/-- Say which part is wrong. Of two addresses, the one with the right contents counts. -/
def Context.judge (c : Context) (k : Key) (found : List (Nat × String)) : Check Nat := do
  let some s := c.section? k | unsupported "missing input section"
  let bases := (found.map (·.1)).eraseDups
  let good := bases.filter fun a => decide (c.file.Has s a)
  match bases,good with
  | [a],[_] => return a
  | [a],[] =>
    if (found.map (·.2)).eraseDups.length > 1 then wrong "loaded contents" s!"{c.label k} differs at {a}"
    let part := ((found.head?).map (·.2)).getD "symbol table"
    -- Without its own contents nothing else could be checked.
    wrong part s!"the contents of {c.label k} are not at {a}"
  | _,[a] =>
    let part := ((found.find? (·.1 != a)).map (·.2)).getD "symbol table"
    wrong part s!"{c.label k} is at {a}, not at {bases.filter (· != a)}"
  | _,_ => wrong (if found.all (·.2 == "symbol table") then "symbol table" else "debug information") s!"several addresses for {c.label k}"

/-- The displacement of a call or another plain reference, and what it counts from. -/
def reach (r : Reloc) (p : Nat) : Option (Nat × Nat) :=
  if [2,4].contains r.kind then some (4,p) else if [10,11].contains r.kind then some (4,0)
  else if r.kind == 24 then some (8,p) else if r.kind == 1 then some (8,0) else none

/-- Local names can repeat. Take the places with the right contents that no other
section has. With `--icf` an equal section can be at the same place. -/
def Context.settle (c : Context) (e : Evidence) : Check (Std.HashMap Key Nat) := do
  let mut at_ : Std.HashMap Key Nat := {}
  let mut taken : Std.HashMap Nat LinkEdit.Section := {}
  let free := fun (taken : Std.HashMap Nat LinkEdit.Section) a (d : LinkEdit.Section) =>
    (taken[a]?).all fun t => c.folds && foldable d && foldable t && t.size == d.size
  for (k,found) in e.toList do
    let a ← c.judge k found
    at_ := at_.insert k a
    if let some s := c.section? k then if s.size > 0 then taken := taken.insert a s
  -- What the sections with a place refer to tells apart local functions with equal code.
  let mut work := at_.toList
  while !work.isEmpty do
    let mut next := []
    for ((i,j),a) in work do
      let some s := c.section? (i,j) | continue
      if s.kind == 8 then continue
      for r in s.relocs do
        let some (width,from_) := reach r (a+r.offset) | continue
        if width == 8 && c.file.kind != 2 then continue
        let some t := (c.units[i]?).bind (·.object.symbols[r.sym]?) | continue
        if !t.isLocal || t.sect == 0 || t.sect ≥ 0x100000000 || t.kind == 10 then continue
        let k := (i,t.sect-1)
        if at_.contains k || c.dead.contains k then continue
        let some d := c.section? k | continue
        if !solid d || d.size == 0 || d.flags &&& 0x400 != 0 then continue
        let some p := c.file.offset (a+r.offset) width 4 | continue
        let b := (CoreLink.signed width (number c.file.bytes p width)+from_-r.addend-t.value) % 2^64
        let b := b.toNat
        if !free taken b d || !decide (c.file.Has d b) then continue
        at_ := at_.insert k b
        taken := taken.insert b d
        next := (k,b)::next
    work := next
  for h : i in [:c.units.size] do
    for s in c.units[i].object.symbols do
      if !s.isLocal || s.sect == 0 || s.sect ≥ 0x100000000 || s.name.isEmpty || s.kind == 3 then continue
      let k := (i,s.sect-1)
      let some d := c.section? k | continue
      if !solid d || at_.contains k || c.dead.contains k || d.size == 0 then continue
      let places := (c.rows.getD s.name #[]).toList.filterMap fun t =>
        if !t.isLocal || !alike s t then none else
          (c.origin k t.value s.value).filter fun a => free taken a d && decide (c.file.Has d a)
      -- If all of the contents are relocated, the inside of another section can look right too.
      let places := if places.length < 2 then places else places.filter fun a => at_.toList.all fun (k',a') =>
        (c.section? k').all fun d' => (d'.kind == 8 && d'.flags &&& 0x400 != 0) || a+d.size ≤ a' || a'+d'.size ≤ a || a == a'
      -- A place of its own comes before a shared one.
      if let some a := (places.find? (!taken.contains ·)).or places.head? then
        at_ := at_.insert k a
        taken := taken.insert a d
  return at_

/-- Leave out repeated rows with a mark, but not the last. -/
def once : List (Nat × Nat × Bool) → List (Nat × Nat)
  | [] => []
  | x::xs => if x.2.2 && xs.head? == some x then once xs else (x.1,x.2.1)::once xs

/-- The addresses of all sections in order, without empty ones. Folded sections count as one. Thread-local
storage without contents takes no room in the program. -/
def Context.spans (c : Context) (at_ : Std.HashMap Key Nat) : List (Nat × Nat) :=
  once <| (at_.toList.filterMap fun (k,a) => (c.section? k).bind fun s =>
    if s.size == 0 || (s.kind == 8 && s.flags &&& 0x400 != 0) then none else some (a,s.size,c.folds && foldable s)).mergeSort fun s t => s.1 ≤ t.1

/-- The sections of each address that several of them share. -/
def Context.crowds (c : Context) (at_ : Std.HashMap Key Nat) : Std.HashMap Nat (List Key) :=
  if !c.folds then {} else
    let all := at_.toList.foldl (init := ({} : Std.HashMap Nat (List Key))) fun m (k,a) =>
      if (c.section? k).any foldable then m.insert a (k::m.getD a []) else m
    all.filter fun _ ks => ks.length > 1

/-- What a plain relocation of the program refers to: the address of its target
if the file has to use exactly this one. -/
def Context.direct (c : Context) (at_ : Std.HashMap Key Nat) (i : Nat) (r : Reloc) : Option Nat := do
  let s ← (c.units[i]?).bind (·.object.symbols[r.sym]?)
  let shared := c.file.kind == 3 && (c.file.programs.all (·.kind != 3))
  let (j,t) ← if s.isLocal then some (i,s) else if shared && !s.hidden then none else c.owners[s.name]?
  guard (t.sect != 0 && t.sect < 0x100000000 && t.kind != 10 && s.name != ascii "__tls_get_addr")
  let k := (j,t.sect-1)
  let d ← c.section? k
  guard (solid d && d.flags &&& 0x400 == 0)
  return (← at_[k]?)+t.value

/-- Calls and other direct references agree with the places. This tells apart
functions with equal code. -/
def Context.linked (c : Context) (at_ : Std.HashMap Key Nat) : Check Nat := do
  let mut count := 0
  for (k,a) in at_.toList do
    let some s := c.section? k | continue
    if s.kind == 8 then continue
    for r in s.relocs do
      let width := if [2,4,10,11].contains r.kind then 4 else if r.kind == 24 || (r.kind == 1 && c.file.kind == 2) then 8 else 0
      if width == 0 then continue
      let some t := c.direct at_ k.1 r | continue
      let some p := c.file.offset (a+r.offset) width 4 | continue
      let v := t+r.addend+(if [2,4,24].contains r.kind then 2^64-(a+r.offset) else 0)
      must (number c.file.bytes p width == v % 2^(8*width)) "loaded contents"
        s!"a reference in {c.label k} at {a+r.offset} does not lead where symbols and debug information say"
      count := count+1
  return count

/-- The places of input sections, with what makes them certain. -/
structure Placed (c : Context) where
  at_ : Std.HashMap Key Nat
  present : ∀ x ∈ at_.toList, ∀ s ∈ c.section? x.1, c.file.Has s x.2
  apart : CoreLink.Layout.separate 0 (c.spans at_) = true
  references : Nat

def Context.place (c : Context) (e : Evidence) : Check (Placed c) := do
  let at_ ← c.settle e
  let present ← mustHold (∀ x ∈ at_.toList, ∀ s ∈ c.section? x.1, c.file.Has s x.2) "symbol table" "contents are missing"
  let apart ← mustHold (CoreLink.Layout.separate 0 (c.spans at_) = true) "symbol table" "two sections at one address"
  return ⟨at_,present.down,apart.down,← c.linked at_⟩

/-- Sections of the inputs do not share memory, except for folded ones that `spans` counts once. -/
theorem Placed.disjoint {c : Context} (p : Placed c) : (c.spans p.at_).Pairwise fun s t => s.1+s.2 ≤ t.1 :=
  (CoreLink.Layout.separate_apart p.apart).2

end SystemLink.Debug
