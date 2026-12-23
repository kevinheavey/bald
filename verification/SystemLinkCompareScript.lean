import SystemLinkAudit

/-! Code can use names that the placement script defines, to find what the script puts
beside them. Such a name can be anywhere, as long as it says the same about the input
sections as in our own link. -/
namespace SystemLink.Compare
open Std Relr Relr.Elf

/-- The input bytes of an atom. The plan can already have changed the code of
thread-local accesses. -/
def origin (x : Image) (i : Nat) : Contribution :=
  let a := x.plan.atoms[i]!
  if !a.data.code then a.data else
    let d := x.plan.link.source.files[a.file]!.sections[a.data.index]!
    if d.size == a.data.size && d.name == a.data.name then d else a.data

/-- Pieces of an output section with their offsets, and its size. -/
def piecesOf (x : Image) (name : String) : List (Nat × Nat) × Nat :=
  match x.layout.at_[name]? with
  | some i => (x.layout.sections[i]!.pieces.toList,x.layout.sections[i]!.size)
  | none => ([],0)

/-- The section that a name delimits, and whether at the end. -/
def delimits (name : String) : Option (String × Bool) :=
  let arrays := ["preinit_array","init_array","fini_array"]
  match arrays.find? fun a => name == s!"__{a}_start" || name == s!"__{a}_end" with
  | some a => some ("."++a,name == s!"__{a}_end")
  | none => match name.dropPrefix? "__start_", name.dropPrefix? "__stop_" with
    | some s, _ => some (s.toString,false)
    | _, some s => some (s.toString,true)
    | _, _ => none

/-- Names that code relies on in the same way whatever a script says. -/
def usual : List String := ["__rela_iplt_start","__rela_iplt_end","_DYNAMIC","_GLOBAL_OFFSET_TABLE_"]

/-- The value of a name that the placement script defines, and whether it is an
address. -/
def scripted (x : Image) (name : String) : Option (Nat × Bool) := do
  let k ← x.plan.link.source.index[name]?
  let .layout moves := x.plan.place k | none
  if usual.contains name then none
  let own ← x.layout.defined[name]?
  -- The start and end of a section keep that meaning. If there is no such
  -- section and no difference between the two, only that matters.
  if let some (s,stop) := delimits name then
    if x.layout.has s && own == x.layout.addr s+(if stop then (piecesOf x s).2 else 0) then none
    let both := ["start","end"].map (s!"_{s.map fun c => if c == '.' then '_' else c}_"++·) ++ ["__start_"++s,"__stop_"++s]
    let values := both.filterMap (x.layout.defined[·]?)
    if !x.layout.has s && values.length ≥ 2 && values.all (· == own) then none
  return (own,moves)

/-- Input sections that have memory in our own link, as an index, address and size. If
functions have moved, code is not where the script puts it. -/
def occupied (x : Image) (moved : Bool) : List (Nat × Nat × Nat) :=
  (List.range x.plan.atoms.size).filterMap fun i =>
    let d := origin x i
    if d.size == 0 || d.tls && d.zero || moved && d.code then none else some (i,x.layout.atoms[i]!,d.size)

/-- The closest input section in front of an address. -/
def previous (x : Image) (moved : Bool) (a : Nat) : Option (Nat × Nat × Nat) :=
  (occupied x moved).foldl (init := none) fun best s =>
    if s.2.1+s.2.2 ≤ a && best.all (fun t => t.2.1+t.2.2 < s.2.1+s.2.2) then some s else best

/-- The closest input section at or after an address. -/
def following (x : Image) (moved : Bool) (a : Nat) : Option (Nat × Nat × Nat) :=
  (occupied x moved).foldl (init := none) fun best s =>
    if a ≤ s.2.1 && best.all (fun t => s.2.1 < t.2.1) then some s else best

/-- Bytes that a data statement of the script puts at an address. -/
def statement (x : Image) (a : Nat) : Option ByteArray :=
  x.layout.sections.toList.findSome? fun s => s.data.toList.findSome? fun (off,d) =>
    if !s.zero && s.addr+off == a then some d else none

/-- The input sections between two names of the script, if they are all of one
output section and nothing else is there. The offsets count from the first name. -/
def between (x : Image) (m n : String) : List (Nat × Nat) :=
  match scripted x m, scripted x n with
  | some (a,true), some (z,true) =>
    if z ≤ a then [] else (x.layout.sections.toList.findSome? fun s =>
      if a < s.addr || s.addr+s.size < z || !s.made.isEmpty || !s.data.isEmpty then none else
        some (s.pieces.toList.filterMap fun (i,off) =>
          if !((origin x i).tls && (origin x i).zero) && a ≤ s.addr+off && s.addr+off+(origin x i).size ≤ z then some (i,s.addr+off-a) else none)).getD []
  | _, _ => []

/-- Where a name leads by itself: to the section that starts there. Empty storage
may be further away. -/
def landmark (x : Image) (name : String) (a : Nat) : List (Nat × Nat) := Id.run do
  let some (own,true) := scripted x name | return []
  let some (i,at_,_) := following x false own | return []
  let d := origin x i
  return if at_ == own && (statement x own).isNone && !d.zero && d.flags &&& 0x10 == 0 && !d.code && !d.tls then [(i,a)] else []

/-- The sections between each two names, which a program can walk. -/
def ranges (x : Image) (names : Array (String × Nat)) : List (Nat × Nat) :=
  names.toList.flatMap fun (m,a) => names.toList.flatMap fun (n,_) => (between x m n).map fun (i,off) => (i,a+off)

/-- Each name is next to the same input section or data, no compared section
is on another side of it, and two names enclose the same sections at the same distances. -/
def placed (x : Image) (v : View) (b : ByteArray) (sections : HashMap Nat Nat) (names : Array (String × Nat)) (moved : Bool) :
    Result Unit := do
  let holds := fun i a => sections[i]? == some a
  let own := names.filterMap fun (n,a) => (scripted x n).map fun s => (n,a,s)
  for (n,a,start,moves) in own do
    let wrong := s!"`{n}' of the script differs"
    require (own.all fun (m,z,_) => m != n || z == a) wrong
    if start == x.layout.base && v.offset b a 64 == some 0 then continue
    if !moves then
      require (a == start) wrong
      continue
    for (i,base) in sections.toList do
      let d := origin x i
      if d.size == 0 || d.tls && d.zero || moved && d.code then continue
      require (if x.layout.atoms[i]! < start then base+d.size ≤ a else a ≤ base) wrong
    if let some d := statement x start then
      require ((v.offset b a d.size).any fun p => (b.extract p (p+d.size)).data == d.data) wrong
      continue
    let before := (previous x moved start).any fun (i,at_,_) => holds i (a-(start-at_)) && start-at_ ≤ a
    require (before || (following x moved start).any fun (i,at_,_) => holds i (a+(at_-start))) wrong
  for (m,a,start,_) in own do
    for (n,z,stop,_) in own do
      let inside := between x m n
      require (inside.isEmpty || z+start == a+stop && inside.all fun (i,off) => holds i (a+off))
        s!"different sections between `{m}' and `{n}'"

end SystemLink.Compare
