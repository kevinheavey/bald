import LinkEdit

/-! Input edits for `--wrap` and `--exclude-libs`. Both change symbol table
entries, and which of them a relocation names. Section contents, relocation fields and definitions stay. -/
namespace LinkEdit

def startsWith (p n : Name) : Bool := p.size ≤ n.size && n.extract 0 p.size == p

/-- The symbol that an undefined reference to `n` asks for. -/
def wrapped (names : List Name) (n : Name) : Name :=
  if names.contains n then ascii "__wrap_" ++ n
  else if startsWith (ascii "__real_") n && names.contains (n.extract 7 n.size) then n.extract 7 n.size
  else n

def Symbol.wrap (names : List Name) (s : Symbol) : Symbol :=
  if s.isLocal || s.defined then s else {s with name := wrapped names s.name}

/-- How far a visibility limits a symbol: default, protected, hidden, internal. -/
def strictness (other : Nat) : Nat := match other%4 with | 0 => 0 | 3 => 1 | 2 => 2 | _ => 3

/-- An entry that takes the place of another. A reference is strong if one of the two is, and a definition stays as it is. The stricter
visibility holds, as in GNU ld. -/
def Symbol.join (s t : Symbol) : Symbol := {s with
  info := if !s.defined && s.info/16 == 2 && t.info/16 == 1 then s.info%16+16 else s.info
  other := if strictness s.other < strictness t.other then s.other/4*4 + t.other%4 else s.other}

/-- Renaming can leave two entries for one name, such as `__wrap_foo` in the
file that defines it and refers to `foo`. Send every relocation to the first
entry, or to the definition if there is one. -/
def Object.unify (o : Object) : Object := Id.run do
  let mut first : Std.HashMap Name Nat := {}
  for h : i in [:o.symbols.size] do
    let s := o.symbols[i]
    if s.isLocal then continue
    match first[s.name]? with
    | none => first := first.insert s.name i
    | some k => if s.defined && !(o.symbols[k]?).any (·.defined) then first := first.insert s.name i
  let target := fun i => match o.symbols[i]? with
    | some s => if s.isLocal then i else first.getD s.name i
    | none => i
  -- A replaced entry keeps its position but no longer names anything.
  let spare : Symbol := {name := .empty, info := 0, sect := absolute}
  let joined := (List.range o.symbols.size).foldl (init := o.symbols) fun a i =>
    if target i == i then a else match o.symbols[i]? with
      | some s => a.modify (target i) (·.join s)
      | none => a
  let symbols := joined.mapIdx fun i s => if target i == i then s else spare
  return {o with
    symbols
    sections := o.sections.map fun s =>
      {s with relocs := s.relocs.map fun r => {r with sym := target r.sym}
              group := s.group.map fun (w,sig,ms) => (w,target sig,ms)}}

/-- Give the relocations that name a definition of `foo` or `__real_foo` an undefined symbol instead. GNU ld wraps references from
other files only. LLD also wraps those in the file that defines the name. -/
def Object.detach (names : List Name) (o : Object) : Object := Id.run do
  let used : Std.HashSet Nat := o.sections.foldl (fun m s => s.relocs.foldl (fun m r => m.insert r.sym) m) {}
  let mut symbols := o.symbols
  let mut moved : Std.HashMap Nat Nat := {}
  for h : i in [:o.symbols.size] do
    let s := o.symbols[i]
    if s.isLocal || !s.defined || wrapped names s.name == s.name || !used.contains i then continue
    moved := moved.insert i symbols.size
    symbols := symbols.push {name := s.name, info := 16, sect := 0}
  if moved.isEmpty then return o
  return {o with symbols, sections := o.sections.map fun s =>
    {s with relocs := s.relocs.map fun r => {r with sym := moved.getD r.sym r.sym}}}

/-- In LLD the visibility of a renamed reference stays with the old name. A weak reference to that name keeps it. -/
def Object.wrap (names : List Name) (o : Object) (lld : Bool := false) : Object :=
  let left := if !lld then #[] else (o.symbols.filter fun s => s.other%4 != 0 && (s.wrap names).name != s.name).map fun s =>
    {name := s.name, info := 32, sect := 0, other := s.other%4}
  let o' := {o with symbols := (o.symbols.map fun s : Symbol =>
    let t := s.wrap names
    if lld && t.name != s.name then {t with other := t.other/4*4} else t) ++ left}
  if o'.symbols == o.symbols then o else o'.unify

/-- Hidden definitions bind inside the output and are never exported.
Internal symbols already do both. -/
def Symbol.hide (s : Symbol) : Symbol :=
  if s.isLocal || !s.defined || s.other%4 == 1 then s else {s with other := s.other/4*4+2}

def Object.hide (o : Object) : Object := {o with symbols := o.symbols.map Symbol.hide}

/-! Only the name of an undefined symbol and the visibility of a definition
can change. -/

theorem wrap_defined {names : List Name} {s : Symbol} (h : s.defined) : s.wrap names = s := by
  simp [Symbol.wrap,h]

theorem wrap_reference {names : List Name} {s : Symbol} (global : s.isLocal = false) (h : s.defined = false) :
    s.wrap names = {s with name := wrapped names s.name} := by
  simp [Symbol.wrap,h,global]

theorem hide_only (s : Symbol) : ∃ v, s.hide = {s with other := v} := by
  unfold Symbol.hide
  split
  · exact ⟨s.other,rfl⟩
  · exact ⟨_,rfl⟩

#guard wrapped [ascii "malloc"] (ascii "malloc") == ascii "__wrap_malloc"
#guard wrapped [ascii "malloc"] (ascii "__real_malloc") == ascii "malloc"
#guard wrapped [ascii "malloc"] (ascii "__real_free") == ascii "__real_free"
#guard wrapped [ascii "malloc"] (ascii "__wrap_malloc") == ascii "__wrap_malloc"

end LinkEdit
