/-! What the inputs of a link say, read directly from the bytes of x86-64 object files. The numbers of
fields are those of the ELF specification. This is one half of the short description of a correct
program, and `ShortProgram` is the other. -/
namespace Short

/-- A byte of a file. Behind its end there are zeros. -/
def byte (b : ByteArray) (i : Nat) : Nat := if h : i < b.size then b[i].toNat else 0

/-- The `n` bytes at `p` as a number, lowest byte first. -/
def num (b : ByteArray) (p n : Nat) : Nat := (List.range n).foldr (fun i v => byte b (p+i) + 256*v) 0

-- Loader checks read the same headers for many symbols. Fold from the high
-- byte down without allocating a list of offsets for each field.
private def readField (b : ByteArray) (p : Nat) : Nat → Nat → Nat
  | 0, v => v
  | i+1, v => readField b p i (byte b (p+i) + 256*v)

private theorem readField_eq (b : ByteArray) (p n v : Nat) :
    (List.range n).foldr (fun i w => byte b (p+i) + 256*w) v = readField b p n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldr_append, readField, List.foldr_cons, List.foldr_nil, ih]

private def field (b : ByteArray) (p n : Nat) := readField b p n 0

@[csimp] private theorem num_field : num = field := by
  funext b p n
  exact readField_eq b p n 0

/-- A 64-bit number with a sign. -/
def signed (v : Nat) : Int := if v < 2^63 then v else (v : Int) - 2^64

/-- The bytes from `p` up to the next zero, at most `n`. -/
def textIn (b : ByteArray) : (n p : Nat) → List Nat
  | 0, _ => []
  | n+1, p => if byte b p = 0 then [] else byte b p :: textIn b n (p+1)

/-- The name at `p`, which ends with a zero. -/
def text (b : ByteArray) (p : Nat) : List Nat := textIn b (b.size-p) p

structure Section where
  name : List Nat
  kind : Nat
  flags : Nat
  offset : Nat
  size : Nat
  link : Nat
  info : Nat
  align : Nat
  entry : Nat
  deriving Inhabited, Repr

/-- It takes memory in the program. -/
def Section.loaded (s : Section) : Bool := s.flags &&& 2 != 0 && s.flags &&& 0x80000000 == 0
def Section.writes (s : Section) : Bool := s.flags &&& 1 != 0
def Section.code (s : Section) : Bool := s.flags &&& 4 != 0
def Section.merges (s : Section) : Bool := s.flags &&& 0x10 != 0
def Section.strings (s : Section) : Bool := s.flags &&& 0x20 != 0
def Section.threads (s : Section) : Bool := s.flags &&& 0x400 != 0
/-- It is all zeros and has no bytes in the file. -/
def Section.zeros (s : Section) : Bool := s.kind == 8

/-- It has the records that lead an unwinder out of each function. -/
def Section.frames (s : Section) : Bool := s.name == ".eh_frame".toList.map Char.toNat

/-- An old list of constructors or destructors, which runs from its last word to its first. In the program the words are turned around. -/
def Section.backwards (s : Section) : Bool := [".ctors",".dtors"].any fun n =>
  s.name == n.toList.map Char.toNat || ((n ++ ".").toList.map Char.toNat).isPrefixOf s.name

/-- Where byte `i` of the section in the program is in the file. -/
def Section.source (s : Section) (i : Nat) : Nat := if s.backwards then s.size-8-i/8*8+i%8 else i

structure Symbol where
  name : List Nat
  bind : Nat
  kind : Nat
  /-- The number of its section, or zero if the file doesn't define it. -/
  place : Nat
  /-- The number comes from another table, since it is large. Other large numbers have a meaning of their own. -/
  extended : Bool
  value : Nat
  size : Nat
  /-- `--defsym` gave the name the address of another one, plus a number. -/
  same : Option (List Nat × Int) := none
  deriving Inhabited, Repr

/-- Storage without a section: SHN_COMMON, or SHN_X86_64_LCOMMON for the large code model. -/
def Symbol.common (s : Symbol) : Bool := !s.extended && (s.place == 0xfff2 || s.place == 0xff02)

/-- Its value is a plain number: SHN_ABS. -/
def Symbol.absolute (s : Symbol) : Bool := !s.extended && s.place == 0xfff1

structure Reloc where
  offset : Nat
  kind : Nat
  symbol : Nat
  addend : Int
  deriving Inhabited, Repr, DecidableEq

structure Object where
  bytes : ByteArray
  /-- It comes from an archive, so the command does not fix its place among the constructors. -/
  member : Bool
  sections : Array Section
  symbols : Array Symbol
  /-- By section. -/
  relocs : Array (List Reloc)
  /-- The names of the COMDAT groups with the numbers of their sections. -/
  groups : List (List Nat × List Nat)
  /-- The command follows LLD's rules for names. -/
  lld : Bool := false
  /-- Of a library: names for which COMMON storage of the program stays, although the library has a variable. -/
  keeps : List (List Nat) := []
  deriving Inhabited

def readSection (b : ByteArray) (names i : Nat) : Section :=
  let p := num b 40 8 + 64*i
  ⟨text b (names + num b p 4),num b (p+4) 4,num b (p+8) 8,num b (p+24) 8,num b (p+32) 8,num b (p+40) 4,num b (p+44) 4,
    num b (p+48) 8,num b (p+56) 8⟩

/-- If there are many sections, the first header has their number and that of the section of names. -/
def readSections (b : ByteArray) : Array Section :=
  let first := num b 40 8
  let count := if num b 60 2 = 0 then num b (first+32) 8 else num b 60 2
  let names := if num b 62 2 = 0xffff then num b (first+40) 4 else num b 62 2
  (Array.range count).map (readSection b (num b (first+64*names+24) 8))

def readSymbols (b : ByteArray) (sections : Array Section) : Array Symbol :=
  match sections.toList.find? (·.kind == 2) with
  | none => #[]
  | some t =>
    let names := sections[t.link]!.offset
    let wide := (sections.toList.find? (·.kind == 18)).map (·.offset)
    (Array.range (t.size/24)).map fun i =>
      let p := t.offset+24*i
      let extended := num b (p+6) 2 == 0xffff
      ⟨text b (names + num b p 4),byte b (p+4) / 16,byte b (p+4) % 16,
        if extended then num b (wide.getD 0+4*i) 4 else num b (p+6) 2,extended,num b (p+8) 8,num b (p+16) 8,none⟩

/-- A number in groups of 7 bits, lowest first, where the highest bit of a byte says that more follow: its value, its
number of bits, and the place behind it. -/
def leb (b : ByteArray) : (fuel p : Nat) → Nat × Nat × Nat
  | 0, p => (0,0,p)
  | fuel+1, p => if byte b p < 128 then (byte b p,7,p+1) else
    let (v,n,q) := leb b fuel (p+1)
    (byte b p-128+128*v,n+7,q)

/-- The same with a sign, if `present`. -/
def sleb (b : ByteArray) (present : Bool) (p : Nat) : Int × Nat :=
  if !present then (0,p) else
    let (v,n,q) := leb b 10 p
    (if v < 2^(n-1) then v else (v : Int)-2^n,q)

/-- The compact relocations of SHT_CREL. Each has the differences to the one before it. The low bits of its first byte say which
of symbol, kind and addend follow, and the other bits belong to the offset. -/
def readCompact (b : ByteArray) (addends : Bool) (shift : Nat) : (count p offset symbol kind : Nat) → (addend : Int) → List Reloc
  | 0, _, _, _, _, _ => []
  | count+1, p, offset, symbol, kind, addend =>
    let bits := if addends then 3 else 2
    let first := byte b p
    let (more,_,q) := if first < 128 then (0,0,p+1) else leb b 10 (p+1)
    let offset := (offset+first%128/2^bits+more*2^(7-bits)) % 2^64
    let (x,q) := sleb b (first % 2 == 1) q
    let (y,q) := sleb b (first / 2 % 2 == 1) q
    let (z,q) := sleb b (addends && first / 4 % 2 == 1) q
    let symbol := ((symbol+x) % 2^32).toNat
    let kind := ((kind+y) % 2^32).toNat
    let addend := signed ((addend+z) % 2^64).toNat
    ⟨offset*2^shift % 2^64,kind,symbol,addend⟩ :: readCompact b addends shift count q offset symbol kind addend

/-- The relocations of section `s`. One of kind 0 asks for nothing. -/
def readRelocs (b : ByteArray) (sections : Array Section) (s : Nat) : List Reloc :=
  List.map (fun r => { r with offset := sections[s]!.source r.offset }) <| List.filter (·.kind != 0) <| (sections.toList.filter fun t => t.info == s).flatMap fun t =>
    if t.kind == 4 then
      (List.range (t.size/24)).map fun i =>
        let p := t.offset+24*i
        ⟨num b p 8,num b (p+8) 4,num b (p+12) 4,signed (num b (p+16) 8)⟩
    else if t.kind == 0x40000014 then
      let (head,_,p) := leb b 10 t.offset
      readCompact b (head / 4 % 2 == 1) (head % 4) (head/8) p 0 0 0 0
    else []

/-- Sections that only describe another one, flag SHF_LINK_ORDER: their numbers, and those of the sections they describe. -/
def describing (sections : Array Section) : List (Nat × Nat) :=
  sections.toList.zipIdx.filterMap fun (s,i) => if s.flags &&& 0x80 != 0 then some (i,s.link) else none

/-- Add the sections that describe one of these, until there are no more. -/
def widen (links : List (Nat × Nat)) : Nat → List Nat → List Nat
  | 0, members => members
  | fuel+1, members =>
    let more := links.foldl (fun ms (i,owner) => if ms.contains owner && !ms.contains i then ms++[i] else ms) members
    if more.length == members.length then members else widen links fuel more

/-- A section that describes a member of a group belongs to it too. -/
def withThose (links : List (Nat × Nat)) (members : List Nat) : List Nat := widen links links.length members

/-- A group is named after its symbol. A symbol without a name stands for that of its section. -/
def readGroups (b : ByteArray) (sections : Array Section) (symbols : Array Symbol) : List (List Nat × List Nat) :=
  let links := describing sections
  (sections.toList.filter fun t => t.kind == 17 && num b t.offset 4 % 2 == 1).map fun t =>
    let s := symbols[t.info]!
    (if s.name = [] then sections[s.place]!.name else s.name,
      withThose links ((List.range (t.size/4-1)).map fun i => num b (t.offset+4+4*i) 4))

def readObject (b : ByteArray) (member : Bool) : Object :=
  let sections := readSections b
  let symbols := readSymbols b sections
  ⟨b,member,sections,symbols,(Array.range sections.size).map (readRelocs b sections),readGroups b sections symbols,false,[]⟩

/-- Byte `i` of section `s`, as the program has it. -/
def Object.byteAt (o : Object) (s i : Nat) : Nat :=
  let t := o.sections[s]!
  if i < t.size then byte o.bytes (t.offset+t.source i) else 0

/-- An unwind record: the bytes from `start` to `stop`. One for a function has the place of a shared record, which has none. -/
structure Frame where
  start : Nat
  stop : Nat
  shared : Option Nat
  deriving Repr, DecidableEq

/-- The records at the bytes `p` to `stop` of a file, as offsets from `base`. Each starts with its length. A length of zero ends them. -/
def framesIn (b : ByteArray) (base stop : Nat) : (fuel p : Nat) → List Frame
  | 0, _ => []
  | fuel+1, p =>
    let next := p+4+num b p 4
    if stop < p+4 ∨ num b p 4 = 0 ∨ stop < next then [] else
      let back := num b (p+4) 4
      ⟨p-base,next-base,if back = 0 then none else some (p+4-back-base)⟩ :: framesIn b base stop fuel next

def Section.records (o : Object) (s : Section) : List Frame :=
  if s.frames then framesIn o.bytes s.offset (s.offset+s.size) s.size s.offset else []

/-! ## Which definition a name has -/

abbrev Inputs := Array Object

/-- An earlier COMDAT group has the same name as one with this section, so the section is left out. -/
def dropped (x : Inputs) (o s : Nat) : Bool :=
  x[o]!.groups.zipIdx.any fun (g,i) => g.2.contains s &&
    ((x[o]!.groups.take i).any (·.1 == g.1) || (List.range o).any fun p => x[p]!.groups.any (·.1 == g.1))

/-- How strong a definition is: 4 for one of the command, 3 for an ordinary one, 2 for COMMON storage, 1 for a weak one, and zero for none. -/
def strength (x : Inputs) (o : Nat) (s : Symbol) : Nat :=
  if s.same.isSome then 4
  else if s.bind = 0 ∨ s.place = 0 then 0
  else if s.common then 2
  else if !s.absolute ∧ dropped x o s.place then 0
  else if s.bind = 2 then 1 else 3

/-- What a reference is to. -/
inductive Target where
  /-- A place in an input section. -/
  | inside (o s offset : Nat)
  /-- A plain number. -/
  | number (v : Nat)
  /-- A name for which only COMMON storage exists. -/
  | common (name : List Nat)
  /-- A name of `--defsym`, which has the address of another name plus a number. -/
  | same (name other : List Nat) (plus : Int)
  /-- No input defines the name. -/
  | open_ (name : List Nat) (weak : Bool)
  deriving DecidableEq, Repr, Inhabited

/-- Where a symbol that has a definition points. -/
def Symbol.target (o : Nat) (s : Symbol) : Target :=
  if let some (n,plus) := s.same then .same s.name n plus
  else if s.absolute then .number s.value
  else if s.common then .common s.name
  else .inside o s.place s.value

/-- The definition number `i` of file `o` is the one that its name has in the program: none is stronger,
and none that is as strong comes earlier. -/
def Wins (x : Inputs) (o i : Nat) : Prop :=
  let s := x[o]!.symbols[i]!
  o < x.size ∧ i < x[o]!.symbols.size ∧ strength x o s ≠ 0 ∧
    ∀ p < x.size, ∀ j < x[p]!.symbols.size, let t := x[p]!.symbols[j]!
      t.name = s.name → strength x p t ≤ strength x o s ∧
        (strength x p t = strength x o s → o < p ∨ o = p ∧ i ≤ j)

/-- What symbol `i` of file `o` refers to, and the kind of thing that is there. A local symbol is its own definition. -/
def Refers (x : Inputs) (o i : Nat) (t : Target) (kind : Nat) : Prop :=
  let s := x[o]!.symbols[i]!
  if s.bind = 0 then s.place ≠ 0 ∧ t = s.target o ∧ kind = s.kind
  else (∃ p j, Wins x p j ∧ x[p]!.symbols[j]!.name = s.name ∧ t = x[p]!.symbols[j]!.target p ∧ kind = x[p]!.symbols[j]!.kind) ∨
    ((∀ p < x.size, ∀ j < x[p]!.symbols.size, x[p]!.symbols[j]!.name = s.name → strength x p x[p]!.symbols[j]! = 0) ∧
      t = .open_ s.name (s.bind == 2) ∧ kind = 0)

/-- The size and alignment of COMMON storage: the largest that any file asks for. -/
def commonSize (x : Inputs) (name : List Nat) : Nat × Nat :=
  x.foldl (fun n o => o.symbols.foldl (fun n s =>
    if s.name == name && s.bind != 0 && s.common then (max n.1 s.size,max n.2 s.value) else n) n) (0,1)

/-- The size of the thing that symbol `i` of file `o` refers to. It is that of the definition, not of the reference. -/
def Sized (x : Inputs) (o i n : Nat) : Prop :=
  let s := x[o]!.symbols[i]!
  if s.bind = 0 then n = s.size
  else ∀ p j, Wins x p j → let d := x[p]!.symbols[j]!
    d.name = s.name → n = if d.common then (commonSize x d.name).1 else d.size

/-- No two ordinary definitions of one name. -/
def Single (x : Inputs) : Prop :=
  ∀ o < x.size, ∀ i < x[o]!.symbols.size, ∀ p < x.size, ∀ j < x[p]!.symbols.size,
    let s := x[o]!.symbols[i]!
    let t := x[p]!.symbols[j]!
    s.name = t.name → strength x o s = 3 → strength x p t = 3 → o = p ∧ i = j

end Short
