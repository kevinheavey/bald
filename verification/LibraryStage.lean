import SystemLinkResolve

/-! What the stage that reads shared libraries owes to the later ones. `Library` is what Bald knows about a library after
that. `Reads` compares it with the reference's reading of the same file. It is computed, so
[the test](library_stage.py) runs it on what Bald's parser returns for real libraries. -/
namespace SystemLink.Stages
open Std

/-- What Bald records about a definition of a library. -/
structure LibrarySymbol where
  version : Option String
  weak : Bool
  /-- The library itself always uses its own definition. -/
  protected_ : Bool
  absolute : Bool
  kind : Nat
  value : Nat
  size : Nat
  align : Nat
  /-- The library cannot change it once it is loaded. -/
  readonly : Bool
  /-- It gives its size to tentative storage of the program, and takes its place. -/
  grows : Bool
  replaces : Bool
  deriving Inhabited, Repr, DecidableEq

structure Library where
  soname : String
  needed : List String
  /-- Where to look for the needed libraries. -/
  folders : List String
  /-- The definition that a name gets, for each name that a reference can have: `x` for the default version and
  `x@V` for each. -/
  definitions : List (String × LibrarySymbol)
  /-- The names that the library needs from others, and whether it can do without. -/
  requests : List (String × Bool)
  deriving Inhabited

/-- The names under which a reference can find the symbol. -/
def answers (s : SharedSymbol) : List String :=
  if !s.defined then [] else (if s.hidden then [] else [s.name]) ++ s.version.toList.map (s.name ++ "@" ++ ·)

/-- The record is about this symbol. Tentative data of a library is ordinary data for its users. -/
def LibrarySymbol.is (f : SharedFile) (d : LibrarySymbol) (s : SharedSymbol) : Bool :=
  let meets := s.meets false
  d.version == s.version && d.weak == (s.binding == 2) && d.protected_ == (s.visibility == 3) && d.absolute == s.absolute &&
    d.kind == (if s.kind == 5 then 1 else s.kind) && d.value == s.value && d.size == s.size && (s.absolute || d.align == s.align) &&
    -- The value of a thread-local variable is no address.
    (s.absolute || s.kind == 6 || d.readonly == f.readonly.any fun (a,z) => a ≤ s.value && s.value < z) &&
    d.grows == (meets != .yields) && d.replaces == (meets == .replaces)

/-- The definition of a version, which is no symbol of the program. The reference leaves it out. -/
def LibrarySymbol.marker (n : String) (d : LibrarySymbol) : Bool :=
  d.absolute && d.kind == 1 && d.size == 0 && d.version.any fun v => n == v || n == v++"@"++v

/-- The first symbol that answers to each name, as the reference takes it. -/
def firsts (f : SharedFile) : HashMap String SharedSymbol :=
  f.symbols.foldl (init := {}) fun all s => (answers s).foldl (init := all) fun all n => all.insertIfNew n s

/-- Each record of a chain of version definitions is complete and leads to the next. The chain has `count` records. -/
def chained (b : ByteArray) (stop names : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | count+1, p =>
    let number := Relr.Elf.number b
    let next := number (p+16) 4
    p+20 ≤ stop && number p 2 == 1 && number (p+4) 2 < 0x8000 && number (p+6) 2 != 0 && 20 ≤ number (p+12) 4 && p+number (p+12) 4+8 ≤ stop &&
      number (p+12) 4 % 4 == 0 && number (p+number (p+12) 4) 4 < names &&
      if count == 0 then next == 0 else next != 0 && (p+next) % 4 == 0 && chained b stop names count (p+next)

/-- Each record of a library in `.gnu.version_r` is at a multiple of 4. -/
def evenAsks (b : ByteArray) : Nat → Nat → Bool
  | 0, _ => true
  | count+1, q => let next := Relr.Elf.number b (q+12) 4; q % 4 == 0 && (next == 0 || evenAsks b count (q+next))

/-- The same for all libraries. -/
def evenNeeds (b : ByteArray) : Nat → Nat → Bool
  | 0, _ => true
  | count+1, p =>
    let number := Relr.Elf.number b
    p % 4 == 0 && evenAsks b (number (p+2) 2) (p+number (p+8) 4) && (number (p+12) 4 == 0 || evenNeeds b count (p+number (p+12) 4))

/-- The parts of a search path between its colons. -/
def pathParts (path : String) : List String := (path.toList.splitOn ':').map String.ofList

#guard pathParts "" == [""] && pathParts "a:b" == ["a","b"] && pathParts "a::b" == ["a","","b"]
#guard ["","a","a:b",":a::b:","/x/y:$ORIGIN"].all fun p => pathParts p == p.splitOn ":"

/-- What linkers write into every library, and Bald and the reference rely on in different ways. Nothing is claimed about a library that breaks this.
- It has one dynamic section, with at most one own name and one search path of each kind.
- The version tables use the string table of the dynamic section, and the definitions are a chain of as many records as their header says.
  The needed versions are in the file, each record at a multiple of 4: Bald stops at one that is not, and the reference reads on.
- Each symbol has a name, a kind and a visibility that a library can show, and a section with the access of the segment at its address. The
  section need not contain it: linkers put `_end` elsewhere. GNU ld can also list `__start_x` as hidden. Loaders and linkers pass over hidden definitions. Local symbols come first, and symbol 0 is one of them. A thread-local symbol has a thread-local section.
- A defined symbol is not local to the library by its version, and no two have the same name and version.
- The alignment of a section is 0 or a power of two.
- The file is smaller than 4 GiB. -/
def intact (b : ByteArray) (f : SharedFile) : Bool := match (Machine.format .x86).readInfo 3 62 b 11 with
  | .error _ => false
  | .ok info =>
    let sections := info.sections.toList
    let versions := sections.find? (·.kind == 0x6fffffff)
    let names := f.symbols.toList.flatMap answers
    let tags := (sections.filter (·.kind == 6)).flatMap (SharedFile.tags .x86 b)
    -- Segments that nothing can write to. Those that the loader protects later belong to `f.readonly` as well.
    let (base,count) := (Machine.format .x86).programs b
    let fixed := (((List.range count).map fun i => (Machine.format .x86).readProgram b (base+56*i)).filter fun h =>
      h.kind == 1 && h.flags &&& 2 == 0).map fun h => (h.addr,h.addr+h.memsz)
    b.size < 2^32 && (sections.filter (·.kind == 6)).length == 1 && [14,15,29].all (fun t => (tags.filter (·.1 == t)).length ≤ 1) &&
    (sections.all fun s => ![0x6ffffffd,0x6ffffffe].contains s.kind || sections.any fun d => d.kind == 6 && d.link == s.link) &&
    (sections.all fun s => s.kind != 0x6ffffffd || chained b (s.start+s.size) ((info.sections[s.link]?).elim 0 (·.size)) s.info s.start) &&
    (sections.all fun s => s.kind != 0x6ffffffe || s.start+s.size ≤ b.size && evenNeeds b s.info s.start) &&
    ((List.range info.sections.size).all fun i =>
      let align := Relr.Elf.number b (Relr.Elf.number b 40 8+64*i+48) 8
      align == 0 || align < 2^31 && 2^align.log2 == align) &&
    (HashSet.ofList names).size == names.length &&
    -- Local symbols come first, and the table says how many there are.
    (sections.all fun h => h.kind != 11 || (List.range info.symbols.size).all fun i => h.info ≤ i || info.symbols[i]!.binding == 0) &&
    (info.symbols[0]?).all (·.binding == 0) && (List.range info.symbols.size).tail.all fun i =>
      let s := info.symbols[i]!
      -- A hidden definition is for nobody.
      s.binding == 0 || s.sect != 0 && (s.other%4 == 1 || s.other%4 == 2) || !s.name.isEmpty && [0,1,2,5,6,10].contains s.kind && [0,3].contains (s.other%4) &&
        (s.sect == 0 || (versions.all fun v => Relr.Elf.number b (v.start+2*i) 2 % 0x8000 != 0) &&
          (s.sect == 0xfff1 || (info.sections[s.sect]?).any fun h =>
            let writable := h.flags &&& 1 != 0
            if s.kind == 6 then h.flags &&& 0x400 != 0 else
              writable == !((if writable then fixed else f.readonly).any fun (a,z) => a ≤ s.value && s.value < z)))

/-- The version indexes that a library in `.gnu.version_r` lists, from its record at `q` on. -/
def listed (b : ByteArray) (stop : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | count+1, q =>
    let number := Relr.Elf.number b
    if q % 4 != 0 || q+16 > stop then [] else number (q+6) 2 % 0x8000 ::
      if number (q+12) 4 == 0 then [] else listed b stop count (q+number (q+12) 4)

/-- The same for all libraries. -/
def asked (b : ByteArray) (stop : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | count+1, p =>
    let number := Relr.Elf.number b
    if p % 4 != 0 || p+16 > stop then [] else listed b stop (number (p+2) 2) (p+number (p+8) 4) ++
      if number (p+12) 4 == 0 then [] else asked b stop count (p+number (p+12) 4)

/-- The tables have the form that the ELF specification gives them, and the file is smaller than 4 GiB. Bald checks more of the form than
the reference, which only fails if it cannot read what it needs. As linkers write it, all version tables use the strings of the only dynamic section. -/
def tidy (b : ByteArray) : Bool := match (Machine.format .x86).readInfo 3 62 b 11 with
  | .error _ => false
  | .ok info =>
    let number := Relr.Elf.number b
    let sections := info.sections.toList
    let strings := fun (link : Nat) => (info.sections[link]?).any fun s => s.kind == 3 && s.start+s.size ≤ b.size &&
      (s.size == 0 || Relr.Elf.bytes b s.start == 0 && Relr.Elf.bytes b (s.start+s.size-1) == 0)
    let needs := sections.find? (·.kind == 0x6ffffffe)
    b.size < 2^32 && number 40 8 % 8 == 0 &&
    (number 56 2 == 0 || number 54 2 == 56 && number 32 8 % 8 == 0 && number 32 8+56*number 56 2 ≤ b.size) &&
    (sections.filter (·.kind == 6)).length ≤ 1 &&
    (sections.all fun s => ![0x6ffffffd,0x6ffffffe].contains s.kind || sections.any fun d => d.kind == 6 && d.link == s.link) &&
    sections.all fun s =>
      let whole := fun (n : Nat) => s.stride == n && s.size % n == 0
      (s.kind == 8 || s.start+s.size ≤ b.size) &&
      if s.kind == 11 then whole 24 && s.start % 8 == 0 && s.info ≤ s.size/24 && strings s.link
      else if s.kind == 6 then whole 16 && s.start % 8 == 0 && strings s.link &&
        (SharedFile.tags .x86 b s).all fun t => ![1,14,15,29,0x6ffffefc].contains t.1 || t.2 < (info.sections[s.link]?).elim 0 (·.size)
      else if s.kind == 0x6fffffff then whole 2 && s.start % 2 == 0 && (List.range info.symbols.size).all fun i =>
        let index := number (s.start+2*i) 2 % 0x8000
        info.symbols[i]!.sect != 0 || index ≤ 1 || needs.any fun n => (asked b (n.start+n.size) n.info n.start).contains index
      else if s.kind == 0x6ffffffd then strings s.link && s.start % 4 == 0 &&
        chained b (s.start+s.size) ((info.sections[s.link]?).elim 0 (·.size)) s.info s.start
      else if s.kind == 0x6ffffffe then strings s.link && evenNeeds b s.info s.start
      else true

/-- What LLD mode asks of the names in a library, which no linker writes otherwise. Its own name is not empty: Bald as LLD keeps an empty one, and the reference
takes the name of the file instead. And each version that a symbol asks for is in the table of needed versions: for an index that is left out there, LLD and Bald
in its mode ask for an empty version. -/
def wellNamed (b : ByteArray) : Bool := match (Machine.format .x86).readInfo 3 62 b 11 with
  | .error _ => false
  | .ok info =>
    let number := Relr.Elf.number b
    let find := fun (kind : Nat) => info.sections.toList.find? (·.kind == kind)
    ((find 6).all fun d => (info.sections[d.link]?).all fun s => (SharedFile.tags .x86 b d).all fun t =>
      t.1 != 14 || t.2 < s.size && Relr.Elf.bytes b (s.start+t.2) != 0) &&
    (find 0x6fffffff).all fun v => (List.range info.symbols.size).all fun i =>
      let index := number (v.start+2*i) 2 % 0x8000
      info.symbols[i]!.sect != 0 || index ≤ 1 || (find 0x6ffffffe).any fun n => (asked b (n.start+n.size) n.info n.start).contains index

/-- The records of one library in `.gnu.version_r`, `count` of them from `q` on: each is in the section, names a string, and leads to a later one unless it is the last. -/
def wholeAsks (b : ByteArray) (stop names : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | count+1, q =>
    let number := Relr.Elf.number b
    let next := number (q+12) 4
    q+16 ≤ stop && number (q+8) 4 < names && (count == 0 || 16 ≤ next && wholeAsks b stop names count (q+next))

/-- The same for all libraries. -/
def wholeNeeds (b : ByteArray) (stop names : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | count+1, p =>
    let number := Relr.Elf.number b
    let asks := number (p+2) 2
    let next := number (p+12) 4
    p+16 ≤ stop && number p 2 == 1 && number (p+4) 4 < names &&
      (asks == 0 || 16 ≤ number (p+8) 4 && wholeAsks b stop names asks (p+number (p+8) 4)) &&
      (count == 0 || 16 ≤ next && wholeNeeds b stop names count (p+next))

/-- What LLD checks beyond `tidy`, and Bald in its mode: all symbols after the first global one are global, and there is a local one before. No definition is
local by its version. The version indexes belong to a table of dynamic symbols, and the needed versions have as many records as they say, one behind the other. -/
def strict (b : ByteArray) : Bool := match (Machine.format .x86).readInfo 3 62 b 11 with
  | .error _ => false
  | .ok info =>
    info.sections.toList.all fun s =>
      if s.kind == 11 then s.info != 0 && (List.range info.symbols.size).all fun i => i < s.info || info.symbols[i]!.binding != 0
      else if s.kind == 0x6fffffff then (info.sections[s.link]?).any (·.kind == 11) && (List.range info.symbols.size).all fun i =>
        let x := info.symbols[i]!
        x.binding == 0 || x.sect == 0 || x.other%4 == 1 || x.other%4 == 2 || Relr.Elf.number b (s.start+2*i) 2 % 0x8000 != 0
      else if s.kind == 0x6ffffffe then wholeNeeds b (s.start+s.size) ((info.sections[s.link]?).elim 0 (·.size)) s.info s.start
      else true

/-- What a later stage relies on, with a name for each part. -/
def Library.parts (l : Library) (f : SharedFile) : List (String × Bool) :=
  let own := firsts f
  let known := HashMap.ofList l.definitions
  let asks := (f.symbols.toList.filter (!·.defined)).map fun s => (s.wanted,s.binding == 2)
  [("own name",l.soname == f.soname),
   ("needed libraries",l.needed == f.needed.filter (· != "")),
   ("folders",l.folders == (f.runpath.map pathParts).getD []),
   ("definitions",l.definitions.all fun (n,d) => d.marker n || (own[n]?).any (d.is f)),
   ("missing definitions",own.toList.all fun (n,_) => known.contains n),
   ("names",known.size == l.definitions.length),
   ("requests",l.requests.all asks.contains && asks.all l.requests.contains)]

/-- Both read the same from the library. -/
def Library.Reads (l : Library) (f : SharedFile) : Prop := ∀ c ∈ l.parts f, c.2 = true

/-- The name comes from a command or a file: each letter stands for a byte, and there are fewer than 2^32 of them. A file system knows no others. -/
def Spelt (name : String) : Prop := name.length < 2^32 ∧ ∀ c ∈ name.toList, c.toNat < 256

/-- What stream 121 proves about the function that reads a library: its path, the name to record if it has none of its own, and its
bytes. `tables` asks that the library's own hash table finds its definitions, as the loader relies on it, too. -/
structure LibraryClaim (read : String → String → ByteArray → Option Library) (tables : ByteArray → Prop) : Prop where
  sound : ∀ path name b f l, SharedFile.read path name b = .ok f → f.machine = .x86 → intact b f = true → tables b →
    read path name b = some l → l.Reads f
  complete : ∀ path name b f, Spelt path → Spelt name → SharedFile.read path name b = .ok f → f.machine = .x86 → tidy b = true →
    (read path name b).isSome

/-- The same for Bald in one of its modes. As LLD, it asks more of a file. -/
structure LibraryClaimIn (lld : Bool) (read : String → String → ByteArray → Option Library) (tables : ByteArray → Prop) : Prop where
  sound : ∀ path name b f l, SharedFile.read path name b = .ok f → f.machine = .x86 → intact b f = true → (lld = true → wellNamed b = true) → tables b →
    read path name b = some l → l.Reads f
  complete : ∀ path name b f, Spelt path → Spelt name → SharedFile.read path name b = .ok f → f.machine = .x86 → tidy b = true → (lld = true → strict b = true) →
    (read path name b).isSome

theorem libraryClaim_gnu {read : String → String → ByteArray → Option Library} {tables : ByteArray → Prop} :
    LibraryClaimIn false read tables ↔ LibraryClaim read tables :=
  ⟨fun c => ⟨fun p n b f l r x i t => c.sound p n b f l r x i nofun t,fun p n b f hp hn r x t => c.complete p n b f hp hn r x t nofun⟩,
    fun c => ⟨fun p n b f l r x i _ t => c.sound p n b f l r x i t,fun p n b f hp hn r x t _ => c.complete p n b f hp hn r x t⟩⟩

end SystemLink.Stages
