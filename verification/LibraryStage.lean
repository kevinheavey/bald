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

/-- What linkers write into every library, and Bald and the reference rely on in different ways. Each symbol has a name, a kind and a
visibility that a library can show, and a section that contains it and has the access of its segment. A defined one is not local to the library by its version, and no
two have the same name and version. Nothing is claimed about a library that breaks this. -/
def intact (b : ByteArray) (f : SharedFile) : Bool := match (Machine.format .x86).readInfo 3 62 b 11 with
  | .error _ => false
  | .ok info =>
    let versions := info.sections.toList.find? (·.kind == 0x6fffffff)
    let names := f.symbols.toList.flatMap answers
    (HashSet.ofList names).size == names.length &&
    -- Local symbols come first, and the table says how many there are.
    (info.sections.toList.all fun h => h.kind != 11 || (List.range info.symbols.size).all fun i => h.info ≤ i || info.symbols[i]!.binding == 0) &&
    (List.range info.symbols.size).tail.all fun i =>
      let s := info.symbols[i]!
      s.binding == 0 || !s.name.isEmpty && [0,1,2,5,6,10].contains s.kind && [0,3].contains (s.other%4) &&
        (s.sect == 0 || (versions.all fun v => Relr.Elf.number b (v.start+2*i) 2 % 0x8000 != 0) &&
          (s.sect == 0xfff1 || s.kind == 6 || (info.sections[s.sect]?).any fun h =>
            let start := Relr.Elf.number b (Relr.Elf.number b 40 8+64*s.sect+16) 8
            start ≤ s.value && s.value ≤ start+h.size && (h.flags &&& 1 != 0 || f.readonly.any fun (a,z) => a ≤ s.value && s.value < z)))

/-- Each record of a chain of version definitions is complete and leads to the next. -/
private def chained (b : ByteArray) (stop names : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel+1, p =>
    let number := Relr.Elf.number b
    let next := number (p+16) 4
    p+20 ≤ stop && number p 2 == 1 && number (p+4) 2 < 0x8000 && number (p+6) 2 != 0 && 20 ≤ number (p+12) 4 && p+number (p+12) 4+8 ≤ stop &&
      number (p+12) 4 % 4 == 0 && number (p+number (p+12) 4) 4 < names &&
      (next == 0 || (p+next) % 4 == 0 && chained b stop names fuel (p+next))

/-- The tables have the form that the ELF specification gives them. Bald checks more of it than the reference, which only
fails if it cannot read what it needs. -/
def tidy (b : ByteArray) : Bool := match (Machine.format .x86).readInfo 3 62 b 11 with
  | .error _ => false
  | .ok info =>
    let strings := fun (link : Nat) => (info.sections[link]?).any fun s => s.kind == 3 && s.start+s.size ≤ b.size &&
      (s.size == 0 || Relr.Elf.bytes b s.start == 0 && Relr.Elf.bytes b (s.start+s.size-1) == 0)
    let needs := info.sections.toList.find? (·.kind == 0x6ffffffe)
    info.sections.toList.all fun s =>
      let whole := fun (n : Nat) => s.stride == n && s.size % n == 0 && s.start+s.size ≤ b.size
      if s.kind == 11 then whole 24 && s.start % 8 == 0 && s.info ≤ s.size/24 && strings s.link
      else if s.kind == 6 then whole 16 && s.start % 8 == 0 && strings s.link
      else if s.kind == 0x6fffffff then whole 2 && s.start % 2 == 0 && (needs.isSome || (List.range info.symbols.size).all fun i =>
        info.symbols[i]!.sect != 0 || Relr.Elf.number b (s.start+2*i) 2 % 0x8000 ≤ 1)
      else if s.kind == 0x6ffffffd then s.start+s.size ≤ b.size && strings s.link && s.start % 4 == 0 &&
        chained b (s.start+s.size) ((info.sections[s.link]?).elim 0 (·.size)) (s.size+1) s.start
      else true

/-- What a later stage relies on, with a name for each part. -/
def Library.parts (l : Library) (f : SharedFile) : List (String × Bool) :=
  let own := firsts f
  let known := HashMap.ofList l.definitions
  let asks := (f.symbols.toList.filter (!·.defined)).map fun s => (s.wanted,s.binding == 2)
  [("own name",l.soname == f.soname),
   ("needed libraries",l.needed == f.needed.filter (· != "")),
   ("folders",l.folders == (f.runpath.map fun p => p.splitOn ":").getD []),
   ("definitions",l.definitions.all fun (n,d) => d.marker n || (own[n]?).any (d.is f)),
   ("missing definitions",own.toList.all fun (n,_) => known.contains n),
   ("names",known.size == l.definitions.length),
   ("requests",l.requests.all asks.contains && asks.all l.requests.contains)]

/-- Both read the same from the library. -/
def Library.Reads (l : Library) (f : SharedFile) : Prop := ∀ c ∈ l.parts f, c.2 = true

/-- What stream 121 proves about the function that reads a library: its path, the name to record if it has none of its own, and its
bytes. `tables` asks that the library's own hash table finds its definitions, as the loader relies on it, too. -/
structure LibraryClaim (read : String → String → ByteArray → Option Library) (tables : ByteArray → Prop) : Prop where
  sound : ∀ path name b f l, SharedFile.read path name b = .ok f → f.machine = .x86 → intact b f = true → tables b →
    read path name b = some l → l.Reads f
  complete : ∀ path name b f, SharedFile.read path name b = .ok f → f.machine = .x86 → tidy b = true → (read path name b).isSome

end SystemLink.Stages
