import LinkReferenceBroken

/-! With --gc-sections GNU ld keeps some sections that the reference drops,
and Bald follows GNU ld. If such a section needs a name that nobody defines,
the reference still links the program and the others refuse it. -/
namespace LinkReference.Spared
open LinkObjects LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects

/-- Names under KEEP in GNU ld's own script, also with a suffix. Bald
also keeps a table of patchable functions that names no function. -/
def keepName (n : List Nat) : Bool :=
  [".init",".fini",".jcr",".ctors",".dtors",".init_array",".fini_array",".preinit_array","__patchable_function_entries"].any
    fun k => n == LinkReserved.ascii k || (LinkReserved.ascii k ++ [46]).isPrefixOf n

/-- A symbol that a relocation of an unloaded section uses, if GNU ld keeps
the section by itself: a note outside any group, or one with SHF_GNU_RETAIN. -/
inductive Noted (files : List ByteArray) (i : Input) : Nat → Objects.Symbol → Prop
  | intro {slot b f sec p sym} : files[slot]? = some b → some slot ∈ (select i).map Object.fileSlot →
      readInfoAs 8 1 b = .ok f → sec ∈ f.sections.toList → sec.flags &&& 2 = 0 →
      (sec.kind = 7 ∧ sec.flags &&& 0x200 = 0 ∨ sec.flags &&& 0x200000 ≠ 0) →
      p ∈ rowOffsets f sec → f.symbols[number b (p+12) 4]? = some sym → Noted files i slot sym

/-- A bound such as __start_x stands for every section x. -/
def bounds (ps : List Part) (n : List Nat) (id : Nat) : Prop :=
  ∃ q ∈ ps, q.block.id = id ∧ ∃ stop, n = SectionBounds.spelling q.name stop

inductive Root (files : List ByteArray) (i : Input) (ps : List Part) : Nat → Prop
  | here {slot sym} : Noted files i slot sym → sym.binding = 0 → Root files i ps (sym.sect + LinkIndex.stride * slot)
  | global {slot sym d} : Noted files i slot sym → sym.binding ≠ 0 → oracle i (key sym.name) = some d →
      Root files i ps d.sectionId
  | bound {slot sym id} : Noted files i slot sym → bounds ps sym.name id → Root files i ps id
  | startup {n d} : n ∈ ["_init","_fini"].map LinkReserved.ascii → oracle i (key n) = some d → Root files i ps d.sectionId
  | named {p} : p ∈ ps → keepName p.name = true → Root files i ps p.block.id

/-- The second section stays if the first does. This also follows
sections of groups that lost, as GNU ld's relocations do. -/
inductive Next (i : Input) (ps : List Part) : Nat → Nat → Prop
  | use {p a d} : p ∈ ps → p.block.unwind = false → a ∈ p.block.sites → a.key.bind (oracle i) = some d →
      Next i ps p.block.id d.sectionId
  | marker {p m d} : p ∈ ps → m ∈ p.block.markers → oracle i m.key = some d → Next i ps p.block.id d.sectionId
  | bound {p n id} : p ∈ ps → (some (key n) ∈ p.block.sites.map Site.key ∨ key n ∈ p.block.markers.map Ref.key) →
      bounds ps n id → Next i ps p.block.id id
  | group {p g id} : p ∈ ps → g ∈ p.block.object.sectionGroups → p.block.id ∈ g.sections → id ∈ g.sections →
      Next i ps p.block.id id
  | ordered {p id} : p ∈ ps → p.block.linkOrder = some id → Next i ps id p.block.id
  /-- GNU ld follows the original relocations. The reference first gives TLS accesses their short form, which names fewer symbols
  (`LinkReference.Edited.threaded`). -/
  | called {p n d} : p ∈ ps → p.flags &&& 4 ≠ 0 → (LinkReserved.ascii "__tls_get_addr").isPrefixOf n = true → oracle i (key n) = some d →
      Next i ps p.block.id d.sectionId
  | variable {p q} : p ∈ ps → p.flags &&& 4 ≠ 0 → q ∈ ps → q.flags &&& 0x400 ≠ 0 → Next i ps p.block.id q.block.id

/-- What GNU ld keeps when the reference keeps the sections `live`. -/
inductive Keeps (files : List ByteArray) (i : Input) (ps : List Part) (live : List Part) : Nat → Prop
  | live {p} : p ∈ live → Keeps files i ps live p.block.id
  | root {id} : Root files i ps id → Keeps files i ps live id
  | next {a b} : Keeps files i ps live a → Next i ps a b → Keeps files i ps live b

/-- A section that only GNU ld keeps has a field without a target. -/
def Strands (mode : ReadMode) (r : Request) : Prop :=
  r.gc = true ∧ ∃ opt i ps ms start p a k, Broken.Reads mode r opt i ps ∧
    archiveGroup r.regular.length r.archives mode = .ok ms ∧ (winners i).find (key opt.start.bytes) = some start ∧
    let live := keptBy (Broken.rooted r.gc opt i ps start) (winners i).find Part.block ps
    p ∈ ps ∧ p ∉ live ∧ p.block.unwind = false ∧ Keeps (r.regular ++ ms) i ps live p.block.id ∧
      a ∈ p.block.sites ∧ a.key = some k ∧ a.weakUndef = false ∧
      ∀ d, oracle i k = some d → d.sectionId ∈ discarded i

end LinkReference.Spared
