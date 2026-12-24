import LinkReferenceBroken
import LinkMoved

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
  | intro {slot b} {f : FileInfo} {t s} {n : Nat} {sym} : files[slot]? = some b → some slot ∈ (select i).map Object.fileSlot →
      readInfoAs 8 1 b = .ok f → t ∈ f.sections.toList → t.relocations = true → s ∈ f.sections.toList → t.info = s.index → s.flags &&& 2 = 0 →
      (s.kind = 7 ∧ s.flags &&& 0x200 = 0 ∨ s.flags &&& 0x200000 ≠ 0) →
      n ∈ Edited.symbolsOf b t → n ≠ 0 → f.symbols[n]? = some sym → Noted files i slot sym

/-- The section with this number is `s` of the file `b`, which the linker reads. -/
structure Here (files : List ByteArray) (id : Nat) (b : ByteArray) (f : FileInfo) (s : Objects.Section) : Prop where
  file : ∃ slot, files[slot]? = some b ∧ id = s.index + LinkIndex.stride * slot
  read : readInfoAs 8 1 b = .ok f
  mem : s ∈ f.sections.toList

/-- The sections that a symbol of a file stands for. A bound such as __start_x stands for every section x. -/
inductive Means (files : List ByteArray) (i : Input) (slot : Nat) (sym : Objects.Symbol) : Nat → Prop
  | here : sym.binding = 0 → Means files i slot sym (sym.sect + LinkIndex.stride * slot)
  | global {d} : sym.binding ≠ 0 → oracle i (key sym.name) = some d → Means files i slot sym d.sectionId
  | bound {id b f s x stop} : Here files id b f s → Edited.called b f s = some x →
      Edited.base sym.name = Edited.base (SectionBounds.spelling x stop) → Means files i slot sym id

/-- `words` are the names that the command asks for. -/
inductive Root (files : List ByteArray) (i : Input) (words : List (List Nat)) : Nat → Prop
  | noted {slot sym id} : Noted files i slot sym → Means files i slot sym id → Root files i words id
  | word {w slot b} {f : FileInfo} {n : Nat} {sym id} : w ∈ words ++ ["_init","_fini"].map LinkReserved.ascii → files[slot]? = some b → readInfoAs 8 1 b = .ok f →
      f.symbols[n]? = some sym → sym.binding ≠ 0 → Edited.base sym.name = Edited.base w → Means files i slot sym id → Root files i words id
  | bound {id b f s x stop} : Here files id b f s → Edited.called b f s = some x → SectionBounds.spelling x stop ∈ words → Root files i words id
  | named {id b f s x} : Here files id b f s → Edited.called b f s = some x → keepName x = true → Root files i words id
  | retained {id b f s} : Here files id b f s → (s.flags &&& 0x200000 ≠ 0 ∨ s.kind = 7 ∧ s.flags &&& 0x200 = 0) → Root files i words id

/-- The second section stays if the first does. This is about the sections of the files, so it also follows
sections of groups that lost, as GNU ld's relocations do, and empty sections, which are no part of the program. -/
inductive Next (files : List ByteArray) (i : Input) : Nat → Nat → Prop
  | use {slot b} {f : FileInfo} {t s} {n : Nat} {sym id} : files[slot]? = some b → readInfoAs 8 1 b = .ok f → t ∈ f.sections.toList → t.relocations = true →
      s ∈ f.sections.toList → t.info = s.index → s.flags &&& 2 ≠ 0 → Edited.unwinds b f s = false → n ∈ Edited.symbolsOf b t → n ≠ 0 →
      f.symbols[n]? = some sym → Means files i slot sym id → Next files i (s.index + LinkIndex.stride * slot) id
  /-- GNU ld follows the original relocations. The reference first gives TLS accesses their short form, which names fewer symbols. -/
  | thread {slot b} {f : FileInfo} {s} {n : Nat} {sym id} : files[slot]? = some b → readInfoAs 8 1 b = .ok f → s ∈ f.sections.toList → s.flags &&& 2 ≠ 0 → s.flags &&& 4 ≠ 0 →
      f.symbols[n]? = some sym → Edited.threaded sym = true → Means files i slot sym id → Next files i (s.index + LinkIndex.stride * slot) id
  | group {slot b f t x y} : files[slot]? = some b → readInfoAs 8 1 b = .ok f → t ∈ f.sections.toList → t.kind = 17 → x ∈ Edited.membersOf b t →
      y ∈ Edited.membersOf b t → Next files i (x + LinkIndex.stride * slot) (y + LinkIndex.stride * slot)
  | ordered {slot b f s} : files[slot]? = some b → readInfoAs 8 1 b = .ok f → s ∈ f.sections.toList → s.flags &&& 0x80 ≠ 0 →
      Next files i (s.link + LinkIndex.stride * slot) (s.index + LinkIndex.stride * slot)

/-- What GNU ld keeps when the reference keeps the sections `live`. -/
inductive Keeps (files : List ByteArray) (i : Input) (words : List (List Nat)) (live : List Part) : Nat → Prop
  | live {p} : p ∈ live → Keeps files i words live p.block.id
  | root {id} : Root files i words id → Keeps files i words live id
  | next {a b} : Keeps files i words live a → Next files i a b → Keeps files i words live b

/-- The names that the command asks for: the entry point and the arguments of -u. -/
def words (opt : LinkOptions) : List (List Nat) := opt.start.bytes :: opt.forced.map SymbolName.bytes

/-- A section that only GNU ld keeps has a field without a target. -/
def Strands (mode : ReadMode) (r : Request) : Prop :=
  r.gc = true ∧ ∃ opt i ps ms start p a k, Broken.Reads mode r opt i ps ∧
    archiveGroup r.regular.length r.archives mode = .ok ms ∧ (winners i).find (key opt.start.bytes) = some start ∧
    let live := keptBy (Broken.rooted r.gc opt i ps start) (winners i).find Part.block ps
    p ∈ ps ∧ p ∉ live ∧ p.block.unwind = false ∧ Keeps (r.regular ++ ms) i (words r.options) live p.block.id ∧
      a ∈ p.block.sites ∧ a.key = some k ∧ a.weakUndef = false ∧
      ∀ d, oracle i k = some d → d.sectionId ∈ discarded i

end LinkReference.Spared
