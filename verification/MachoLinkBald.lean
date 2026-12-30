import MachoLinkStages

/-! How Bald's records are read in the words of the claim about Mach-O links. See clanker-docs/macho-link-claim.md.

Selection, liveness, places and the writers are proved apart. They meet here: `Selected` has what reading and selection decide, and `Assigned` the
addresses that are given out, both in plain types. `Fits` says what they stand for. Each step is proved with these in place of the Rust types, so that
only the reading of the Rust's own tables depends on how they are stored.

Bald keeps objects in a list, and looks the names of global symbols up in tables. A definition (`globals`) or tentative storage (`commons`) counts
before an import (`import_ordinal`), which can have the same name. Aliases of definitions are in the table of definitions, those of the others in
`alias_common_targets` and `import_aliases`. No table has the stubs that pass on a selector (`_objc_msgSend$NAME`),
or the names that `-undefined dynamic_lookup` lets dyld look up in all images (`flat_ok`). -/
namespace MachoLink.Bald
open CoreLink MachoLink.Meaning

/-! ## Selection -/

/-- What a name or a symbol stands for. -/
inductive Sense where
  /-- An address in an object, as its symbols have it. -/
  | place (object address : Nat)
  | number (value : Nat)
  /-- Tentative storage, by the name after aliases. -/
  | common (name : String)
  /-- The Mach header. -/
  | header
  /-- The stub that calls `_objc_msgSend` with a selector. The Lean linker makes an object with these. -/
  | selector (name : String)
  /-- A name of another image. A library goes by its place among those of the command. -/
  | import_ (origin : Origin)
  deriving DecidableEq, Repr, Inhabited

/-- **What reading and selection decide.** -/
structure Selected where
  /-- The place of a file of the link in Bald's list of objects. None for files that the Lean linker makes. -/
  object : Nat → Option Nat
  /-- The claim's number of a symbol, by Bald's object and row. Bald also counts the rows for debuggers, which have no number. -/
  row : Nat → Nat → Option Nat
  /-- What a name means, after aliases. -/
  names : String → Option Sense
  /-- With `-dead_strip`, tentative storage and numbers that nothing kept refers to are taken out of the tables. -/
  dropped : String → Prop

/-- What a `Sense` stands for in a link. -/
def Sense.Is (x : Selected) (l : Link) : Sense → Home → Prop
  | .place o a, h => ∃ f k, x.object f = some o ∧ h = .inside f k a
  | .number v, h => h = .absolute v
  | .common name, h => h = .common name
  | .header, h => h = .header
  | .selector name, h => ∃ f k a, l.job.resolved.made = some f ∧ h = .inside f k a ∧
      ∃ s ∈ (l.files[f]!).symbols.toList, s.name = name ∧ s.location = .inside k ∧ s.value = a
  | .import_ origin, h => ∃ p : Provider, h = .outside p ∧ p.origin = origin

/-- **How that stands for a link.** Reading and selection owe this, and the later steps use it. -/
structure Selected.Fits (x : Selected) (l : Link) : Prop where
  apart : ∀ f g o, x.object f = some o → x.object g = some o → f = g
  /-- Only the linker's own files are missing: selector stubs, and an object for `-alias`. -/
  all : ∀ (f : Nat) (p : ObjectFile), l.files[f]? = some p → x.object f = none → l.job.resolved.made = some f ∨ p.path = "-alias"
  /-- Each symbol has a row, except those that the Lean linker adds for references in `__eh_frame`. They are local and come last. -/
  rows : ∀ (f o : Nat) (p : ObjectFile), x.object f = some o → l.files[f]? = some p → ∃ n ≤ p.symbols.size,
    (∀ i, i < n ↔ ∃ k, x.row o k = some i) ∧ ∀ (i : Nat) (s : Symbol), n ≤ i → p.symbols[i]? = some s → s.external = false
  /-- A name that an object uses means the same in the link. If it has no meaning, a program that needs it is refused. -/
  names : ∀ (f o : Nat) (p : ObjectFile) (i : Nat) (s : Symbol), x.object f = some o → l.files[f]? = some p → p.symbols[i]? = some s →
    s.external = true → l.job.resolved.home (l.job.resolved.referent f i) ≠ .missing → x.dropped s.name ∨
      ∃ h, x.names s.name = some h ∧ h.Is x l (l.job.resolved.home (l.job.resolved.referent f i))

/-! ## Addresses -/

/-- What a cell or a stub is for: a name, or a local symbol by its object and row. -/
inductive Key where
  | name (name : String)
  | own (object row : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- **The addresses that are given out.** All are those of the finished image, without a slide. -/
structure Assigned where
  /-- Where the image has an address of an object, if the function, variable or constant there is kept. A merged one is where the other is. -/
  part : Nat → Nat → Option Nat
  common : String → Option Nat
  /-- Cells for addresses of symbols (`__got`), and for thread-local variables (`__thread_ptrs`). -/
  slot : Key → Option Nat
  thread : Key → Option Nat
  /-- Stubs for functions of other images, and for definitions that dyld may replace. -/
  stub : String → Option Nat
  /-- The place in the image of a library of the command. None if the image doesn't load it. -/
  library : Nat → Option Nat

/-- What a key stands for in a link. -/
def Key.Is (x : Selected) (l : Link) : Key → Referent → Prop
  | .name n, r => r = l.job.resolved.named n
  | .own o k, r => ∃ f i, x.object f = some o ∧ x.row o k = some i ∧ r = .own f i

/-- The alias that a key is for, if any. -/
def Key.via (l : Link) : Key → Option String
  | .name n => l.itself n
  | .own .. => none

/-- **How the places stand for an image.** The layout owes this. Pieces are what the claim cuts the files into, and what `im.at` has of them is where Bald put it.
Bald can keep more, such as strings that nothing uses, or have it in another form (`__eh_frame`, initializers). Pieces without bytes are left out, since they
have no address of their own. -/
structure Assigned.Fits (a : Assigned) (x : Selected) (l : Link) (im : Image) : Prop where
  parts : ∀ i f o b, im.at i = some b → l.pieces.all[i]!.size ≠ 0 → l.pieces.all[i]!.file = some f → x.object f = some o →
    a.part o l.pieces.all[i]!.address = some b
  commons : ∀ name i b, im.at i = some b → l.pieces.commons[name]? = some i → l.pieces.all[i]!.size ≠ 0 → a.common name = some b
  /-- Nothing that is kept refers to a name without a meaning. -/
  used : ∀ (i f k : Nat) (p : ObjectFile) (s : Symbol), (im.at i).isSome = true → l.pieces.all[i]!.file = some f → l.files[f]? = some p →
    (∃ q ∈ l.pieces.all[i]!.fixups.toList, q.target = .symbol k ∨ q.kind.minus = some (.symbol k)) → p.symbols[k]? = some s → ¬ x.dropped s.name

/-- **How cells, stubs and libraries stand for what is in the file.** Who writes them owes this. -/
structure Assigned.Written (a : Assigned) (x : Selected) (l : Link) (s : Seen) (im : Image) : Prop where
  slots : ∀ k r c, a.slot k = some c → k.Is x l r → l.Cell s im r c (k.via l)
  threads : ∀ k r c, a.thread k = some c → k.Is x l r → l.Cell s im r c (k.via l)
  stubs : ∀ n c, a.stub n = some c → l.Leads s im (l.job.resolved.named n) 3 c (l.itself n)
  libraries : ∀ k n, a.library k = some n → ∃ (y : Linked) (d : Dependency), l.job.linked[k]? = some y ∧ s.view.dependencies[n]? = some d ∧
    d.installName = y.library.installName

end MachoLink.Bald
