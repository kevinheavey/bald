import SystemLinkAudit
import SystemLinkHash

/-! What the stage that writes the dynamic tables owes to the later ones: the symbols and strings for the loader, hash tables,
symbol versions and the dynamic section. `Wanted` is what the earlier stages decided. `Says` compares it with what a loader reads
from the finished tables. It is computed, so [the test](tables_stage.py) runs it on files that Bald links. -/
namespace SystemLink.Stages
open Std Relr Relr.Elf

/-- A definition that other files can find in this one. -/
structure Offer where
  name : List Nat
  /-- Its version, empty for the spelling `name@`, and whether only a reference that names the version can use it. -/
  tag : Option (List Nat × Bool)
  binding : Nat
  visibility : Nat
  kind : Nat
  size : Nat
  /-- An indirect function can have the size of its PLT entry, which is no part of the program. -/
  loose : Bool
  /-- The address, or the offset in the thread-local block. -/
  value : Nat
  /-- The value depends on where the loader puts the file. Then the symbol must not count as absolute. -/
  moves : Bool
  /-- The value stays as it is, although the loader moves the file. Then the symbol has to count as absolute. -/
  fixed : Bool
  deriving Inhabited, Repr, DecidableEq

/-- A library's variable that the loader copies into this file, under one of its names. -/
structure Copied where
  name : List Nat
  /-- The library and its version of the name. -/
  version : Option (List Nat × List Nat)
  /-- The library gives the name only to those that ask for this version. -/
  hidden : Bool
  kind : Nat
  size : Nat
  value : Nat
  deriving Inhabited, Repr, DecidableEq

/-- A name that a relocation of this file asks the loader for. -/
structure Asked where
  name : List Nat
  version : Option (List Nat × List Nat)
  /-- The file can do without it. -/
  optional : Bool
  /-- The PLT entry that is the address of a function for all files, or 0. -/
  value : Nat
  /-- The library gives the name only to those that ask for this version. -/
  hidden : Bool
  deriving Inhabited, Repr, DecidableEq

/-- What the earlier stages decided. -/
structure Wanted where
  /-- Names, versions and visibility come from the selection, and values from the layout. -/
  offers : List Offer
  /-- These come from the slots, with addresses from the layout. -/
  copies : List Copied
  requests : List Asked
  /-- Names of symbols in sections that no loader maps. Some linkers show them, and nobody can use them. -/
  others : List (List Nat)
  /-- The versions that this file defines. -/
  versions : List (List Nat)
  /-- Versions of libraries that the file needs although no symbol has them, such as that of a loader for packed relocations. -/
  features : List (List Nat × List Nat)
  /-- The libraries to load, in this order. -/
  needed : List (List Nat)
  soname : Option (List Nat)
  /-- Where to look for libraries, and whether LD_LIBRARY_PATH comes first (DT_RUNPATH). -/
  paths : Option (List Nat × Bool)
  /-- Other tags that name something, such as DT_FILTER. -/
  texts : List (Nat × List Nat)
  shared : Bool
  pie : Bool
  /-- Bind all functions before the program starts. -/
  now : Bool
  origin : Bool
  /-- The file looks for all names in itself first. -/
  symbolic : Bool
  /-- The bits of DT_FLAGS_1 that the command asks for. -/
  flags1 : Nat
  /-- The loader keeps one copy of the file for all namespaces (`-z unique`). -/
  lone : Bool
  /-- Tags with the places and sizes of what other stages write: relocations, constructors, startup functions and the GOT. -/
  settings : List (Nat × Nat)
  /-- So many relocations at the start of the table only add the load address. -/
  relative : Nat
  deriving Inhabited, Repr

/-- The symbol for each entry of the lists in `Wanted`. Later stages use these numbers in relocations. -/
structure Rows where
  offers : List Nat
  copies : List Nat
  requests : List Nat
  /-- How many symbols there are. -/
  count : Nat
  deriving Inhabited, Repr

/-- The dynamic tables in a file, as the loader reads them. -/
structure LoadedTables where
  bytes : ByteArray
  view : View

/-- Read the tables that the dynamic section `s` of an x86-64 file leads to. -/
def LoadedTables.read (b : ByteArray) (segments : List Mapping.Segment) (s : Mapping.Segment) : Result LoadedTables := do
  let tags ← View.directory .x86 b s
  let (versions,optional,own) ← View.names (Machine.read .x86) b segments tags
  return ⟨b,{machine := .x86, kind := 0, start := 0, segments, access := [], physical := [], tags, interp := none, entries := [], sites := {},
              versions, optional, own}⟩

/-- The addresses of exactly `n` records, each of which has the distance to the next one at `link`. The last one has 0 there, where a loader stops. -/
def chain (number : Nat → Nat → Option Nat) (link : Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => none
  | 1, a => if number (a+link) 4 == some 0 then some [a] else none
  | n+2, a => do
    let step ← number (a+link) 4
    guard (step != 0)
    return a :: (← chain number link (n+1) (a+step))

namespace LoadedTables
variable (t : LoadedTables)

def tag (n : Nat) : Option Nat := t.view.tags.lookup n

/-- The strings of a tag that can repeat. -/
def strings (n : Nat) : List (Option (List Nat)) := (t.view.tags.filter (·.1 == n)).map fun s => t.view.string t.bytes s.2

def symbol (i : Nat) : Option View.Symbol := t.view.symbol t.bytes i

/-- The type and binding, the visibility and the size. -/
def attributes (i : Nat) : Option (Nat × Nat × Nat) := t.view.attributes t.bytes i

/-- The number of the section with the symbol. Zero is for names that others define, and 0xfff1 for absolute ones. -/
def section_ (i : Nat) : Option Nat := do
  return Elf.number t.bytes (← t.view.offset t.bytes ((← t.tag 6)+24*i+6) 2) 2

/-- The version number of the symbol, if the file has any. One is for definitions without a version. -/
def index (i : Nat) : Option (Option Nat) := match t.tag 0x6ffffff0 with
  | none => some none
  | some a => (t.view.offset t.bytes (a+2*i) 2).map fun p => some (Elf.number t.bytes p 2)

/-- The symbol gives others this definition. -/
def offers (o : Offer) (i : Nat) : Bool := i != 0 && match t.symbol i, t.attributes i, t.section_ i, t.index i with
  | some s, some (info,other,size), some place, some index =>
    -- Without a table of versions, nothing can say that `name@` is hidden.
    let tag := o.tag.filter fun v => !(v.1.isEmpty && index.isNone)
    s.name == o.name && s.defined && s.tag == tag && s.version.isNone && (tag.isSome || index.all (· == 1)) &&
      info/16 == o.binding && info%16 == o.kind && other % 4 == o.visibility && (size == o.size || o.loose && size == 0) && s.value == o.value &&
      -- The loader adds the load address to all but absolute and thread-local symbols.
      (o.kind == 6 || (!o.moves || place != 0xfff1) && (!o.fixed || place == 0xfff1))
  | _, _, _, _ => false

/-- The number at an address, of `n` bytes. -/
def number (a n : Nat) : Option Nat := (t.view.offset t.bytes a n).map fun p => Elf.number t.bytes p n

/-- glibc finds the symbol when it looks for the name. It passes over local and hidden symbols, kinds that it doesn't know and, if nobody names a version,
those whose version has a mark. -/
def visible (i : Nat) (hidden : Bool) : Bool :=
  ((t.attributes i).any fun (info,other,_) => [1,2,10].contains (info/16) && [0,3].contains (other%4) && [0,1,2,5].contains (info%16)) &&
  (t.tag 0x6ffffff0).all fun a => (t.number (a+2*i) 2).any fun v => hidden || v < 0x8000

/-- The symbol names a copied variable at its new place. -/
def copies (o : Copied) (i : Nat) : Bool := i != 0 && t.visible i o.hidden && match t.symbol i, t.attributes i, t.index i with
  | some s, some (info,_,size), some index => s.name == o.name && s.defined && s.version == o.version && s.tag.isNone &&
      (o.version.isSome || index.all (· == 1)) && info % 16 == o.kind && size == o.size && s.value == o.value
  | _, _, _ => false

/-- The symbol asks for this name. It is optional exactly if the file can do without it. A loader takes a local or hidden symbol itself, and doesn't look for the name. -/
def asks (o : Asked) (i : Nat) : Bool := i != 0 && (o.value == 0 || t.visible i o.hidden) && match t.symbol i, t.attributes i with
  | some s, some (info,other,_) => s.name == o.name && !s.defined && s.version == o.version && (info/16 == 2) == o.optional && s.value == o.value &&
      [1,2].contains (info/16) && other % 4 == 0
  | _, _ => false

/-- Names that linkers define without being asked: some limits of the image, one symbol for each version, and those of `others`. -/
def harmless (versions : List (List Nat)) (others : HashSet (List Nat)) (i : Nat) (s : View.Symbol) : Bool :=
  let name := ofLetters s.name
  limits.contains name || (name.startsWith "__start_" || name.startsWith "__stop_") &&
      (t.attributes i).any (fun (info,_,_) => info % 16 == 0) ||
    versions.contains s.name && t.section_ i == some 0xfff1 && s.tag == some (s.name,false) && s.value == 0 && (t.attributes i).any (·.1 == 17) || others.contains s.name

/-- Whether the hash tables lead to exactly the names with a definition or an address here. A function of a library can have its address in this file. -/
def finds (count : Nat) : Bool :=
  let symbols := (List.range count).map t.symbol
  let names := symbols.map fun s => (s.map View.Symbol.name).getD []
  let defined := symbols.zipIdx.filterMap fun (s,i) => if s.any fun y => y.defined || y.value != 0 then some i else none
  match Dynamic.HashIndex.decodeCounted t.bytes t.view.segments t.view.tags count with
  | .ok tables => !tables.isEmpty && tables.all (·.valid names defined)
  | .error _ => false

/-- A loader goes through all records of a table of versions, and through the names in each. The numbers say where a record has the count and the place of its names,
and where records and names have the distances to the next ones. -/
def linked (table count link names first last : Nat) : Bool := match t.tag table, t.tag count with
  | none, none => true
  | some a, some n => (chain t.number link n a).any (·.all fun p => (do chain t.number last (← t.number (p+names) 2) (p+(← t.number (p+first) 4))).isSome)
  | _, _ => false

/-- DT_FLAGS. -/
def flags : Nat := (t.tag 30).getD 0

/-- DT_FLAGS_1. -/
def more : Nat := (t.tag 0x6ffffffb).getD 0

end LoadedTables

/-- Each has one place in the other list. -/
def Paired (p : α → Nat → Bool) (xs : List α) (rows : List Nat) : Bool := xs.length == rows.length && (xs.zip rows).all fun (x,i) => p x i

/-- Tags that say where the loader finds the work of other stages: relocations, constructors, startup functions and the GOT. A missing
one matters as much as a wrong one. -/
def foreign : List Nat := [2,3,7,8,9,12,13,20,23,25,26,27,28,32,33,35,36,37,0x6ffffef6,0x6ffffef7]

/-- Tags that a loader knows besides those up to 37: of the hash table, versions, relocations, flags, and the PLT for x86-64. -/
def ordinary : List Nat := [0x6ffffdf4,0x6ffffef5,0x6ffffef6,0x6ffffef7,0x6ffffff0,0x6ffffff9,0x6ffffffa,0x6ffffffb,0x6ffffffc,0x6ffffffd,0x6ffffffe,0x6fffffff,0x70000000,0x70000001,0x70000003]

/-- What a later stage or the loader relies on, with a name for each part. -/
def Wanted.parts (w : Wanted) (r : Rows) (t : LoadedTables) : List (String × Bool) :=
  let listed := HashSet.ofList (r.offers ++ r.copies)
  let mine := HashSet.ofList r.requests
  let others := HashSet.ofList w.others
  let used := w.features ++ w.copies.filterMap (·.version) ++ w.requests.filterMap (·.version)
  let firm := HashSet.ofList (w.features ++ w.copies.filterMap (·.version) ++ (w.requests.filter (!·.optional)).filterMap (·.version))
  let wants := HashSet.ofList used
  let bit := fun (n k : Nat) => n &&& k == k
  [("exports",Paired t.offers w.offers r.offers),
   ("copied variables",Paired t.copies w.copies r.copies),
   ("requests",Paired t.asks w.requests r.requests),
   -- Nothing else is defined, and only relocations decide what is asked for.
   ("other symbols",(List.range r.count).tail.all fun i => match t.symbol i with
      | some s => if s.defined then listed.contains i || t.harmless w.versions others i s else mine.contains i || s.value == 0
      | none => false),
   ("rows",(r.offers ++ r.copies ++ r.requests).all (· < r.count)),
   ("hash tables",t.tag 11 == some 24 && t.finds r.count),
   -- The loader refuses a program if a library lacks a version, whoever uses it. It also needs the library in its own list.
   ("needed versions",(t.view.versions.all fun (_,v) => wants.contains v && w.needed.contains v.1) &&
      wants.toList.all (fun v => t.view.versions.any (·.2 == v)) &&
      t.view.versions.all fun (i,v) => !(t.view.optional.contains i && firm.contains v)),
   -- A program with another version of the library asks for these, also if they have no symbol.
   ("defined versions",(w.versions.all fun v => t.view.own.any (·.2 == v)) && t.view.own.all fun (_,v) => w.versions.contains v),
   ("strings",match t.tag 5, t.tag 10 with
      | some a, some n => n != 0 && (t.view.offset t.bytes a n).any fun p => Elf.bytes t.bytes (p+n-1) == 0
      | _, _ => false),
   ("needed libraries",t.strings 1 == w.needed.map some),
   ("own name",t.strings 14 == w.soname.toList.map some),
   ("search paths",t.strings 15 == (w.paths.toList.filter (!·.2)).map (some ·.1) && t.strings 29 == (w.paths.toList.filter (·.2)).map (some ·.1)),
   ("other names",w.texts.all fun (n,s) => (t.strings n).contains (some s)),
   ("binding time",t.view.eager == w.now),
   ("search order",!w.shared || ((t.tag 16).isSome || t.flags &&& 2 != 0) == w.symbolic),
   -- Nothing can unload or reopen a program, and its own startup functions always run last.
   -- The bit for `$ORIGIN` is also in the other word. GNU ld leaves DT_FLAGS out with `--disable-new-dtags`.
   ("flags",(!bit t.flags 1 || w.origin) && (((if w.shared then [0x8,0x20,0x40] else []) ++ [0x2,0x4,0x10,0x80,0x100,0x400,0x800,0x1000000]).all fun k =>
      bit t.more k == bit w.flags1 k) && (w.shared || (t.more &&& 0x08000000 != 0) == w.pie)),
   ("places of other tables",(foreign.all fun n => t.tag n == w.settings.lookup n) && [0x6ffffff9,0x6ffffffa].all fun n => (t.tag n).all (· ≤ w.relative)),
   ("known tags",(t.tag 0x6ffffdf4).getD 0 == (if w.lone then 1 else 0) && t.view.tags.all fun (tag,_) => tag ≤ 37 && ![17,18,19].contains tag || w.texts.any (·.1 == tag) || ordinary.contains tag),
   -- The number of each name has a record, and only a name that the file defines can have one of the file's own versions. glibc refuses packed relocations if the file doesn't ask for the version of glibc that knows them.
   ("records of versions",t.linked 0x6ffffffe 0x6fffffff 12 2 8 12 && t.linked 0x6ffffffc 0x6ffffffd 16 6 12 4 &&
      (t.tag 0x6ffffff0).all (fun a => (List.range r.count).all fun row =>
        (t.number (a+2*row) 2).any fun v =>
          let defined := (t.symbol row).any (·.defined)
          v % 0x8000 ≤ 1 || (t.view.versions.lookup (v % 0x8000)).isSome && (v < 0x8000 || defined) || (t.view.own.lookup (v % 0x8000)).isSome && defined) &&
      ((t.tag 36).isNone || !(t.strings 1).contains (some (letters "libc.so.6")) ||
        t.view.versions.any fun (_,library,v) => library == letters "libc.so.6" && v == letters "GLIBC_ABI_DT_RELR") &&
      -- Symbol 0 is the empty one, which has to be local.
      (r.count == 0 || (t.attributes 0).any fun (info,_) => info/16 == 0))]

/-- The tables say what the earlier stages decided. -/
def Wanted.Says (w : Wanted) (r : Rows) (t : LoadedTables) : Prop := ∀ c ∈ w.parts r t, c.2 = true

/-! ## The claim -/

/-- What the earlier stages have to keep to, with a name for each part. No file could say anything else. -/
def Wanted.limits (w : Wanted) : List (String × Bool) :=
  let text := fun (s : List Nat) => s != [] && s.all fun c => 0 < c && c < 256
  let asked := w.features ++ w.copies.filterMap (·.version) ++ w.requests.filterMap (·.version)
  let small := fun (n : Nat) => decide (n < 2^64)
  let names := w.offers.map (·.name) ++ w.copies.map (·.name) ++ w.requests.map (·.name) ++ w.versions ++ w.needed ++ w.soname.toList ++
    w.paths.toList.map (·.1) ++ w.texts.map (·.2) ++ asked.flatMap fun v => [v.1,v.2]
  [("names",names.all text && (names.map (·.length+1)).sum < 2^32),
   ("offers",w.offers.all fun o => o.binding < 16 && o.binding != 0 && o.kind < 16 && o.visibility < 4 && !(o.moves && o.fixed) && small o.size && small o.value &&
      o.tag.all fun v => v.1 == [] || w.versions.contains v.1),
   ("copies",w.copies.all fun o => [0,1,2,5].contains o.kind && small o.size && small o.value),
   ("requests",w.requests.all fun o => small o.value),
   -- A version belongs to a library of the file. Numbers from 0x8000 on would hide a symbol.
   ("versions",asked.all (fun v => w.needed.contains v.1) && w.versions.eraseDups.length == w.versions.length &&
      w.versions.length+asked.eraseDups.length < 0x7ffe),
   -- glibc wants this version with packed relocations.
   ("packed relocations",(w.settings.lookup 36).isNone || !w.needed.contains (letters "libc.so.6") ||
      asked.contains (letters "libc.so.6",letters "GLIBC_ABI_DT_RELR")),
   ("symbols",w.offers.length+w.copies.length+w.requests.length < 2^31),
   ("needed libraries",w.needed.eraseDups.length == w.needed.length),
   ("other names",w.texts.all fun t => [0x7ffffffd,0x7fffffff,0x6ffffefb,0x6ffffefc].contains t.1),
   ("flags",small w.flags1 && (w.now || w.flags1 &&& 1 == 0)),
   ("places of other tables",(w.settings.all fun t => foreign.contains t.1 && small t.2) &&
      (w.settings.map (·.1)).eraseDups.length == w.settings.length &&
      -- What belongs together is there as a whole: relocations, packed ones, those of the PLT, three lists of functions and the code for descriptors.
      ([[7,8,9],[35,36,37],[2,20,23],[32,33],[25,27],[26,28],[0x6ffffef6,0x6ffffef7]].all fun tags =>
        tags.all (w.settings.lookup · |>.isSome) || tags.all (w.settings.lookup · |>.isNone)) &&
      [(9,24),(37,8),(20,7)].all fun (tag,n) => (w.settings.lookup tag).all (· == n))]

/-- Where the layout puts a table: its address, its place in the file and its size. -/
structure Room where
  address : Nat
  offset : Nat
  size : Nat
  deriving Inhabited, Repr, DecidableEq

/-- What the layout needs to know about the tables: how large each is, by the type of its section. -/
structure Arrangement where
  rows : Rows
  sizes : List (Nat × Nat)
  deriving Inhabited, Repr

/-- The dynamic section, by its type. -/
def dynamicSection : Nat := 6

/-- Each table has room in the file, also an empty one, and loads bring it to its address. No two share a byte. Addresses have 64 bits, and no file in memory is larger than half of what they reach.
The writers go byte by byte, so they need no alignment. -/
def Fits (sizes : List (Nat × Nat)) (rooms : List (Nat × Room)) (segments : List Mapping.Segment) (size : Nat) : Bool :=
  decide (size < 2^63) && rooms.all (fun r => decide (r.2.address+r.2.size < 2^64) && decide (r.2.offset+r.2.size ≤ size)) && rooms.map (·.1) == sizes.map (·.1) && ((rooms.zip sizes).all fun (r,s) => r.2.size == s.2) && (rooms.map (·.1)).eraseDups.length == rooms.length &&
    rooms.all (fun r => r.2.size == 0 || Mapping.mapRange segments size r.2.address r.2.size == some r.2.offset) &&
    decide (rooms.Pairwise fun r s => r.2.offset+r.2.size ≤ s.2.offset ∨ s.2.offset+s.2.size ≤ r.2.offset)

/-- The two files have the same bytes in these rooms. -/
def Alike (rooms : List (Nat × Room)) (b c : ByteArray) : Prop :=
  b.size = c.size ∧ ∀ r ∈ rooms, ∀ i < r.2.size, bytes b (r.2.offset+i) = bytes c (r.2.offset+i)

/-- What stream 124 proves about the functions that make the tables. `arrange` numbers the symbols and says how much room each table needs.
`write` fills the rooms of a file. Bald keeps the choices of the earlier stages in records of its own: `Early` is what it knows before there are
addresses, and `Late` is what it knows after that. `describes` says that `Wanted` is about them. -/
structure TablesClaim {Early Late : Type} (describes : Early → Late → Wanted → Prop) (arrange : Early → Option Arrangement)
    (write : Early → Late → List (Nat × Room) → ByteArray → Option ByteArray) : Prop where
  /-- Whatever other writers put elsewhere, the loader finds what was asked for. -/
  sound : ∀ e l w a rooms segments b c d dynamic, describes e l w → (∀ part ∈ w.limits, part.2 = true) → arrange e = some a →
    Fits a.sizes rooms segments b.size = true → write e l rooms b = some c → Alike rooms c d → rooms.lookup dynamicSection = some dynamic →
    ∃ t, LoadedTables.read d segments ⟨2,dynamic.offset,dynamic.address,dynamic.size,dynamic.size⟩ = .ok t ∧ w.Says a.rows t
  /-- The writers touch nothing else. -/
  apart : ∀ e l rooms b c, write e l rooms b = some c → c.size = b.size ∧
    ∀ i, (∀ r ∈ rooms, i < r.2.offset ∨ r.2.offset+r.2.size ≤ i) → bytes c i = bytes b i
  complete : ∀ e l w, describes e l w → (∀ part ∈ w.limits, part.2 = true) → ∃ a, arrange e = some a ∧ (a.sizes.lookup dynamicSection).isSome ∧
    ∀ rooms segments b, Fits a.sizes rooms segments b.size = true → (write e l rooms b).isSome

end SystemLink.Stages
