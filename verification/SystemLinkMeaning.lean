import SystemLinkCompareOffset
import SystemLinkAudit
import SystemLinkCompareNear
import LinkTlsForms
import LinkReferenceCfa
import DynHash

/-! What an x86-64 ELF file has to mean, whichever linker made it: a program or shared
object, static or dynamic, that may move or not.

`Selection` is what the command selects: files, definitions, sections and options. It has no
addresses. `Places` holds the choices of the linker. `Means` says that the file is this
program at these places. Everything is read as the loader reads it, starting from the program
headers. All conditions are computed, so the same words are proved about a linker and
tested on files.

Read from the end: `Means` lists the conditions, and each is a short definition above it. -/
namespace SystemLink.Meaning
open Std Relr Relr.Elf
open LinkReference.TlsLower (Form gdForm ldForm subForm ieForm descForm apxForm evexForm loadTP)

/-- A plan of which only the options, the chosen files and the sections count. -/
structure Selection where
  options : Options
  link : Linkage
  atoms : Array Atom
  /-- The files that the command names itself, by their place in the link. Archives supply the others. -/
  named : HashSet Nat := {}
  /-- Memory in which a linker script puts constants beside variables, from the first address to the second. -/
  mixed : List (Nat × Nat) := []

def Selection.plan (p : Selection) : Plan := {options := p.options, link := p.link, atoms := p.atoms}

/-- A section by its file and index. -/
abbrev Section := Nat × Nat

/-! ## Sections that the program does not need

With `--gc-sections` a linker can keep more than it has to. The file is then right if it is the program with these sections, too:
all conditions below are about them as well, so they are complete, and all that they refer to is there. -/

def Selection.sections (p : Selection) : HashSet Section := .ofArray (p.atoms.map fun a => (a.file,a.data.index))

/-- The `x` of each `__start_x` or `__stop_x` that the program uses. It walks over all sections of these names. -/
def Selection.enclosed (p : Selection) : HashSet String :=
  p.atoms.foldl (init := {}) fun all a => a.data.relocs.foldl (init := all) fun all r =>
    let k := p.link.key a.file r.symbol
    match p.link.place k with
    | .layout _ => (Live.Graph.bounds (p.link.name k)).elim all all.insert
    | _ => all

/-- The program would not notice this section of a chosen file, and only `--gc-sections` took it away: it is loaded, its COMDAT group did not lose, nobody
runs or walks it for its name or type, and a section that describes another one is there with that one. -/
def Selection.spare (p : Selection) (known extra : HashSet Section) (names : HashSet String) (s : Section) : Bool :=
  (p.link.source.files[s.1]?).any fun file => (file.sections[s.2]?).any fun d =>
    d.index == s.2 && Live.candidate p.link.source s.1 s.2 && !known.contains s && d.flags &&& 0x80000000 == 0 &&
      !Live.implicit d && !Frames.named d && d.name != ".tm_clone_table" && !names.contains (outputName d.name) &&
      (d.flags &&& 0x80 == 0 || known.contains (s.1,d.link) || extra.contains (s.1,d.link))

/-- A file can have these sections besides the program. -/
def Selection.allows (p : Selection) (extra : List Section) : Bool := extra.isEmpty ||
  let all := HashSet.ofList extra
  let known := p.sections
  let names := p.enclosed
  p.options.gc && all.size == extra.length && extra.all (p.spare known all names)

/-- The program with more sections, and with all unwind records of its files: those for code that is not in the file say nothing. -/
def Selection.grown (p : Selection) (extra : List Section) : Selection :=
  let source := p.link.source
  let atom := fun (s : Section) => {file := s.1, data := source.files[s.1]!.sections[s.2]! : Atom}
  let known := p.sections
  let frames := (List.range source.files.size).flatMap fun f => (List.range source.files[f]!.sections.size).filterMap fun n =>
    if Frames.named source.files[f]!.sections[n]! && Live.candidate source f n && !known.contains (f,n) then some (f,n) else none
  {p with atoms := p.atoms.map (fun a => if Frames.named a.data then atom (a.file,a.data.index) else a) ++ ((frames ++ extra).map atom).toArray}

@[simp] theorem Selection.grown_options (p : Selection) (extra : List Section) : (p.grown extra).options = p.options := rfl

@[simp] theorem Selection.grown_link (p : Selection) (extra : List Section) : (p.grown extra).link = p.link := rfl

/-- What a linker chooses. -/
structure Places where
  /-- The address of each section that the file has. -/
  base : HashMap Section Nat := {}
  /-- The values of names that the linker defines, such as `_end`. -/
  edge : HashMap String Nat := {}
  /-- The dynamic symbol of each name that the file exports. -/
  row : HashMap Key Nat := {}
  /-- How many dynamic symbols there are. -/
  count : Nat := 0
  /-- Where a string or constant is that starts at an offset of a mergeable section, if the section is not in one piece, and the
  PLT entry that is the address of an indirect function in this file. -/
  spot : HashMap (Section × Nat) Nat := {}
  /-- The relocations that a program without a dynamic section applies itself. -/
  startup : Option (Nat × Nat) := none
  deriving Inhabited

/-- A file as its loader reads it. -/
structure File where
  bytes : ByteArray
  view : View
  read : view.Read bytes
  /-- What the loader writes, in order. This only saves time. -/
  spans : Array Compare.Span
  same : spans = view.spans bytes

def File.open (b : ByteArray) (startup : Option (Nat × Nat)) : Result File :=
  match h : View.read b .x86 startup with
  | .ok v => .ok ⟨b,v,(View.read_sound h).1,v.spans b,rfl⟩
  | .error e => .error e

/-- The loader writes none of these bytes. -/
def File.still (f : File) (a n : Nat) : Bool := (f.view.writes f.bytes).all fun w => w.1+w.2 ≤ a || a+n ≤ w.1

private def File.stillNear (f : File) (a n : Nat) : Bool := (Compare.beside f.spans a n).all fun w => w.1+w.2 ≤ a || a+n ≤ w.1

@[csimp] private theorem still_near : @File.still = @File.stillNear := by
  funext f a n
  rw [Bool.eq_iff_iff]
  simp only [File.still,File.stillNear,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · intro all w near
    refine all w ?_
    have mem : w ∈ f.spans := by
      unfold Compare.beside at near
      rw [Array.mem_toList_iff,Array.mem_extract_iff_getElem] at near
      obtain ⟨k,_,rfl⟩ := near
      exact Array.getElem_mem _
    rw [f.same] at mem
    simpa [View.spans] using mem
  · exact fun near => f.read.beside (by rw [← f.same]; exact near)

structure Case where
  program : Selection
  places : Places
  file : File

namespace Case
variable (c : Case)

/-! ## Reading the file -/

def view : View := c.file.view
def bytes : ByteArray := c.file.bytes
def options : Options := c.program.options
def link : Linkage := c.program.link
def plan : Plan := c.program.plan

/-- A shared object can be used by any program. Anything else is one. -/
def shared : Bool := c.options.kind == .shared

/-- The file position of `n` stored bytes at an address. -/
def near (a n : Nat) : Option Nat := c.view.offset c.bytes a n

def number (a n : Nat) : Option Nat := (c.near a n).map fun p => Elf.number c.bytes p n

/-- A number of `width` bytes with a sign. -/
def signed (width n : Nat) : Int := if n < 2^(8*width-1) then n else (n : Int)-2^(8*width)

def displacement (a width : Nat) : Option Int := (c.number a width).map (signed width)

/-- These bytes are at an address. No bytes are at every one, also behind the last byte of a segment. -/
def has (a : Nat) (code : List Nat) : Bool := code.isEmpty ||
  (c.near a code.length).any fun p => (List.range code.length).map (fun i => Elf.bytes c.bytes (p+i)) == code

/-- Some bytes are in the file. -/
theorem has_near {c : Case} {a : Nat} {code : List Nat} (some_ : 0 < code.length) (ok : c.has a code = true) :
    (c.near a code.length).any (fun p => (List.range code.length).map (fun i => Elf.bytes c.bytes (p+i)) == code) = true := by
  cases code with
  | nil => cases some_
  | cons => simpa [has] using ok

/-- The address that four bytes at the end of an instruction lead to. -/
def leads (a : Nat) : Option Nat := (c.displacement a 4).map fun d => (((a+4 : Nat) : Int)+d) % 2^64 |>.toNat

/-- A segment that the program can write has some of these bytes. With a linker script, `mixed` doesn't count. -/
def writable (a n : Nat) : Bool := (c.options.script.isNone || !c.program.mixed.any fun (x,y) => x ≤ a && a+n ≤ y) &&
  c.view.access.any fun (s,f,_) => s.kind == 1 && f &&& 2 != 0 && s.vaddr < a+n && a < s.vaddr+s.memsz

theorem writable_plain (plain : c.options.script = none) (a n : Nat) : c.writable a n =
  c.view.access.any fun (s,f,_) => s.kind == 1 && f &&& 2 != 0 && s.vaddr < a+n && a < s.vaddr+s.memsz := by simp [writable,plain]

/-- A part of bytes that the program cannot write. -/
theorem writable_part {c : Case} {a b n m : Nat} (calm : c.writable a n = false) (lo : a ≤ b) (hi : b+m ≤ a+n) : c.writable b m = false := by
  unfold writable at calm ⊢
  rw [Bool.and_eq_false_iff] at calm ⊢
  rcases calm with mixed | calm
  · left
    simp only [Bool.or_eq_false_iff,Bool.not_eq_false',List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at mixed ⊢
    obtain ⟨script,x,mem,h⟩ := mixed
    exact ⟨script,x,mem,by omega,by omega⟩
  · right
    rw [List.any_eq_false] at calm ⊢
    intro x mem h
    refine calm x mem ?_
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h ⊢
    exact ⟨⟨h.1.1,by omega⟩,by omega⟩

/-- Nothing changes these bytes, and they have at least this access. -/
def constant (a n flags : Nat) : Bool := c.view.allows flags a n && !c.writable a n && c.file.still a n

/-! ## Names -/

def place (k : Key) : Place := c.link.place k
def label (k : Key) : String := c.link.name k

/-- Someone loads the libraries and binds names: a program names its loader, or a program loads this file. -/
def loaded : Bool := c.shared || c.view.interp.isSome

/-- The loader chooses the definition. Without one, a missing name stays missing. -/
def dynamic (k : Key) : Bool := c.plan.dynamic k && (c.place k != .missing || c.loaded)

/-- An indirect function that this file may bind to itself. Its resolver returns the address to use. With an option such as
`-Bsymbolic`, a file can do so in some places and leave the function to the loader in others, as those of GNU ld do. -/
def indirect (k : Key) : Bool := c.plan.kind k == 10 && (!c.dynamic k || !(c.options.symbolic matches .none))

/-- An input section as the inputs have it. A linker can change instructions, but not other contents. -/
def data (i : Nat) : Contribution :=
  let a := c.program.atoms[i]!
  if !a.data.code then a.data else
    let d := c.link.source.files[a.file]!.sections[a.data.index]!
    if d.size == a.data.size && d.name == a.data.name then d else a.data

/-- The place in the image of a place in the inputs. -/
def home (s : Section) (offset : Nat) : Option Nat := (c.places.base[s]?).map (·+offset)

/-- The library and version that has the chosen definition. -/
def version (k : Key) : Option (List Nat × List Nat) :=
  match c.place k with
  | .shared l i =>
    let lib := c.link.source.libraries[l]!
    lib.symbols[i]!.version.map fun v => (letters lib.soname,letters v)
  | _ => none

/-- This dynamic symbol asks for the name, with its library and version. -/
def asks (row : Nat) (k : Key) : Bool := row != 0 && (c.view.symbol c.bytes row).any fun s =>
  s.name == letters (splitVersion (c.label k)).1 && s.version == c.version k

/-- The file looks for names in itself first. Only programs do, and libraries with DT_SYMBOLIC. -/
def first : Bool := !c.shared || (c.view.tags.lookup 16).isSome || (c.view.tags.lookup 30).getD 0 &&& 2 != 0

/-- What the loader finds for this symbol is the chosen definition. If that is one of this file, the
symbol has to define it and nothing can come before it. -/
def finds (k : Key) (row : Nat) : Bool := c.asks row k && (c.dynamic k ||
  (c.view.symbol c.bytes row).any (·.defined) && (c.first || (c.view.attributes c.bytes row).any (·.2.1 % 4 == 3)))

/-! ## Merged constants -/

def mergeable (d : Contribution) : Bool := d.flags &&& 0x10 != 0

/-- The size of the string at `first`, with its end. Its characters have `step` bytes. -/
def stringSize (data : ByteArray) (first step : Nat) : Option Nat := Id.run do
  for i in [0:(data.size-first)/step] do
    if (List.range step).all fun j => data[first+i*step+j]? == some 0 then return some (step*(i+1))
  return none

/-- The string that has character `n` starts at this one. -/
def stringStart (data : ByteArray) (step : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if (List.range step).all fun j => data[n*step+j]? == some 0 then n+1 else stringStart data step n

/-- Where the string or constant around `offset` starts. -/
def entryStart (d : Contribution) (offset : Nat) : Nat :=
  let step := max d.stride 1
  (if d.flags &&& 0x20 == 0 then offset/step else stringStart d.data step (offset/step))*step

/-- Linkers put sections of one name into one output section, which can be written as a whole if one of them can. That one is in the file, is empty,
or is one that the program does not need: a linker can keep those, and the places don't show it. -/
def joined (d : Contribution) : Bool :=
  let known := HashSet.ofArray (c.program.atoms.map fun a => (a.file,a.data.index))
  (List.range c.link.source.files.size).any fun f => c.link.source.files[f]!.sections.any fun s =>
    s.alloc && s.writes && outputName s.name == outputName d.name &&
      (s.size == 0 || c.places.base.contains (f,s.index) || !known.contains (f,s.index))

/-- The image has the string or constant of the input that starts at `first` at address `a`, for good, and aligned like the
section if it is there. -/
def keeps (d : Contribution) (first a : Nat) : Bool := (do
  let step := max d.stride 1
  guard (first % d.align != 0 || a % d.align == 0)
  let size ← if d.flags &&& 0x20 == 0 then some step else stringSize d.data first step
  let p ← c.near a size
  guard (if d.writes then c.view.allows 6 a size && c.file.still a size else c.constant a size 4 || c.joined d && c.view.allows 4 a size && c.file.still a size)
  return (c.bytes.extract p (p+size)).data == (d.data.extract first (first+size)).data).getD false

/-- Address `a` is `offset` in the input. All references to a string or constant lead to the same one. -/
def equal (s : Section) (d : Contribution) (offset a : Nat) : Bool :=
  let first := entryStart d offset
  let start := a-(offset-first)
  offset < d.size && offset-first ≤ a && (c.places.spot[(s,first)]?).or (c.home s first) == some start && c.keeps d first start

/-! ## Calls through the PLT -/

def endbr := [0xf3,0x0f,0x1e,0xfa]
def skip (a : Nat) : Nat := if c.has a endbr then a+4 else a

/-- The word that an indirect jump goes through, perhaps with a prefix. -/
def jump (a : Nat) : Option Nat :=
  let a := if c.has a [0xf2] then a+1 else a
  if c.has a [0xff,0x25] then c.leads (a+2) else none

/-- The first value of a word that the loader fills in at the first call: code that pushes the number of its
relocation and goes to the loader by the second and third word of the GOT. -/
def lazily (site : Nat) : Bool := (do
  let start := c.skip (← c.number site 8)
  guard (c.has start [0x68])
  let index ← c.number (start+1) 4
  let next := if c.has (start+5) [0xf2] then start+6 else start+5
  guard (c.has next [0xe9] && c.constant start (next+5-start) 5)
  let resolver ← c.leads (next+1)
  guard (c.has resolver [0xff,0x35] && c.constant resolver 12 5)
  let table ← c.view.tags.lookup 3
  -- The loader fills in the second and third word, and takes them for the work of another tool if they are not zero.
  guard (c.has (table+8) (List.replicate 16 0) && c.view.segments.any fun s => s.kind == 2 && c.number table 8 == some s.vaddr)
  guard (c.leads (resolver+2) == some (table+8) && c.jump (resolver+6) == some (table+16))
  guard (24*index+24 ≤ (← c.view.tags.lookup 2))
  return (← c.number ((← c.view.tags.lookup 23)+24*index) 8) == site).getD false

/-- The word that a PLT entry jumps through. If the program can see the address, an indirect jump goes there, which a
processor with IBT only allows to ENDBR64. -/
def entry (a : Nat) (seen : Bool) : Option Nat := do
  let start := c.skip a
  guard (c.constant a (start-a+if c.has start [0xf2] then 7 else 6) 5 && (!seen || features c.plan &&& 1 == 0 || c.has a endbr))
  let site ← c.jump start
  let late := (c.view.sites[site]?).any fun e => c.view.machine.request e.code == some .jump
  guard (!late || c.view.eager || c.lazily site)
  return site

/-- After loading, the word holds the address that the loader finds for the name, or the result of the
function's own resolver. -/
def bound (site : Nat) (k : Key) : Bool :=
  match c.view.sites[site]? with
  | none => false
  | some e =>
    if c.indirect k && c.view.machine.request e.code == some .indirect then
      match c.place k with
      | .inside g n off => c.home (g,n) off == some e.addend
      | _ => false
    else match c.view.word c.bytes site with
      | some (.found row 0) => c.finds k row
      | _ => false

/-- The sections of the program that the file has, with their addresses. -/
def present : List (Nat × Nat) := (List.range c.program.atoms.size).filterMap fun i =>
  let a := c.program.atoms[i]!
  (c.places.base[(a.file,a.data.index)]?).map (i,·)

/-- No variable of the program is this word, so nothing changes it later. -/
def foreign (site : Nat) : Bool := c.present.all fun (i,base) =>
  let d := c.data i
  !d.writes || d.zero && d.tls || d.size == 0 || site+8 ≤ base || base+d.size ≤ site

/-- The loader fills this word for the linker's own use. `slots` keeps such words apart from the variables. -/
def slotted (e : SystemLink.Entry) : Bool := [some .jump,some .slot].contains (c.view.machine.request e.code)

/-- The address of a PLT entry for the function. Resolvers and the loader also fill pointers of the program, which are not for the PLT. -/
def calls (a : Nat) (k : Key) (seen : Bool) : Bool := (c.entry a seen).any fun site =>
  c.bound site k && if c.indirect k then c.foreign site else (c.view.sites[site]?).any c.slotted

/-! ## What a reference finds -/

/-- glibc finds this row when it looks for the name. It passes over local and hidden rows and over kinds of symbols that it doesn't know, and it calls the
address of an indirect function. If a file asks for a name without a version, it also passes over a row whose version is marked as `hidden`, so only
a name that is hidden in the library can have the mark. -/
def found (row : Nat) (hidden : Bool) : Bool :=
  ((c.view.attributes c.bytes row).any fun (info,other,_) =>
    [1,2,10].contains (info/16) && [0,3].contains (other%4) && [0,1,2,5].contains (info%16)) &&
  (c.view.tags.lookup 0x6ffffff0).all fun t => (c.number (t+2*row) 2).any fun v => hidden || v < 0x8000

/-- The file tells other modules that the name has this address, so that all agree. -/
def publishes (k : Key) (a : Nat) : Bool :=
  let hidden := match c.place k with
    | .shared l i => c.link.source.libraries[l]!.symbols[i]!.hidden
    | _ => true
  (c.places.row[k]?).any fun row => c.asks row k && c.found row hidden &&
    (c.view.symbol c.bytes row).any fun s => s.value == a && a != 0

/-- The loader copies the library's variable to this address, all of it, and the program can write what the
library can write. A variable that takes the place of the program's tentative storage only after section collection has room for that storage, too
(`Fate.lend`). It can keep the size of the storage, and then the loader copies no more than that. -/
def copied (l i a : Nat) : Bool :=
  let lib := c.link.source.libraries[l]!
  let s := lib.symbols[i]!
  let (room,least) := c.link.source.replaces l s.value
  (c.view.sites[a]?).any fun e => c.view.machine.request e.code == some .copy &&
    let size := c.view.written c.bytes e
    (c.view.symbol c.bytes e.row).any fun y => y.value == a && c.view.allows 6 a size && a % (if room == 0 then s.align else least) == 0 && room ≤ size &&
      -- It can ask by another name of the variable.
      (lib.symbols.any fun t => t.defined && t.value == s.value && letters t.name == y.name && (t.size == size || room != 0 && room == size) && c.found e.row t.hidden &&
        y.version == t.version.map fun v => (letters lib.soname,letters v)) &&
      -- The loader finds an earlier library for some of its names.
      lib.symbols.all fun t => !t.defined || t.value != s.value || t.kind > 1 || t.size ≤ size || room != 0 && room == size || c.link.source.shadowed l t

/-- `a` is where the symbol is, seen from this file. `addend` only says which entry of a merged section the
reference means, and `seen` whether the program gets the address or only calls it. -/
def stands (k : Key) (a : Nat) (addend : Int) (seen : Bool) : Bool :=
  match c.place k with
  | .inside g n off =>
    let d := c.link.source.files[g]!.sections[n]!
    if c.dynamic k then false else
    -- All that compare its address have to get the same one.
    if c.indirect k then c.calls a k seen && (!seen || c.places.spot[((g,n),off)]? == some a) else
    if mergeable d then
      -- A named constant is the one at the symbol. Only for a section does the addend choose.
      let addend := if c.plan.kind k == 3 then max 0 addend else 0
      let (offset,a) := ((off+addend).toNat,(((a : Int)+addend) % 2^64).toNat)
      -- A loop over a constant can also refer to its end.
      c.equal (g,n) d offset a || offset == d.size && 0 < offset && 0 < a && c.equal (g,n) d (offset-1) (a-1)
    else c.home (g,n) off == some a
  | .shared l i => if c.plan.function k then c.publishes k a && c.calls a k seen else c.copied l i a
  | .absolute n => a == n
  -- An optional name that is missing is a null pointer. If the loader can still find it, it can have a PLT entry.
  | .missing => a == 0 || c.dynamic k && c.publishes k a && c.calls a k seen
  | .layout _ => c.places.edge[c.label k]? == some a

/-- The address stays the same wherever the loader puts this file: a missing optional name, or a number. -/
def immobile (k : Key) : Bool := c.view.kind != 2 && match c.place k with
  | .missing | .absolute _ | .layout false => true
  | _ => false

/-- A program can settle that nothing defines an optional name, and store a null pointer. Then it does not ask the loader for the name elsewhere, either. -/
def absent (k : Key) : Bool := !c.shared && c.view.entries.all fun e => !c.asks e.row k

/-- After loading, the word at `site` is the address of the symbol plus the addend. -/
def points (site : Nat) (k : Key) (addend : Int) : Bool :=
  let less := fun (n : Nat) => (((n : Int)-addend) % 2^64).toNat
  match c.view.word c.bytes site with
  -- For an entry of the PLT, glibc passes over the address that a program gives to a library's function, so the library would see another one.
  | some (.found row a) => a == (addend % 2^64).toNat && c.finds k row && (c.view.sites[site]?).all (c.view.machine.request ·.code != some .jump)
  | some (.moved n) => !c.immobile k && match c.place k with
    | .missing | .absolute _ => false
    | _ => c.stands k (less n) addend true
  | some (.fixed n) => c.file.still site 8 && c.stands k (less n) addend true && match c.place k with
    | .missing => less n == 0 && (!c.dynamic k || c.absent k)
    | .absolute _ => true
    | .layout _ => c.view.kind == 2 || c.immobile k && less n == 0
    | _ => c.view.kind == 2
  | _ => addend == 0 && c.indirect k && c.bound site k && match c.place k with
    | .inside g n off => !c.places.spot.contains ((g,n),off)
    | _ => false

/-- Code that goes to `a` runs the function, itself or through the PLT. -/
def reaches (k : Key) (a : Nat) (addend : Int := 0) : Bool :=
  if c.dynamic k then c.calls a k false || match c.place k with
      -- Code can also go to a variable of a library, which is where the loader copies it.
      | .shared l i => addend == 0 && !c.plan.function k && c.copied l i a
      -- If the file never asks for an optional name, it is missing even if a library has it, and nothing calls it.
      | .missing => a == 0 && !c.view.entries.any (c.asks ·.row k)
      | _ => false
  else match c.place k with
    -- The program has to test an optional function before it calls it.
    | .missing => true
    | _ => !c.immobile k && c.stands k a addend false

/-- A call through this word runs an indirect function of this file, itself or through the PLT. A call doesn't see the address, so unlike `points` this
doesn't ask that all words for the function hold the same one. -/
def runs (site : Nat) (k : Key) : Bool := c.indirect k && match c.view.word c.bytes site with
  | some (.moved a) => c.calls a k false
  | some (.fixed a) => c.view.kind == 2 && c.file.still site 8 && c.calls a k false
  | _ => c.bound site k

/-! ## Relocations

Each says which bytes of the section the linker can change, as an offset and a size, if what is
there now does what the relocation asks for. -/

abbrev Change := Nat × Nat

/-- The start of the GOT, from which some code counts. Every field that finds it agrees with this. -/
def table : Option Nat := (c.places.edge["_GLOBAL_OFFSET_TABLE_"]?).or (c.view.tags.lookup 3)

/-- A field with an address or a distance. -/
def field (base file : Nat) (d : Contribution) (r : Reloc) (rule : Rule) : Option Change := do
  let a := base+r.offset
  let k := c.link.key file r.symbol
  let own : Change := (r.offset,rule.width)
  let raw ← c.number a rule.width
  let there := signed rule.width raw
  -- What a distance from the field leads to, less the addend.
  let target := (((a : Int)+there-r.addend) % 2^64).toNat
  let when := fun (ok : Bool) (change : Change) => if ok then some change else none
  let quiet := c.file.still a rule.width
  match rule.value with
  | .address =>
    if rule.width == 8 then return ← when (c.points a k r.addend) own
    let try_ := fun (n : Int) => c.stands k ((n-r.addend) % 2^64).toNat r.addend true
    when (quiet && (c.view.kind == 2 || c.immobile k) && (rule.fit != .signed && try_ raw || rule.fit != .unsigned && try_ there)) own
  | .relative =>
    let call := r.offset != 0 && d.code && [0xe8,0xe9].contains (Elf.bytes d.data (r.offset-1)) && r.addend == -4
    if call then when (quiet && c.reaches k target) own else
    -- In code the field ends an instruction that addresses the symbol plus the rest.
    when (quiet && !c.immobile k && c.stands k target (if d.code then r.addend+4 else r.addend) (d.code || c.plan.kind k != 3)) own
  | .branch => when (quiet && c.reaches k target (r.addend+4)) own
  | .slotRelative .address =>
    let old := fun i => Elf.bytes d.data (r.offset-i)
    let new := fun i => (c.number (a-i) 1).getD 256
    let register := old 1/8%8
    let load := old 1 % 64/8*8+5 == old 1
    -- Only these relocations let a linker change the instruction. For number 9 the bytes before it don't say how long it is, but `lea` is right for a load of 16,
    -- 32 and 64 bits. The only other instruction with these bytes is a store of AVX-512, and a program doesn't store into the GOT.
    let may := r.offset ≥ 2 && r.addend == -4 && [9,41,42,43].contains r.code
    if may && load && old 2 == 0x8b && new 2 == 0x8d && new 1 == old 1 then
      -- A load becomes the address itself. In a file that can move, no distance leads to a null pointer or another number.
      return ← when (quiet && !c.immobile k && c.stands k target 0 true) (r.offset-2,6)
    if r.offset ≥ 2 && r.addend == -4 && [9,41].contains r.code && old 2 == 0xff && old 1 == 0x15 && new 2 == 0x67 && new 1 == 0xe8 then
      return ← when (quiet && c.reaches k target) (r.offset-2,6)
    if r.offset ≥ 2 && r.addend == -4 && [9,41].contains r.code && old 2 == 0xff && old 1 == 0x25 && new 2 == 0xe9 && c.has (a+3) [0x90] then
      return ← when (c.file.still (a-2) 6 && (c.leads (a-1)).any (c.reaches k ·)) (r.offset-2,6)
    -- The address becomes an operand, if it can't move. The register moves to another field, and its top bits in the prefix. An operation on 64 bits extends the sign of
    -- the operand. One on 32 bits only sees the low half of the address, which is all of it below 4 GiB.
    let long := r.code != 41 && old 3/8%2 == 1
    let operand := match old 2 with
      | 0x8b => some (0xc7,0xc0+register)
      | 0x85 => some (0xf7,0xc0+register)
      | op => if op % 8 == 3 && op < 0x40 then some (0x81,0xc0+op+register-3) else none
    if may && load && r.code != 9 && operand == some (new 2,new 1) then
      let ok := quiet && (c.view.kind == 2 || c.immobile k) && (c.stands k (there % 2^64).toNat 0 true || !long && c.stands k raw 0 true)
      if r.code == 41 then return ← when ok (r.offset-2,6)
      let prefix_ := if r.code == 42 then old 3/8*8+old 3/4%2 else old 3/8%2*8+old 3/64%2*16+old 3/4%2
      return ← when (ok && r.offset ≥ 3 && new 3 == prefix_) (r.offset-3,7)
    let calls := r.offset ≥ 2 && r.addend == -4 && old 2 == 0xff && [0x15,0x25].contains (old 1)
    when (quiet && (c.points target k 0 || calls && c.runs target k)) own
  | .tableRelative => when (quiet && c.places.edge["_GLOBAL_OFFSET_TABLE_"]? == some target) own
  | .fromTable | .branchFromTable | .slotOffset .address =>
    let to := (((← c.table : Nat) : Int)+there-r.addend) % 2^64 |>.toNat
    when (quiet && match rule.value with
      | .fromTable => !c.immobile k && c.stands k to r.addend true
      | .branchFromTable => c.reaches k to r.addend
      | _ => c.points to k 0) own
  | .size =>
    match c.view.sites[a]? with
    | some e => when (rule.width == c.view.written c.bytes e && c.dynamic k && e.code == r.code && e.addend == (r.addend % 2^64).toNat && c.asks e.row k) own
    | none =>
      let size := match c.plan.libraryRow k, c.link.definition k with
        | some s, _ | _, some (_,s) => s.size
        | _, _ => 0
      when (quiet && (raw : Int) == (size+r.addend) % 2^(8*rule.width)) own
  | _ => none

/-! ### Thread-local variables

A linker can keep the way in which code finds a variable, or use one that needs less of the loader. The result
is the same place in the block of the current thread. An address in the block is written as the address
of its first copy, in the template. -/

/-- The start of the template and the thread pointer that belongs to it. A file without variables of its own can use those of others. -/
def block : Nat × Nat := (c.view.template.map fun t => (t.1,Machine.x86.threadPointer t.1 t.2.2.1 t.2.2.2)).getD (0,0)

def moduleBase := "_TLS_MODULE_BASE_"

/-- The variable of this file at address `a`, less the addend. An optional one that is missing has no address, and linkers
choose any. -/
def owns (k : Key) (a addend : Int) : Bool :=
  match c.place k with
  | .missing => true
  | .inside .. => c.view.template.isSome && c.stands k ((a-addend) % 2^64).toNat addend true
  | _ => false

/-- The word is a module or belongs to this file, whose number in a program is one. -/
def self (site : Nat) : Bool :=
  match c.view.word c.bytes site with
  | some (.module 0) => true
  | some (.fixed 1) => !c.shared && c.file.still site 8
  | _ => false

/-- A word with the distance of a variable of this file from the thread pointer. -/
def distance (site : Nat) : Option Int :=
  match c.view.word c.bytes site with
  | some (.thread 0 a) => some (c.block.1+a)
  | some (.fixed a) => if c.shared || !c.file.still site 8 then none else some ((c.block.2+a) % 2^64 : Nat)
  | _ => none

/-- The word holds the distance of the variable from the thread pointer. -/
def initial (site : Nat) (k : Key) (addend : Int) : Bool :=
  match c.view.word c.bytes site with
  | some (.thread (row+1) a) => a == (addend % 2^64).toNat && c.finds k (row+1)
  | _ => (c.distance site).any (c.owns k · addend)

/-- Two words with the module of the variable and the offset in its block. -/
def general (site : Nat) (k : Key) : Bool :=
  match c.view.word c.bytes site, c.view.word c.bytes (site+8) with
  | some (.module (row+1)), some (.block other 0) => other == row+1 && c.finds k (row+1)
  | _, some (.fixed a) => c.self site && c.file.still (site+8) 8 && c.owns k (c.block.1+a) 0
  | _, _ => false

/-- How the code of one access is in the file. -/
structure Access where
  change : Change
  ok : Bool := true
  /-- The address that offsets in the block count from after this. -/
  start : Option Nat := none
  /-- The call that follows is gone too. -/
  joined : Bool := false
  /-- A descriptor is still there, for its call. -/
  descriptor : Option Bool := none

def access (base file : Nat) (d : Contribution) (r : Reloc) (next : Option Reloc) (from_ : Option Nat) : Option Access := do
  let k := c.link.key file r.symbol
  let a := base+r.offset
  let (start,pointer) := c.block
  let old := fun q n => if q+n ≤ d.size then (List.range n).map fun i => Elf.bytes d.data (q+i) else []
  let before := fun n => if n ≤ r.offset then old (r.offset-n) n else []
  let after := old (r.offset+4) (min 15 (d.size-(r.offset+4)))
  let kept := fun n => n ≤ r.offset && c.has (a-n) (before n) && c.file.still a 4
  -- The number that a replacement stores, if the rest of its code is there.
  let value := fun (f : Form) => do
    guard (f.back ≤ r.offset && c.file.still (a-f.back) f.code.length)
    match f.imm with
    | none => if c.has (a-f.back) f.code then some 0 else none
    | some i =>
      guard (c.has (a-f.back) (f.code.take i) && c.has (a-f.back+i+4) (f.code.drop (i+4)))
      c.displacement (a-f.back+i) 4
  let calls := fun (delta : Nat) (codes : List Nat) => next.any fun y =>
    y.offset == r.offset+delta && codes.contains y.code && c.label (c.link.key file y.symbol) == "__tls_get_addr"
  let span := fun (f : Form) => (r.offset-f.back,f.code.length)
  let rest := r.addend+4
  match r.code with
  | 19 =>
    if kept 3 then return {change := (r.offset,4), ok := (c.leads a).any (c.general · k)}
    let (f,callee) ← (gdForm (before 4) after).or (gdForm (before 3) after)
    guard (calls callee.delta callee.codes)
    if let some n := value f then return {change := span f, ok := !c.shared && c.owns k (pointer+n) 0, joined := true}
    -- Add the word in the GOT to the thread pointer.
    let _ ← value {f with code := loadTP ++ [0x48,0x03,0x05,0,0,0,0] ++ f.code.drop 16}
    return {change := span f, ok := (c.leads (a-f.back+12)).any (c.initial · k 0), joined := true}
  | 20 =>
    if kept 3 then
      let site ← c.leads a
      return {change := (r.offset,4), ok := c.self site && c.view.word c.bytes (site+8) == some (.fixed 0), start := some start}
    guard (!c.shared)
    [(ldForm (before 3) after,pointer),(subForm 0 (before 3) after,pointer),(subForm (pointer-start) (before 3) after,start)].findSome? fun (form,from_) => do
      let (f,callee) ← form
      let _ ← value f
      guard (calls callee.delta callee.codes)
      return {change := span f, start := some from_, joined := true}
  | 22 | 44 | 50 =>
    let (n,form) := match r.code with
      | 22 => (3,ieForm (before 3))
      | 44 => (4,apxForm 0x8b (before 4))
      | _ => (6,evexForm (before 6))
    if kept n then return {change := (r.offset,4), ok := (c.leads a).any (c.initial · k rest)}
    let f ← form
    return {change := span f, ok := !c.shared && c.owns k (pointer+(← value f)) rest}
  | 34 | 45 =>
    let (n,form) := if r.code == 34 then (3,descForm (before 3)) else (4,apxForm 0x8d (before 4))
    let only := c.label k == moduleBase
    if kept n then
      let e ← c.view.sites[← c.leads a]?
      guard (c.view.machine.request e.code == some .descriptor)
      let out : Access := {change := (r.offset,4), descriptor := some true}
      if e.row != 0 then return {out with ok := (e.addend : Int) == rest % 2^64 && c.finds k e.row}
      if only then return {out with start := some (start+e.addend)}
      return {out with ok := c.owns k (start+e.addend) rest}
    -- A load of the offset has the same operands.
    if n ≤ r.offset && c.has (a-n) ((before n).set (n-2) 0x8b) && c.file.still a 4 then
      let out : Access := {change := (r.offset-n,n+4), descriptor := some false}
      let site ← c.leads a
      if only then return {out with start := some ((← c.distance site) % 2^64).toNat}
      return {out with ok := c.initial site k rest}
    let f ← form
    let to := pointer+(← value f)
    let out : Access := {change := span f, descriptor := some false}
    guard (!c.shared)
    if only then return {out with start := some (to % 2^64).toNat}
    return {out with ok := c.owns k to rest}
  | 35 =>
    if c.has a [0xff,0x10] then return {change := (r.offset,0), descriptor := some true}
    guard (old r.offset 2 == [0xff,0x10] && c.has a [0x66,0x90])
    return {change := (r.offset,2), descriptor := some false}
  | 17 | 21 =>
    let width := if r.code == 17 then 8 else 4
    -- Data has offsets from the start of the block.
    let from_ := if d.code then from_.getD (if c.shared then start else pointer) else start
    return {change := (r.offset,width), ok := c.file.still a width && c.owns k ((from_ : Int)+(← c.displacement a width)) r.addend}
  | 18 => return {change := (r.offset,8), ok := c.initial a k r.addend}
  | 23 => return {change := (r.offset,4), ok := !c.shared && c.file.still a 4 && c.owns k ((pointer : Int)+(← c.displacement a 4)) r.addend}
  | _ => none

def threadCode (n : Nat) : Bool := [17,18,19,20,21,22,23,34,35,44,45,50].contains n

/-- All explicit origins must agree. Only in their absence can standalone
DTPOFF fields supply the section's origin. -/
def starts (base file : Nat) (d : Contribution) : Option (List (Option Nat)) := do
  let rs := d.relocs
  let anchors := fun (r : Reloc) => r.code == 20 || [34,45].contains r.code && c.label (c.link.key file r.symbol) == moduleBase
  -- Offsets in the block can come before the code that finds the block.
  let starts ← ((List.range rs.size).filter fun n => anchors rs[n]!).mapM fun n =>
    (c.access base file d rs[n]! rs[n+1]? none).map (·.start)
  if starts.isEmpty && !c.shared then
    return (Compare.standaloneBlock c.view c.bytes c.link base file d).toList.map some
  return starts

/-- The changes of all relocations of a section, or none if one is wrong. -/
def changes (base file : Nat) (d : Contribution) : Option (List Change) := do
  let rs := d.relocs
  let starts ← c.starts base file d
  guard (starts.all (· == starts.headD none))
  let mut out := []
  let mut gone := false
  let mut kinds : HashMap Key Bool := {}
  for n in [:rs.size] do
    let r := rs[n]!
    if gone then
      gone := false
      continue
    if X86.marker r.code && r.code != 35 then continue
    if threadCode r.code then
      let t ← c.access base file d r rs[n+1]? (starts.headD none)
      guard t.ok
      out := t.change :: out
      gone := t.joined
      -- The address of a descriptor and its call change together.
      if let some kept := t.descriptor then
        let k := c.link.key file r.symbol
        guard (kinds.getD k kept == kept)
        kinds := kinds.insert k kept
    else out := (← c.field base file d r (← X86.rule r.code)) :: out
  return out.reverse

/-! ## Sections -/

/-- Initialized thread-local data lies in the stored part of the template, the rest behind it. -/
def threaded (d : Contribution) (base : Nat) : Bool := c.view.template.any fun (a,stored,size,align) =>
  align % d.align == 0 && if d.zero then a+stored ≤ base && base+d.size ≤ a+size else a ≤ base && base+d.size ≤ a+stored

/-- Bytes of the input that no relocation changes are there, one by one. -/
def copies (d : Contribution) (p : Nat) (changes : List Change) : Bool := Id.run do
  let mut free : ByteArray := ⟨Array.replicate d.size 0⟩
  for (first,n) in changes do
    for i in [first:min d.size (first+n)] do free := free.set! i 1
  for i in [:d.size] do
    if free[i]! == 0 && Elf.bytes c.bytes (p+i) != Elf.bytes d.data i then return false
  return true

/-- Other programs find a note through a header of its own kind. -/
def noted (d : Contribution) (base : Nat) : Bool := d.kind != 7 || c.view.segments.any fun s =>
  s.kind == 4 && s.vaddr ≤ base && base+d.size ≤ s.vaddr+s.filesz

/-- The section is at this address: aligned, with the access that it needs, its bytes, and its references. The
loader writes nothing else in it. Zero-filled data can be stored. -/
def holds (i base : Nat) : Bool :=
  let d := c.data i
  base % d.align == 0 && (d.size == 0 || c.noted d base && (!d.tls || c.threaded d base) &&
    (d.zero && d.tls || c.view.allows (4 ||| (if d.writes then 2 else 0) ||| if d.code then 1 else 0) base d.size) &&
    if d.zero then d.tls || c.view.zeros c.bytes base d.size && c.file.still base d.size else
      (d.writes || !c.writable base d.size || c.joined d) &&
      match c.changes base c.program.atoms[i]!.file d, c.near base d.size with
      | some changes, some p => c.copies d p changes &&
        (Compare.beside c.file.spans base d.size).all fun w => w.1+w.2 ≤ base || base+d.size ≤ w.1 ||
          d.relocs.any fun r => base+r.offset == w.1 && changes.any fun s => s.1 ≤ r.offset && r.offset+w.2 ≤ s.1+s.2
      | _, _ => false)

/-- Merged constants are found by their contents instead, and unwind records by the table. -/
def whole (d : Contribution) : Bool := !mergeable d && !Frames.named d

def sections : Bool := c.present.all fun (i,base) => !whole (c.data i) || c.holds i base

/-- Each address in `Places` is for a section that the program has. -/
def listed : Bool := c.present.length == c.places.base.size

/-- No two sections share memory, apart from thread-local storage that has none here. -/
def apart : Bool :=
  let check := fun (keep : Contribution → Bool) =>
    let spans := (c.present.filterMap fun (i,base) =>
      let d := c.data i
      if d.size != 0 && whole d && keep d then some (base,d.size) else none).mergeSort fun s t => s.1 ≤ t.1
    (spans.zip (spans.drop 1)).all fun (s,t) => s.1+s.2 ≤ t.1
  check (fun d => !(d.zero && d.tls)) && check (·.tls)

/-- Sections that the program needs although no reference may lead to them: what the loader or the startup code runs,
notes for other programs, `SHF_GNU_RETAIN`, and names after `-u`. -/
def required : Bool :=
  let named := HashSet.ofList <| c.options.undefined.filterMap fun name => do
    match c.place (← c.link.source.index[name]?) with
    | .inside f n _ => some (f,n)
    | _ => none
  c.program.atoms.all fun a => a.data.size == 0 || a.data.zero || !whole a.data ||
    !(Live.implicit a.data || named.contains (a.file,a.data.index)) || c.places.base.contains (a.file,a.data.index)

/-! ## Tables that code walks -/

/-- The parts of an output section with their addresses, sorted by these. None if one is missing. -/
def parts (keep : Contribution → Bool) : Option (List (Nat × Nat)) := do
  let all := (List.range c.program.atoms.size).filter fun i => let d := c.program.atoms[i]!.data; d.size != 0 && keep d
  let found ← all.mapM fun i => let a := c.program.atoms[i]!; (c.places.base[(a.file,a.data.index)]?).map (i,·)
  return found.mergeSort fun a b => a.2 ≤ b.2

/-- The parts fill the range, without gaps besides those for alignment. -/
def fills (parts : List (Nat × Nat)) (start stop : Nat) : Bool :=
  (parts.foldl (fun (at_ : Option Nat) (i,base) => do
    let d := c.data i
    guard (base == alignUp (← at_) d.align)
    return base+d.size) (some start)) == some stop

/-- The command decides the order of two files. Linkers place the members that they load from archives differently. -/
def ordered (i j : Nat) : Bool :=
  let f := c.program.atoms[i]!.file
  let g := c.program.atoms[j]!.file
  if f == g then i < j else f < g && c.program.named.contains f && c.program.named.contains g

/-- No later part should come first. -/
def inTurn (before : Nat → Nat → Bool) : List (Nat × Nat) → Bool
  | [] => true
  | (i,_)::rest => rest.all (fun (j,_) => !before j i) && inTurn before rest

/-- Constructors run by priority, then in input order. GNU ld and Bald go by the name if there are two spellings of a priority. -/
def constructed (parts : List (Nat × Nat)) : Bool :=
  let name := fun (i : Nat) => c.program.atoms[i]!.data.name
  inTurn (fun j i => priority (name j) < priority (name i) ||
    priority (name j) == priority (name i) && (name j == name i || priority (name i) == 65536) && c.ordered j i) parts

def arrays : List (String × Nat × Nat) := [("preinit_array",32,33),("init_array",25,27),("fini_array",26,28)]

/-- Constructors and destructors: the loader or the startup code finds all of them, in order. -/
def startsAndStops : Bool := arrays.all fun (name,start,size) =>
  match c.parts fun d => outputName d.name == "."++name with
  | none => false
  | some parts =>
    let ends := (c.places.edge[s!"__{name}_start"]?,c.places.edge[s!"__{name}_end"]?)
    let tags := (c.view.tags.lookup start,c.view.tags.lookup size)
    c.constructed parts &&
      (match tags with
        | (some a,some n) => c.fills parts a (a+n)
        | (none,none) => parts.isEmpty || c.view.tags.isEmpty
        | _ => false) &&
      match ends with
      | (some a,some b) => c.fills parts a b
      | (none,none) => true
      | _ => true

/-- NOPs of any length, as linkers and assemblers write them. -/
def idle : Nat → List Nat → Bool
  | _, [] => true
  | 0, _ => false
  | fuel+1, code =>
    match code.dropWhile fun n => n == 0x66 || n == 0x2e with
    | 0x90::rest => idle fuel rest
    | 0x0f::0x1f::0x00::rest | 0x0f::0x1f::0x40::0::rest | 0x0f::0x1f::0x44::0::0::rest
    | 0x0f::0x1f::0x80::0::0::0::0::rest | 0x0f::0x1f::0x84::0::0::0::0::0::rest => idle fuel rest
    | _ => false

/-- Control passes to this address for the symbol, without a search by the loader. -/
def begins (k : Key) (a : Nat) : Bool := match c.place k with
  | .inside g n off => c.home (g,n) off == some a
  | _ => c.stands k a 0 false

/-- `.init` and `.fini` are functions made of pieces from several files. The program runs from each to the next. -/
def routines : Bool := [(".init",12,c.options.init),(".fini",13,c.options.fini)].all fun (name,tag,symbol) =>
  match c.parts (·.name == name) with
  | none => false
  | some parts => inTurn c.ordered parts && ((parts.zip (parts.drop 1)).all fun ((i,a),(_,b)) =>
      let stop := a+(c.data i).size
      stop ≤ b && ((c.near stop (b-stop)).any fun p => idle (b-stop) ((List.range (b-stop)).map fun n => Elf.bytes c.bytes (p+n)))) &&
    -- The loader calls these by a tag.
    let own := (c.link.source.index[symbol]?).filter fun k => !(c.place k matches .missing | .shared ..)
    c.places.startup.isSome || c.view.tags.isEmpty || match own, c.view.tags.lookup tag with
      | some k, some a => c.begins k a
      | none, none => true
      | _, _ => false

/-- `__start_x` and `__stop_x` enclose all of the sections `x`, in input order as far as the command decides it, or in the
order of the sections that they describe. -/
def ranges : Bool := c.places.edge.toList.all fun (name,start) =>
  match name.dropPrefix? "__start_" with
  | none => true
  | some s =>
    let s := s.toString
    if (c.link.source.index[name]?).all fun k => !(c.place k matches .layout _) then true else
    match c.parts (fun d => outputName d.name == s), c.places.edge["__stop_"++s]? with
    | some parts, some stop => parts.any (fun (i,_) => mergeable (c.data i)) || c.fills parts start stop &&
      let owner := fun i => (c.places.base[(c.program.atoms[i]!.file,(c.data i).link)]?).filter fun _ => (c.data i).flags &&& 0x80 != 0
      if parts.any fun (i,_) => (owner i).isSome then
        ((parts.zip (parts.drop 1)).all fun ((i,_),(j,_)) => (owner i).getD 0 ≤ (owner j).getD (2^64))
      else inTurn c.ordered parts
    | some parts, none => (parts.head?.map (·.2)).all (alignUp start (c.data (parts.headD (0,0)).1).align == ·)
    | none, _ => false

/-- GCC's startup files walk these tables between symbols of their own. If one part is there, so are all, together and in order. -/
def walked : Bool := [".tm_clone_table",".ctors",".dtors",".jcr"].all fun name =>
  let all := (List.range c.program.atoms.size).filter fun i => c.program.atoms[i]!.data.name == name
  let found := all.filterMap fun i => let a := c.program.atoms[i]!; (c.places.base[(a.file,a.data.index)]?).map (i,·)
  found.isEmpty || found.length == all.length &&
    match found with
    | [] => true
    | (_,start)::_ => (c.fills found start ((found.getLast?.map fun (i,a) => a+(c.data i).size).getD 0))

/-! ## Names of the linker -/

/-- Each name serves its purpose. For example, a program can clear all from `__bss_start` to `_end`. -/
def edges : Bool := c.places.edge.toList.all fun (name,a) =>
  -- Every section is on the right side.
  let bounds := fun (before after : Contribution → Bool) => c.present.all fun (i,base) =>
    let d := c.data i
    d.size == 0 || !whole d || (!before d || base+d.size ≤ a) && (!after d || a ≤ base)
  let zeros := fun (d : Contribution) => d.writes && d.zero && !d.tls && outputName d.name == ".bss"
  -- Linkers put large data (SHF_X86_64_LARGE) behind `.bss`.
  let stored := fun (d : Contribution) => d.writes && !d.zero && !d.tls && d.flags &&& 0x10000000 == 0
  let none_ := fun (_ : Contribution) => false
  match name with
  | "_etext" | "etext" | "__etext" => bounds (·.code) none_
  | "_edata" | "edata" | "__bss_start" => bounds stored zeros
  | "_end" | "end" => bounds (fun d => !(d.zero && d.tls)) none_
  | "_GLOBAL_OFFSET_TABLE_" => (c.view.tags.lookup 3).all (· == a)
  | "_DYNAMIC" => if c.view.tags.isEmpty then a == 0 else c.view.segments.any fun s => s.kind == 2 && s.vaddr == a
  | "__ehdr_start" | "__executable_start" =>
    -- Startup code finds the program headers from here.
    let start := Elf.number c.bytes 32 8
    c.near a 64 == some 0 && c.near (a+start) (56*Elf.number c.bytes 56 2) == some start
  | "__GNU_EH_FRAME_HDR" => c.view.segments.any fun s => s.kind == 0x6474e550 && s.vaddr == a
  -- Without a list for the startup code, the loader or the program itself has already called the resolvers.
  | "__rela_iplt_start" => (c.places.edge["__rela_iplt_end"]?).any fun b => c.places.startup.any (·.1 == a) || a == b && (c.places.startup.isNone || c.view.entries.isEmpty)
  | "__rela_iplt_end" => (c.places.edge["__rela_iplt_start"]?).any fun b => c.places.startup.any (·.2 == a) || a == b && (c.places.startup.isNone || c.view.entries.isEmpty)
  | _ => true

/-- A static program applies its relocations, if it has any. At a fixed address, it only knows how to call resolvers. -/
def applied : Bool := (c.places.startup.all fun (a,b) =>
    a == b || c.places.edge["__rela_iplt_start"]? == some a && c.places.edge["__rela_iplt_end"]? == some b) &&
  (c.loaded || c.view.kind != 2 || c.view.entries.isEmpty || c.places.startup.any fun (a,b) => b-a == 24*c.view.entries.length &&
    c.view.entries.all fun e => c.view.machine.request e.code == some .indirect)

/-- Whoever applies the relocations can write there. -/
def fillable : Bool := (c.view.tags.lookup 22).isSome || (c.view.tags.lookup 30).getD 0 &&& 4 != 0 ||
  c.view.entries.all fun e => c.view.allows 2 e.site (c.view.written c.bytes e)

/-- Loaders differ in what they do with an addend here: musl adds it, and glibc does not. If they bind functions later, they only know three types in their table. Without a
loader, the startup code goes through the whole table at once. -/
def bindable : Bool :=
  (c.view.entries.all fun e => ![some .jump,some .slot,some .module].contains (c.view.machine.request e.code) || e.addend == 0) &&
  (c.view.tags.lookup 20).all (· == 7) &&
  (!c.loaded || c.view.eager || match c.view.tags.lookup 23, c.view.tags.lookup 2 with
    | some table, some size => (List.range (size/24)).all fun i => (c.number (table+24*i+8) 4).any [7,36,37].contains
    | _, _ => true)

/-- The loader knows each kind of relocation, finds the name in its table, and has a name if the kind needs one. Startup code of glibc skips empty relocations. -/
def answerable : Bool := c.view.entries.all fun e =>
  [0,1,5,6,7,8,16,17,18,32,33,36,37].contains e.code && (e.row == 0 || e.row < c.places.count) && (![1,5,6,7,32,33].contains e.code || e.row != 0)

/-- The first DT_RELACOUNT relocations only add the load address. The loader does not look at their types. -/
def counted : Bool := (c.view.tags.lookup 0x6ffffff9).all fun n => match c.view.tags.lookup 7, c.view.tags.lookup 8 with
  | some table, some size => n ≤ size/24 && (List.range n).all fun i => c.number (table+24*i+8) 8 == some 8
  | _, _ => n == 0

/-- No word of the GOT that code or the PLT uses is also a variable of the program, which could change it. -/
def slots : Bool :=
  let used := c.present.flatMap fun (i,base) =>
    let d := c.data i
    let file := c.program.atoms[i]!.file
    d.relocs.toList.filterMap fun r => do
      let rule ← X86.rule r.code
      -- From where the distance to the word counts.
      let from_ ← match rule.value with
        | .slotRelative .address | .slotRelative .threadOffset => some (base+r.offset)
        | .slotOffset _ => c.table
        | _ => none
      -- Another instruction no longer uses the word.
      let kept := (r.offset,rule.width)
      guard (if threadCode r.code then (c.access base file d r none none).any (·.change == kept) else c.field base file d r rule == some kept)
      return ((((from_ : Nat)+(← c.displacement (base+r.offset) rule.width)-r.addend) % 2^64).toNat,8,false)
  let own := c.present.filterMap fun (i,base) => let d := c.data i
    if d.writes && !(d.zero && d.tls) && d.size != 0 then some (base,d.size,true) else none
  let filled := c.view.entries.filterMap fun e => if c.slotted e then some (e.site,8,false) else none
  -- By address, with the ends of the variables and of the words so far.
  (((used ++ filled ++ own).mergeSort fun x y => x.1 ≤ y.1).foldl (init := some (0,0)) fun ends (a,n,mine) => do
    let (variables,words) ← ends
    guard ((if mine then words else variables) ≤ a)
    return if mine then (max variables (a+n),words) else (variables,max words (a+n))).isSome

/-! ## Unwinding -/

/-- The bytes of a frame record or header at `at_` are those of the input, with its references. Linkers can add padding, which is
zeros, or remove it. Then the instructions, which start at `first`, have to be whole. -/
def recorded (i : Nat) (r : Frames.Record) (first at_ : Nat) : Bool := (do
  let d := c.data i
  let file := c.program.atoms[i]!.file
  let size := 4+(← c.number at_ 4)
  guard (c.constant at_ size 4 && 8 ≤ size)
  let p ← c.near at_ size
  -- The record can be at a lower address than its offset in the inputs, so positions count from its start.
  let own := {d with flags := d.flags &&& (0xffffffff-4), data := d.data.extract r.start (r.start+r.size)}
  let changes ← r.relocs.toList.mapM fun (s : Reloc) => c.field at_ file own {s with offset := s.offset-r.start} =<< X86.rule s.code
  let free := fun q => changes.any fun (x,n) => x ≤ q && q < x+n
  let same := fun q => Elf.bytes c.bytes (p+q) == Elf.bytes d.data (r.start+q)
  guard ((List.range (min size r.size-8)).all fun q => free (8+q) || same (8+q))
  if r.size ≤ size then return (List.range (size-r.size)).all fun q => Elf.bytes c.bytes (p+r.size+q) == 0
  return first ≤ size && (List.range (r.size-size)).all (fun q => Elf.bytes d.data (r.start+size+q) == 0) &&
    (LinkReference.Frames.Cfa.decode ((List.range (size-first)).map fun q => Elf.bytes c.bytes (p+first+q))).isSome).getD false

/-- Where the instructions of a header start. -/
def headerRules (b : ByteArray) (p : Nat) : Nat :=
  let text := View.text b (p+9)
  let q := (Frames.leb b (p+10+text.length)).2
  let q := (Frames.leb b q).2
  let q := if Elf.bytes b (p+8) == 1 then q+1 else (Frames.leb b q).2
  if text.isEmpty then q-p else let (size,next) := Frames.leb b q; next+size-p

/-- The start of the code that the record at `at_` is for. Its header has the encoding. -/
def subject (at_ : Nat) : Option Nat := do
  let back ← c.number (at_+4) 4
  guard (back ≤ at_+4)
  let encoding ← (Frames.encoding c.bytes (← c.near (at_+4-back) 4)).toOption
  (Frames.address c.bytes encoding (← c.near (at_+8) 8) (at_+8)).toOption

/-- For each function that the file has, a search of the table finds the record of the inputs, with its personality
routine and exception table. No other record starts at the function or in it. Files before `from_` do not count. -/
def frames (rows : Array Unwind.Row) (from_ : Nat := 0) : Bool := (do
  guard ((List.range (rows.size-1)).all fun i => rows[i]!.1 < rows[i+1]!.1)
  -- That goes for the linker's own records, too.
  guard (rows.all fun (code,at_) => c.subject at_ == some code)
  for i in [:c.program.atoms.size] do
    let a : Atom := c.program.atoms[i]!
    if !Frames.named a.data || a.file < from_ then continue
    let records ← (Frames.records a.data).toOption
    let mut headers : HashMap Nat Frames.Record := {}
    for r in records do
      let some start := r.cie | do
        headers := headers.insert r.start r
        continue
      let header ← headers[start]?
      let subject ← r.subject.toOption
      let .inside f n off := c.place (c.link.key a.file subject.symbol) | continue
      let some base := c.home (f,n) off | continue
      let code := ((base : Int)+subject.addend).toNat
      let encoding ← (Frames.encoding a.data.data start).toOption
      let size ← (Frames.extent a.data.data encoding (r.start+8)).toOption
      if size == 0 then continue
      let hit := Unwind.lookup rows code
      guard (rows.size != 0 && hit.1 == code && Compare.alone rows code size)
      let first ← (Frames.instructions a.data.data start encoding r.start).toOption
      guard (c.recorded i r first hit.2)
      -- The distance to the header, which itself has a zero there.
      let back ← c.number (hit.2+4) 4
      guard (back ≤ hit.2+4 && c.number (hit.2+4-back+4) 4 == some 0)
      guard (c.recorded i header (headerRules a.data.data start) (hit.2+4-back))
  return true).getD false

/-- The records from an address up to a zero word, by the address of their functions. No two are for the same code. -/
def listing (start : Nat) : Option (Array Unwind.Row) := do
  let room ← c.view.segments.findSome? fun s =>
    if s.kind == 1 && s.vaddr ≤ start && start < s.vaddr+s.filesz then some (s.vaddr+s.filesz-start) else none
  let p ← c.near start room
  -- The end is in memory, too.
  let stop ← Unwind.walk .x86 c.bytes room p
  guard (stop+4 ≤ p+room)
  let rows := (((← (Frames.index c.bytes p start room).toOption).filter (·.size != 0)).toList.mergeSort fun s t => s.code ≤ t.code).toArray
  guard ((List.range (rows.size-1)).all fun i => rows[i]!.code+rows[i]!.size ≤ rows[i+1]!.code)
  return rows.map fun r => (r.code,r.record)

/-- `--eh-frame-hdr` asks for a table. GCC's startup file of a static program registers all records from its
own place in `.eh_frame` on, and the unwinder looks at those first. -/
def unwinds : Bool :=
  (!c.options.frameHeader || match c.view.unwind c.bytes with
    | some (_,rows) => c.frames rows
    | none => c.frames #[]) &&
  (!c.options.static || c.present.all fun (i,start) => !Frames.named (c.data i) ||
    (c.listing start).any (c.frames · c.program.atoms[i]!.file))

/-! ## Stack traces -/

/-- The table that the program header names, with its address. It lies in one loaded segment. -/
def traces : Option (Nat × Nat × Traces.Table) := do
  let at_ := (← c.view.segments.find? (·.kind == 0x6474e554)).vaddr
  let room ← c.view.segments.findSome? fun s =>
    if s.kind == 1 && s.vaddr ≤ at_ && at_ < s.vaddr+s.filesz then some (s.vaddr+s.filesz-at_) else none
  let p ← c.near at_ room
  return (at_,p,← Traces.table .x86 c.bytes p (p+room))

/-- What a row says: the start of the function and its size, how to read the steps, and their number and bytes. -/
abbrev Trace := Nat × Nat × List Nat × Nat × List Nat

def trace (b : ByteArray) (start : Nat) (r : Traces.Row) : Trace :=
  (start,r.size,r.form,r.count,((b.extract r.first (r.first+r.length)).toList.map UInt8.toNat))

/-- A row of the inputs, the section with its function, and where that section ends. -/
abbrev Told := Trace × Section × Nat

/-- The tables of the inputs, and what they say about the functions that the file has. -/
def traced : Option (List Traces.Table × List Told) := do
  let r := c.link.source
  let mut tables := []
  let mut out := []
  for (f,n) in Live.places r do
    let d := r.files[f]!.sections[n]!
    if !Traces.named d || r.dropped[f]!.contains n then continue
    for t in ← (Traces.tables .x86 d.data).toOption do
      tables := t::tables
      for row in t.rows do
        let q ← d.relocs.find? (·.offset == row.site)
        if q.code == 0 then continue
        guard (Traces.code .x86 t.version == some q.code)
        let s := r.files[f]!.symbols[q.symbol]!
        let .inside m := s.location | continue
        let some base := c.home (f,m) s.value | continue
        out := (trace d.data ((base : Int)+q.addend).toNat row,(f,m),(c.home (f,m) r.files[f]!.sections[m]!.size).getD 0)::out
  return (tables,out)

/-- The object of this row contradicts it: the function would go on behind its section, or another function of the section starts in it.
No compiler writes such a row. Linkers keep it, and it is of use up to where the next one starts. -/
def astray (told : List Told) (r : Trace) : Bool := told.any fun (x : Told) =>
  x.1 == r && (x.2.2 < r.1+r.2.1 || told.any fun (y : Told) => y.2.1 == x.2.1 && y.1 != r && r.1 ≤ y.1.1 && y.1.1 < r.1+r.2.1)

/-- Someone who follows the stack by the joined table finds for each function what the inputs say about it, unless its own object
contradicts that. A search takes the last row that starts at an address or before it. So the rows are in order, and none reaches
into the next one. No other row is about code of the inputs. GNU ld 2.42 leaves out the table if `--gc-sections` removes a function. -/
def traceable : Bool := (do
  let (tables,told) ← c.traced
  let wanted := told.map fun (x : Told) => x.1
  let some (at_,p,t) := c.traces | return wanted.isEmpty || c.options.gc
  guard (t.sorted && tables.all fun s => s.version == t.version && s.abi == t.abi && (s.pointers || !t.pointers))
  let rows : List Trace := t.rows.map fun (r : Traces.Row) =>
    let from_ := if t.fields then at_+(r.site-p) else at_
    trace c.bytes ((from_ : Int)+r.start).toNat r
  let known := HashSet.ofList wanted
  let there := HashSet.ofList rows
  guard ((rows.zip (rows.drop 1)).all fun (x : Trace × Trace) => x.1.1 ≤ x.2.1 && (x.1.1+x.1.2.1 ≤ x.2.1 || x.1 == x.2 || astray told x.1))
  guard (wanted.all there.contains)
  let code := c.present.filter fun (x : Nat × Nat) => (c.data x.1).code && (c.data x.1).size != 0
  return rows.all fun r => known.contains r || code.all fun (x : Nat × Nat) => r.1+r.2.1 ≤ x.2 || x.2+(c.data x.1).size ≤ r.1).getD false

/-! ## What the loader is told -/

/-- The table of names has the size that the file says, and ends with a zero. -/
def spelled : Bool := c.view.tags.isEmpty || match c.view.tags.lookup 5, c.view.tags.lookup 10 with
  | some a, some n => n != 0 && (c.near a n).any fun p => Elf.bytes c.bytes (p+n-1) == 0
  | _, _ => false

/-- The strings of a tag that can repeat. -/
def strings (tag : Nat) : List (Option (List Nat)) := (c.view.tags.filter (·.1 == tag)).map fun t => c.view.string c.bytes t.2

/-- The libraries in the order of the link, the file's own name, where to search, and who relocates the file. -/
def directory : Bool :=
  let o := c.options
  let text := fun (s : String) => (s.toUTF8.push 0).toList.map UInt8.toNat
  let paths := fun new => if o.runpaths.isEmpty || o.newTags != new then [] else [some (letters (":".intercalate o.runpaths))]
  c.view.kind == o.fileType ((c.view.segments.filter (·.kind == 1)).map (·.vaddr)) &&
  -- A command that names no loader gets one that exists. If there is nothing to load, a program at a fixed address needs none.
  (c.view.interp == o.interp.map text || o.interp == some nominalLoader && c.view.interp == some (text "/lib64/ld-linux-x86-64.so.2") ||
    c.view.interp.isNone && c.link.source.libraries.isEmpty && (o.kind == .exec || o.interp == some nominalLoader)) &&
  -- A loader starts with the dynamic section of the file, and glibc's crashes without one.
  (c.view.interp.isNone || !c.view.tags.isEmpty) &&
  -- Nothing reads the settings for a loader in a program that has none.
  (o.static && c.view.tags.isEmpty || c.link.source.loads (c.strings 1) &&
  c.strings 14 == o.soname.toList.map (fun s => some (letters s)) &&
  c.strings 15 == paths false && c.strings 29 == paths true &&
  o.tags.all fun (tag,s) => (c.strings tag).contains (some (letters s)))

/-- What a loader knows of a program or library besides what the command asks for itself, such as DT_FILTER. The tags after the first ones are
those of the hash table, of versions, of relocations, flags, and of the PLT for x86-64. DT_GNU_FLAGS_1 is there for `-z unique`.
Relocations have their addend with them, so a table of the other kind (DT_REL) would be one that no other condition looks at. -/
def understood : Bool := (c.view.tags.isEmpty || (c.view.tags.lookup 0x6ffffdf4).getD 0 == if c.options.lone then 1 else 0) && c.view.tags.all fun (tag,_) =>
  tag ≤ 37 && ![17,18,19].contains tag || c.options.tags.any (·.1 == tag) || [0x6ffffdf4,0x6ffffef5,0x6ffffef6,0x6ffffef7,0x6ffffff0,0x6ffffff9,0x6ffffffa,0x6ffffffb,0x6ffffffc,0x6ffffffd,0x6ffffffe,0x6fffffff,0x70000000,0x70000001,0x70000003].contains tag

/-- When functions are bound, and flags for the file as a whole. Nothing can unload or reopen a program, and its own startup
functions always run last, so three of them only count for a shared object. The bit for `$ORIGIN` is in both words of flags.
GNU ld leaves DT_FLAGS out with `--disable-new-dtags`, so there it may be missing. -/
def manners : Bool :=
  let o := c.options
  let flags := (c.view.tags.lookup 30).getD 0
  let more := (c.view.tags.lookup 0x6ffffffb).getD 0
  let bits := (if c.shared then [0x8,0x20,0x40] else []) ++ [0x2,0x4,0x10,0x80,0x100,0x400,0x800,0x1000000]
  c.view.tags.isEmpty || o.now == c.view.eager && (flags &&& 1 == 0 || o.origin) &&
    bits.all (fun bit => (more &&& bit == bit) == (o.flags1 &&& bit == bit)) &&
    (c.shared || (more &&& 0x08000000 != 0) == (o.kind == .pie)) &&
    -- A program is the first place where a loader looks for its names anyway.
    (!c.shared || ((c.view.tags.lookup 16).isSome || flags &&& 2 != 0) == o.selfFirst)

/-- A library with offsets from the thread pointer says so (DF_STATIC_TLS): they need a block at a fixed distance from it. -/
def anchored : Bool := !c.shared || (c.view.tags.lookup 30).getD 0 &&& 0x10 != 0 || c.view.entries.all fun e => c.view.machine.request e.code != some .thread

/-- The features that a list of GNU properties at `p` names, up to `stop`. Each is a type, a size and a value. -/
def properties (stop : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel+1, p => do
    if p == stop then return 0
    let size := Elf.number c.bytes (p+4) 4
    let next := p+8+(size+7)/8*8
    guard (p+8 ≤ stop && next ≤ stop && (List.range (next-(p+8+size))).all fun i => Elf.bytes c.bytes (p+8+size+i) == 0)
    if Elf.number c.bytes p 4 != 0xc0000002 then return ← properties stop fuel next
    guard (size == 4)
    return Elf.number c.bytes (p+8) 4

/-- The processor features, such as IBT, that the file promises to support. The loader finds the note through two headers. PT_NOTE can have
neighbours with the same alignment too. -/
def promised : Option Nat :=
  match c.view.access.filter (·.1.kind == 0x6474e553) with
  | [] => some 0
  | [(s,_,align)] => do
    let p ← c.near s.vaddr s.filesz
    guard (align == 8 && c.view.access.any fun (n,_,a) => n.kind == 4 && a == 8 && n.vaddr ≤ s.vaddr && s.vaddr+s.filesz ≤ n.vaddr+n.filesz)
    guard (16 ≤ s.filesz && Elf.number c.bytes p 4 == 4 && Elf.number c.bytes (p+4) 4 == s.filesz-16 &&
      Elf.number c.bytes (p+8) 8 == 0x00554e4700000005)
    c.properties (p+s.filesz) (s.filesz+1) (p+16)
  | _ => none

/-- It promises what all inputs support, or what the command forces. -/
def featured : Bool := c.promised == some (features c.plan)

/-- The value of an exported name can be this address. That is as for references, but the loader may bind the name of a constant or string to another file, and
a row still leads to the one here. -/
def exposes (k : Key) (a : Nat) : Bool := c.stands k a 0 true || !c.indirect k && match c.place k with
  | .inside g n off =>
    let d := c.link.source.files[g]!.sections[n]!
    mergeable d && (c.equal (g,n) d off a || off == d.size && 0 < off && 0 < a && c.equal (g,n) d (off-1) (a-1))
  | _ => false

/-- The types and sizes that the inputs give symbols of this name. -/
def namesakes (name : String) : List (Nat × Nat) :=
  (c.link.source.files.toList.flatMap fun f => (f.symbols.toList.filter fun y => y.binding != 0 && (definedNames y.name).contains name).map fun y => (y.kind,y.size)) ++
    c.link.source.libraries.toList.flatMap fun l => (l.symbols.toList.filter (·.name == name)).map fun y => (y.kind,y.size)

/-- What another module finds under an exported name. -/
def exportsName (k : Key) (row : Nat) : Bool := (do
  let s ← c.view.symbol c.bytes row
  let (info,other,size) ← c.view.attributes c.bytes row
  let tag : Option (String × Bool) := (ownVersion c.plan k).filter fun (t : String × Bool) => !(t.1.isEmpty && c.view.tags.lookup 0x6ffffff0 == none)
  let (name,binding,kind,extent) := match c.link.definition k with
    | some (_,y) => ((splitVersion y.name).1,y.binding,y.kind,y.size)
    | none => (c.label k,1,0,0)
  let own := c.indirect k
  guard (s.defined && s.name == letters name && s.tag == tag.map fun (t : String × Bool) => (letters t.1,t.2))
  -- Index one is for definitions without a version.
  guard (tag.isSome || (c.view.tags.lookup 0x6ffffff0).all fun t => c.number (t+2*row) 2 == some 1)
  guard (info/16 == binding && other % 4 == c.plan.visibility k % 4)
  -- The loader adds no load address to a symbol with SHN_ABS, unless it is thread-local, and to all others it does. For `--defsym g=v+8`, GNU ld uses
  -- it although `v` moves.
  guard (c.view.kind == 2 || info%16 == 6 || (c.place k matches .absolute _) == ((← c.view.tags.lookup 6 >>= fun t => c.number (t+24*row+6) 2) == 0xfff1))
  -- An indirect function has the address of a PLT entry, or the loader calls its resolver.
  if own && info%16 == 10 then
    let .inside g n off := c.place k | none
    return c.home (g,n) off == some s.value
  -- GNU ld exports a limit of the image like the variable of a library with the same name.
  let lent := (c.place k matches .layout _) && limits.contains name && c.link.source.libraries.any fun l =>
    l.symbols.any fun y => y.defined && y.name == name && y.kind == info%16 && y.size == size
  -- It exports a plain number (`v=5`) with the type and size of a variable or function of the same name elsewhere, and Bald with some of it.
  let given := (c.place k matches .absolute _) && kind == 0 && extent == 0 && info%16 ≤ 2 && !own &&
    (size == 0 || (c.namesakes name).any (·.2 == size)) && (info%16 == 0 || (c.namesakes name).any (·.1 == info%16))
  guard (lent || given || (size == extent || own && size == 0) && (info%16 == kind || own && info%16 == 2))
  match c.place k with
  | .inside g n off =>
    let d := c.link.source.files[g]!.sections[n]!
    if d.tls then return c.view.template.any fun (t : Nat × Nat × Nat × Nat) => c.home (g,n) off == some (t.1+s.value)
    if mergeable d || own then return c.exposes k s.value
    return c.home (g,n) off == some s.value
  | .absolute n => return s.value == n
  | .layout _ => return c.places.edge[c.label k]? == some s.value
  | _ => none).getD false

/-- The file defines each name that others can use. A program without a loader has no others. -/
def exports : Bool := !c.loaded || (exported c.options c.link).all fun k => (c.places.row[k]?).any (c.exportsName k)

/-- Names that linkers export without being asked: some limits of the image, one symbol for each version (an absolute zero
with this version, as GNU ld writes it), and symbols of sections that no loader maps. -/
def incidental (row : Nat) (s : View.Symbol) : Bool :=
  let name := ofLetters s.name
  let place := ((c.view.tags.lookup 6).bind fun t => c.number (t+24*row+6) 2).getD 0
  let kind := ((c.view.attributes c.bytes row).map (·.1 % 16)).getD 0
  -- GNU ld can give the first ones the type and size that the library has.
  limits.contains name || (name.startsWith "__start_" || name.startsWith "__stop_") && kind == 0 ||
    c.view.own.any (·.2 == s.name) && place == 0xfff1 && s.tag == some (s.name,false) && s.value == 0 && (c.view.attributes c.bytes row).any (·.1 == 17) ||
    c.link.source.files.any fun f => f.symbols.any fun y => y.name == name && y.binding != 0 && match y.location with
      | .inside j => f.sections[j]!.flags &&& 2 == 0
      | _ => false

/-- The names that the libraries define, with the library and version, and alone if a request without a version finds them. -/
def provided : HashSet (List Nat × Option (List Nat × List Nat)) :=
  c.link.source.libraries.foldl (init := {}) fun all l => l.symbols.foldl (init := all) fun all y =>
    if !y.defined then all else
      let all := if y.hidden then all else all.insert (letters y.name,none)
      y.version.elim all fun v => all.insert (letters y.name,some (letters l.soname,letters v))

/-- Another name of a variable that the file has a copy of, as the library has it. LLD leaves out its version. It can have the size of storage that the variable
replaces. -/
def alias (row : Nat) (s : View.Symbol) : Bool := (c.view.sites[s.value]?).any fun e => c.view.machine.request e.code == some .copy &&
  (c.view.symbol c.bytes e.row).any fun y => c.link.source.libraries.zipIdx.any fun (l,i) =>
    l.symbols.any fun t => t.defined && letters t.name == y.name && l.symbols.any fun u =>
      u.defined && u.value == t.value && letters u.name == s.name &&
        ((c.view.attributes c.bytes row).any fun (info,_,size) => info % 16 == u.kind && (size == u.size ||
          let room := (c.link.source.replaces i u.value).1
          room != 0 && (size == room || size == max u.size room))) &&
        match s.version with
        | some (library,v) => letters l.soname == library && u.version.any (letters · == v)
        | none => (c.view.tags.lookup 0x6ffffff0).all fun a => c.number (a+2*row) 2 == some 1

/-- The file defines nothing else. A name that it asks for is optional exactly if the inputs can do without it. Else a
library has it, an option lets the link do without it, only a late call that nothing makes and a library ask for it, or a shared object leaves a name without a version to the program. A loader compares names as they are, so a name with `@` finds nothing. Without a loader, the startup code can add the load
address and call resolvers, but not search for a name. -/
def requests : Bool :=
  let nameless := fun (e : SystemLink.Entry) => [some .relative,some .indirect].contains (c.view.machine.request e.code)
  if !c.loaded then c.view.entries.all fun e =>
    -- GNU ld can leave requests for names that nothing uses. They store zero.
    if nameless e then e.row == 0 else (c.view.symbol c.bytes e.row).any (!·.defined) else
  c.view.entries.all (fun e => !nameless e || e.row == 0) &&
  let mine := (exported c.options c.link).foldl (fun s k => (c.places.row[k]?).elim s s.insert) (∅ : HashSet Nat)
  let asked := c.view.entries.foldl (fun s e => s.insert e.row) (∅ : HashSet Nat)
  let index := c.link.source.index
  let provided := c.provided
  -- The loader looks for the names of all others when the program starts.
  let soon := c.view.entries.foldl (fun s e => if c.view.machine.request e.code == some .jump && !c.view.eager then s else s.insert e.row) (∅ : HashSet Nat)
  (List.range (c.places.count-1)).all fun i =>
    let row := i+1
    match c.view.symbol c.bytes row, c.view.attributes c.bytes row with
    | some s, some (info,other,_) =>
      if s.defined then mine.contains row || c.alias row s || c.incidental row s else
      let name := ofLetters s.name
      -- glibc takes a row with a value for a definition if another file looks for the name.
      let given := s.value == 0 || (name :: s.version.toList.map fun (_,v) => name ++ "@" ++ ofLetters v).any fun n =>
        (index[n]?).any fun k => c.plan.function k && c.calls s.value k true
      given && if !asked.contains row then true else
        -- An object can ask for it with its version or without. Without one, it asks for the default version, which can be that of another row.
        let strong := (name :: s.version.toList.map fun (_,v) => name ++ "@" ++ ofLetters v).any fun n =>
          (index[n]?).any fun k => c.link.source.globals[k]!.firm && c.version k == s.version
        let optional := info/16 == 2
        -- GNU ld can keep a PLT entry for `__tls_get_addr` that only a library needs. If nothing calls it, it does no harm. A row with a value would
        -- lead the library to this entry.
        let excused := s.version.isNone && (index[name]?).any fun k =>
          c.link.source.globals[k]!.excused || c.link.source.globals[k]!.wanted && s.value == 0 && !soon.contains row
        -- A loader takes a local or hidden row itself, and doesn't look for the name.
        [1,2].contains (info/16) && other % 4 == 0 && optional != strong && (optional || excused || provided.contains (s.name,s.version) ||
          c.shared && !c.options.defs && s.version.isNone && !s.name.contains 64)
    | _, _ => false

/-- The addresses of exactly `n` records, each of which has the distance to the next one at `link`. The last one has 0 there, where a loader stops. -/
def chain (link : Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => none
  | 1, a => if c.number (a+link) 4 == some 0 then some [a] else none
  | n+2, a => do
    let step ← c.number (a+link) 4
    guard (step != 0)
    return a :: (← chain link (n+1) (a+step))

/-- A loader goes through all records of versions, and through the names in each. The number of each name has a record, and only a name that the file
defines can have one of the file's own versions. glibc looks for each version that the file
needs, also if no name has it, unless the record says that it can be missing. In a name that the file asks for, it ignores the mark for hidden versions
(0x8000), so there the mark would only hide the version from other readers. It refuses packed relocations
if the file doesn't ask for the version of glibc that knows them. Symbol 0 is the empty one, which has to be local. -/
def versioned : Bool :=
  let records := fun (table count link names first last : Nat) => match c.view.tags.lookup table, c.view.tags.lookup count with
    | none, none => true
    | some a, some n => (c.chain link n a).any (·.all fun p => (do c.chain last (← c.number (p+names) 2) (p+(← c.number (p+first) 4))).isSome)
    | _, _ => false
  records 0x6ffffffe 0x6fffffff 12 2 8 12 && records 0x6ffffffc 0x6ffffffd 16 6 12 4 &&
    (c.view.tags.lookup 0x6ffffff0).all (fun t => (List.range c.places.count).all fun row =>
      (c.number (t+2*row) 2).any fun v =>
        let defined := (c.view.symbol c.bytes row).any (·.defined)
        v % 0x8000 ≤ 1 || (c.view.versions.lookup (v % 0x8000)).isSome && (v < 0x8000 || defined) || (c.view.own.lookup (v % 0x8000)).isSome && defined) &&
    (c.view.versions.all fun (i,library,v) => (c.strings 1).contains (some library) &&
      (c.view.optional.contains i || c.link.source.libraries.any fun l => letters l.soname == library && l.versions.any (letters · == v))) &&
    ((c.view.tags.lookup 36).isNone || !(c.strings 1).contains (some (letters "libc.so.6")) ||
      c.view.versions.any fun (_,library,v) => library == letters "libc.so.6" && v == letters "GLIBC_ABI_DT_RELR") &&
    (c.places.count == 0 || (c.view.attributes c.bytes 0).any fun (info,_) => info/16 == 0)

/-- Another definition of the link has the name. -/
def renamed (name : String) : Bool := (c.link.source.index[name]?).any fun k => !(c.place k matches .shared ..)

/-- A dynamic symbol gives the name this address, and glibc finds it. -/
def shows (name : String) (hidden : Bool) (a : Nat) : Bool := (List.range c.places.count).any fun row =>
  c.found row hidden && (c.view.symbol c.bytes row).any fun s => s.defined && s.name == letters name && s.value == a

/-- A copied variable has its address under all names that the library gives it, so that the library uses the copy too.
GNU ld leaves out weak names that the program does not use. For some names the loader finds an earlier library. -/
def aliases : Bool := c.view.entries.all fun e => c.view.machine.request e.code != some .copy ||
  (c.view.symbol c.bytes e.row).any fun s => (List.range c.link.source.libraries.size).all fun i =>
    let l := c.link.source.libraries[i]!
    l.symbols.all fun t =>
      !(t.defined && letters t.name == s.name && s.version == t.version.map fun v => (letters l.soname,letters v)) ||
        l.symbols.all fun u => !(u.defined && u.value == t.value && u.kind ≤ 1 && u.binding == 1) ||
          c.renamed u.name || c.link.source.shadowed i u || c.shows u.name u.hidden s.value

/-- The hash tables find exactly the defined names, and those of functions in libraries to which a program gives an address (`publishes`). A loader also looks for the names of other files here, so a table for no names has to be sound, too. -/
def hashed : Bool := c.view.tags.isEmpty || c.places.count == 0 && (c.view.tags.lookup 4).isNone && (c.view.tags.lookup 0x6ffffef5).isNone || c.view.tags.lookup 11 == some 24 &&
  let symbols := (List.range c.places.count).map (c.view.symbol c.bytes)
  let names := symbols.map fun s => (s.map View.Symbol.name).getD []
  let defined := symbols.zipIdx.filterMap fun (s,i) => if s.any fun y => y.defined || y.value != 0 then some i else none
  defined.isEmpty && (c.view.tags.lookup 4).isNone && (c.view.tags.lookup 0x6ffffef5).isNone || match Dynamic.HashIndex.decodeCounted c.bytes c.view.segments c.view.tags c.places.count with
    | .ok tables => !tables.isEmpty && tables.all (·.valid names defined)
    | .error _ => false

/-- The loader only calls resolvers of the inputs. -/
def resolvers : Bool :=
  let own := HashSet.ofList <| (List.range c.link.source.files.size).flatMap fun f =>
    (List.range c.link.source.files[f]!.symbols.size).filterMap fun j =>
      let k := c.link.key f j
      if c.plan.kind k != 10 then none else match c.place k with
        | .inside g n off => c.home (g,n) off
        | _ => none
  c.view.entries.all fun e => c.view.machine.request e.code != some .indirect || own.contains e.addend

/-! ## Protection -/

/-- The pages that the loader makes read-only when it is done. -/
def sealed : Option (Nat × Nat) := (c.view.segments.find? (·.kind == 0x6474e552)).map fun s =>
  (s.vaddr/4096*4096,(s.vaddr+s.memsz)/4096*4096)

/-- Data that the program only writes before it starts. -/
def settled (d : Contribution) : Bool :=
  let name := outputName d.name
  d.tls || arrays.any (fun a => name == "."++a.1) || [".data.rel.ro",".jcr"].contains name

/-- What the program can write stays writable. With `-z relro` the rest becomes read-only, and without it nothing. -/
def guarded : Bool :=
  let open_ := fun a n => c.sealed.all fun (p,q) => q ≤ p || a+n ≤ p || q ≤ a
  let closed := fun a n => c.sealed.any fun (p,q) => p ≤ a && a+n ≤ q
  if !c.options.relro then c.sealed.isNone else
    let hard := c.options.protect || c.sealed.isSome
    (c.present.all fun (i,base) =>
      let d := c.data i
      d.size == 0 || !d.writes || !whole d || d.zero && d.tls || if settled d then !hard || closed base d.size else open_ base d.size) &&
    -- So do the tables that only the loader fills in. Functions that it binds later need their words.
    (!hard || c.view.segments.all fun s => s.kind != 2 || closed s.vaddr s.memsz) &&
    c.view.entries.all fun e => match c.view.machine.request e.code with
      | some .jump => if c.view.eager then !hard || closed e.site 8 else open_ e.site 8
      | some .slot => !hard || closed e.site 8
      -- The program can write its copy, unless the library itself cannot.
      | some .copy => open_ e.site (c.view.written c.bytes e) || (c.view.symbol c.bytes e.row).any fun y => c.link.source.libraries.any fun l =>
        l.symbols.any fun t => t.defined && letters t.name == y.name && l.readonly.any fun (p,q) => p ≤ t.value && t.value < q
      | _ => true

/-- An object says nothing about the stack. -/
def silent : Bool := c.link.source.files.any fun f => !f.path.startsWith "<" && !f.sections.any (·.name == ".note.GNU-stack")

/-- Segments are mapped in whole pages, and in order. Some kinds can only be there once. -/
def pages : Bool :=
  let loads := c.view.segments.filter (·.kind == 1)
  loads.all (fun s => s.offset % 4096 == s.vaddr % 4096 && s.vaddr+s.memsz ≤ 2^47) &&
  ((loads.zip (loads.drop 1)).all fun (s,t) => alignUp (s.vaddr+s.memsz) 4096 ≤ t.vaddr/4096*4096) &&
  [2,7,0x6474e552].all fun kind => (c.view.segments.filter (·.kind == kind)).length ≤ 1

/-- What the kernel and the startup code read in the program headers. A program finds them in its own memory. -/
def headers : Bool :=
  let o := c.options
  (c.shared || c.view.segments.any fun s => s.kind == 1 && s.offset ≤ Elf.number c.bytes 32 8 &&
    Elf.number c.bytes 32 8 + 56*Elf.number c.bytes 56 2 ≤ s.offset+s.filesz) &&
  (c.silent || c.view.access.any (·.1.kind == 0x6474e551)) &&
  -- glibc takes the load address of a program from this header.
  (c.shared || c.view.kind == 2 || c.view.interp.isNone || c.view.segments.any (·.kind == 6)) &&
  c.view.access.all fun (s,f,align) =>
    (s.kind != 1 || s.memsz == 0 || f &&& 3 != 3 && f &&& 4 != 0) &&
    (s.filesz == 0 || ![2,3,4,6,7,0x6474e550,0x6474e552,0x6474e553].contains s.kind || c.near s.vaddr s.filesz == some s.offset) &&
    (![2,3,4,6,0x6474e550,0x6474e553].contains s.kind || s.filesz == s.memsz) &&
    (s.kind != 6 || s.offset == Elf.number c.bytes 32 8 && 56*Elf.number c.bytes 56 2 ≤ s.filesz) &&
    (s.kind != 7 || s.filesz ≤ s.memsz && align != 0 && s.vaddr % align == 0) &&
    (s.kind != 0x6474e551 || (f &&& 1 == 1) == o.execStack || f &&& 1 == 1 && c.silent) &&
    (s.kind != 0x6474e552 || c.view.access.any fun (t,g,_) => t.kind == 1 && g &&& 2 != 0 && t.vaddr ≤ s.vaddr && s.vaddr+s.memsz ≤ (t.vaddr+t.memsz+4095)/4096*4096)

/-- glibc refuses other alignments of loaded segments. If the image moves, it has to stay a multiple of what each section asks for. Each thread gets no more
memory than all thread-local sections of the inputs need. A linker can keep some that nothing uses. -/
def stepped : Bool := c.view.access.all fun (s,_,align) =>
  (s.kind != 1 || s.memsz == 0 || align % 4096 == 0 && 2^align.log2 == align && s.vaddr % align == s.offset % align &&
    (c.view.kind == 2 || c.present.all fun (i,base) => (c.data i).align ≤ 4096 || base < s.vaddr || s.vaddr+s.memsz ≤ base || align % (c.data i).align == 0)) &&
  (s.kind != 7 || s.memsz ≤ c.link.source.files.foldl (init := align) fun n f => f.sections.foldl (init := n) fun n d =>
    if d.tls then n+d.size+d.align else n)

/-- A program starts at its entry point. Without the symbol, GNU ld starts it at the first code. Some shared objects can be run, too. -/
def enters : Bool := match (c.link.source.index[c.options.entry.getD "_start"]?).map fun k => (k,c.place k) with
  | none | some (_,.missing) => true
  | some (k,.inside ..) => c.begins k c.view.start
  | some (k,_) => c.shared || c.begins k c.view.start

/-! ## The whole -/

/-- Each condition with the part of the file that it is about. -/
def conditions : List (String × Bool) := [
  ("sections",c.sections),("addresses",c.listed),("overlaps",c.apart),("kept sections",c.required),
  ("entry point",c.enters),("constructors",c.startsAndStops),("startup routines",c.routines),("section ranges",c.ranges),
  ("startup tables",c.walked),("names of the linker",c.edges),("startup relocations",c.applied),("written words",c.fillable && c.bindable && c.counted && c.answerable),("GOT words",c.slots),("unwinding",c.unwinds),("stack traces",c.traceable),
  ("dynamic section",c.directory),("dynamic names",c.spelled),("loader flags",c.manners && c.understood && c.anchored),("processor features",c.featured),("exports",c.exports),("dynamic symbols",c.requests && c.versioned),
  ("copied variables",c.aliases),("hash tables",c.hashed),("resolvers",c.resolvers),("protection",c.guarded),
  ("program headers",c.headers && c.stepped),("pages",c.pages)]

end Case

/-- The file is the program at some places, perhaps with sections of the inputs that the program does not need. These are right, too. -/
def Means (p : Selection) (b : ByteArray) : Prop := ∃ (extra : List Section) (w : Places) (f : File),
  p.allows extra = true ∧ File.open b w.startup = .ok f ∧ ∀ c ∈ Case.conditions ⟨p.grown extra,w,f⟩, c.2 = true

/-- The conditions that fail at these places. -/
def failures (p : Selection) (w : Places) (b : ByteArray) (extra : List Section := []) : Result (List String) := do
  let f ← File.open b w.startup
  require (p.allows extra) "sections that do not belong to the program"
  return ((Case.conditions ⟨p.grown extra,w,f⟩).filter (!·.2)).map (·.1)

/-- No failure means that the file is right. So this check, which can get the places from anywhere, is sound. -/
theorem means_of_failures {p : Selection} {w : Places} {b : ByteArray} {extra : List Section} (ok : failures p w b extra = .ok []) : Means p b := by
  unfold failures at ok
  cases h : File.open b w.startup with
  | error => rw [h] at ok; cases ok
  | ok f =>
    rw [h] at ok
    cases allowed : p.allows extra with
    | false => simp [allowed,require,bind,Except.bind] at ok
    | true =>
      simp only [allowed,require,bind,Except.bind,pure,Except.pure,ite_true,Except.ok.injEq,List.map_eq_nil_iff,List.filter_eq_nil_iff] at ok
      exact ⟨extra,w,f,allowed,h,fun c hc => by simpa using ok c hc⟩

end SystemLink.Meaning
