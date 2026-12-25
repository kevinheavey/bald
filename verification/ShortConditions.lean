import SystemLinkMeaning
import ShortProgram
import SystemLinkAdjust

/-! The short description of a correct program follows from the detailed one under some conditions about unwind records, which
[its document](../clanker-docs/short-program.md) lists. Compilers and linkers always meet them, and these functions check that. -/
namespace SystemLink.Meaning.Case
open Std
open Relr
open LinkReference.TlsLower (Form gdForm)
variable (c : Case)

/-- A record names its code by a relocation with the size that its header says. The code is not in a mergeable section. -/
def described (a : Atom) (r : Frames.Record) : Bool := match r.cie with
  | none => true
  | some start => (do
    let encoding ← (Frames.encoding a.data.data start).toOption
    let s ← r.subject.toOption
    let rule ← X86.rule s.code
    return Frames.pointerSize .x86 encoding == some rule.width && 8+2*rule.width ≤ r.size && match c.place (c.link.key a.file s.symbol) with
      | .inside f n _ => !mergeable c.link.source.files[f]!.sections[n]! && !Frames.named c.link.source.files[f]!.sections[n]!
      | _ => true).getD false

/-- In the inputs, a section with unwind records is an ordinary one. It only has addresses and distances, one behind the other. -/
def tidy : Bool := c.program.atoms.all fun a => !Frames.named a.data || match Frames.records a.data with
  | .error _ => false
  | .ok rs => a.data.flags &&& 0x415 == 0 && a.data.kind != 8 && a.data.relocs.all (fun r => [1,2,10,24].contains r.code && 0 ≤ r.addend) &&
    ((List.range (a.data.relocs.size-1)).all fun i => a.data.relocs[i]!.offset < a.data.relocs[i+1]!.offset) && rs.all (c.described a)

/-- The record at `at_` is whole and has a header that is written as usual: the code is a distance of 4 or 8 bytes, and the
last byte of the header's data says so. Nothing changes them at startup. No distance leads to an address that a program can't have. -/
def usual (at_ : Nat) : Bool := (do
  let back ← c.number (at_+4) 4
  guard (back != 0 && back ≤ at_+4)
  let first := at_+4-back
  let size := 4+(← c.number first 4)
  let h ← c.near first size
  let byte := fun d => Elf.number c.bytes (h+d) 1
  let letters ← (List.range 8).find? fun i => byte (9+i) == 0
  let data := 13+letters+byte (13+letters)
  let n ← if byte data == 0x1b then some 4 else if byte data == 0x1c then some 8 else none
  let p ← c.near at_ (8+2*n)
  guard (((at_ : Int)+8+signed n (Elf.number c.bytes (p+8) n)) % 2^64 < 2^63)
  return 14+letters+byte (13+letters) ≤ size && (Frames.encoding c.bytes h).toOption == some (byte data) && c.file.still first size &&
    c.file.still at_ (8+2*n) && back ≤ p+4 && h == p+4-back).getD false

/-- The places of the records from `p` to the end of the list. -/
def trail (stop : Nat) : (fuel p : Nat) → List Nat
  | 0, _ => []
  | fuel+1, p => if stop ≤ p then [] else p :: trail stop fuel (p+4+Elf.number c.bytes p 4)

/-- The addresses at which the startup code of a static program finds unwind records. -/
def lists : List Nat := if !c.options.static then [] else c.present.filterMap fun (i,start) => if Frames.named (c.data i) then some start else none

/-- Nothing changes the records that a program registers, and all of them are usual. -/
def listCalm (start : Nat) : Bool := (do
  let room ← c.view.segments.findSome? fun (s : Mapping.Segment) =>
    if s.kind == 1 && s.vaddr ≤ start && start < s.vaddr+s.filesz then some (s.vaddr+s.filesz-start) else none
  let p ← c.near start room
  let stop ← Unwind.walk .x86 c.bytes room p
  guard (stop ≤ p+room)
  return c.file.still start (stop+4-p) && (c.trail stop room p).all fun u => Elf.number c.bytes (u+4) 4 == 0 || c.usual (start+(u-p))).getD false

/-- The same for the records in the table for a search, and for the table. -/
def tableCalm : Bool := match c.view.unwind c.bytes with
  | none => true
  | some (_,rows) => c.view.segments.all (fun s => s.kind != 0x6474e550 || c.file.still s.vaddr s.filesz) &&
    rows.all fun (_,at_) => c.usual at_

/-- Each key has one value in this list. -/
def oneEach {κ ν : Type} [BEq κ] [Hashable κ] [BEq ν] (all : List (κ × ν)) : Bool :=
  (all.foldl (init := some ({} : HashMap κ ν)) fun seen (k,a) => do
    let seen ← seen
    match seen[k]? with
    | some b => if a == b then some seen else none
    | none => some (seen.insert k a)).isSome

/-- The records of the inputs that an unwinder finds with these rows, and their headers, with their addresses. -/
def shown (rows : Array Unwind.Row) : List ((Nat × Nat) × Nat) := (List.range c.program.atoms.size).flatMap fun i =>
  let a := c.program.atoms[i]!
  if !Frames.named a.data then [] else ((Frames.records a.data).toOption.getD #[]).toList.flatMap fun r => (do
    let start ← r.cie
    let subject ← r.subject.toOption
    let .inside f n off := c.place (c.link.key a.file subject.symbol) | none
    let base ← c.home (f,n) off
    let code := ((base : Int)+subject.addend).toNat
    let size ← (Frames.extent a.data.data (← (Frames.encoding a.data.data start).toOption) (r.start+8)).toOption
    let hit := Unwind.lookup rows code
    guard (size != 0 && rows.size != 0 && hit.1 == code)
    let back ← c.number (hit.2+4) 4
    return [((i,r.start),hit.2),((i,start),hit.2+4-back)] : Option (List ((Nat × Nat) × Nat))).getD []

def allShown : List ((Nat × Nat) × Nat) := (match c.view.unwind c.bytes with | some (_,rows) => c.shown rows | none => []) ++
  c.lists.flatMap fun start => ((c.listing start).map c.shown).getD []

/-- No unwind record of the inputs is in the file twice. -/
def once : Bool := oneEach c.allShown

/-- The first part of a name, as the short description uses it. -/
def stem (name : String) : List Nat := ((letters name).drop 1).takeWhile (· != 46)

/-- If a linker joins a constant with sections that the program writes, then the name of one of these starts alike. -/
def stems : Bool :=
  let written := fun (f : ObjectFile) => (f.sections.toList.filter fun s => s.alloc && s.writes).map (·.name)
  let names : HashSet String := HashSet.ofList ((c.link.source.files.toList.flatMap written).map outputName)
  let stems : HashSet (List Nat) := HashSet.ofList (((c.link.source.files.toList.filter (·.path != "<common>")).flatMap written).map stem)
  (List.range c.program.atoms.size).all fun i => let d := c.data i; d.writes || !names.contains (outputName d.name) || stems.contains (stem d.name)

/-- This name of the linker has no address: it is zero in a program without dynamic section. -/
def nowhere (name : String) (a : Nat) : Bool := a == 0 && (c.view.kind == 2 && name == "_DYNAMIC")

/-- An end of the list of resolvers for the startup code. -/
def vacant (k : Key) : Bool := ["__rela_iplt_start","__rela_iplt_end"].contains (c.label k)

/-! ### References -/

/-- The addend of a reference to this symbol doesn't choose an entry of a mergeable section. -/
def plainly (k : Key) : Bool := c.plan.kind k != 3 || match c.place k with
  | .inside g n _ => !mergeable c.link.source.files[g]!.sections[n]!
  | _ => true

/-- The bytes of the input around a relocation. -/
def before (d : Contribution) (r : Reloc) (n : Nat) : List Nat :=
  if n ≤ r.offset then if r.offset-n+n ≤ d.size then (List.range n).map fun i => Elf.bytes d.data (r.offset-n+i) else [] else []

def after (d : Contribution) (r : Reloc) : List Nat :=
  let n := min 15 (d.size-(r.offset+4))
  if r.offset+4+n ≤ d.size then (List.range n).map fun i => Elf.bytes d.data (r.offset+4+i) else []

/-- The number that code in the place of an access to a thread-local variable has, if this is that code. -/
def value (base : Nat) (r : Reloc) (f : Form) : Option Int := do
  let a := base+r.offset
  guard (f.back ≤ r.offset && c.file.still (a-f.back) f.code.length)
  match f.imm with
  | none => if c.has (a-f.back) f.code then some 0 else none
  | some i =>
    guard (c.has (a-f.back) (f.code.take i) && c.has (a-f.back+i+4) (f.code.drop (i+4)))
    c.displacement (a-f.back+i) 4

/-- The kind of a relocation fits its symbol, as in all code of compilers. A name that nothing defines is weak, code calls a function that can
be missing with the relocation for calls, and only addresses and distances choose an entry of a mergeable section by the addend. -/
def refers (file : Nat) (d : Contribution) (r : Reloc) : Bool :=
  let k := c.link.key file r.symbol
  let y := c.link.source.files[file]!.symbols[r.symbol]!
  let missing := c.place k matches .missing
  let calls := r.offset != 0 && d.code && [0xe8,0xe9].contains (Elf.bytes d.data (r.offset-1)) && r.addend == -4
  let distance := [2,13,15,24].contains r.code
  let size := (c.link.definition k).elim 0 (·.2.size) + r.addend
  r.symbol != 0 && r.symbol < c.link.source.files[file]!.symbols.size &&
  (y.binding != 0 || match y.location with | .inside _ | .absolute => true | _ => false) &&
  (!missing || y.binding == 2) && (y.binding == 2 || (c.places.edge[c.label k]?).all fun a => !c.nowhere (c.label k) a) &&
  (match c.place k with
    | .inside g n off => let s := c.link.source.files[g]!.sections[n]!; s.alloc && off < 2^62 && s.size < 2^62
    | .layout moves => moves
    | _ => true) &&
  (c.plan.kind k != 10 || match c.place k with | .inside g n _ => !mergeable c.link.source.files[g]!.sections[n]! | _ => false) &&
  (![32,33].contains r.code || 0 ≤ size && size < if r.code == 32 then 2^32 else 2^64) &&
  (!distance || !calls || c.plan.kind k != 10 && !missing) &&
  (c.plainly k || [1,2,10,11,12,13,14,15,24,25].contains r.code && !(distance && d.code) && 0 ≤ r.addend) &&
  -- Only a load asks for the list of resolvers, which a program that can move doesn't have.
  (!missing || !c.plan.options.kind.pic || !c.vacant k || [9,41,42,43].contains r.code && Elf.bytes d.data (r.offset-2) != 0xff) &&
  (!threadCode r.code || c.plainly k && c.plan.kind k != 10 && (r.code != 20 || d.code) && (![19,22,34,44,45,50].contains r.code || r.addend == -4))

/-- What the reference leads to is in the file. Only the startup code of a static program refers to unwind records, and to the start of a section. -/
def targets (k : Key) (addend : Int) : Bool := match c.place k with
  | .inside g n off =>
    let d := c.link.source.files[g]!.sections[n]!
    if mergeable d then
      let i := if c.plan.kind k == 3 then ((off : Int)+addend).toNat else off
      let i := if i < d.data.size then i else i-1
      let first := entryStart d i
      ((c.places.spot[((g,n),first)]?).or (c.home (g,n) first)).any (c.keeps d first)
    else c.places.base.contains (g,n) && (!Frames.named d || off == 0 && c.options.static)
  | .layout _ => c.places.edge.contains (c.label k)
  | _ => true

/-- The relocation doesn't refer to unwind records. -/
def apartFrom (file : Nat) (r : Reloc) : Bool := match c.place (c.link.key file r.symbol) with
  | .inside g n _ => !Frames.named c.link.source.files[g]!.sections[n]!
  | _ => true

/-- This relocation is for the call behind an access to a thread-local variable, which the linker replaces together with the access. -/
def follows (d : Contribution) (n : Nat) : Bool := n != 0 && [19,20].contains d.relocs[n-1]!.code

/-- All references of the sections that the file has. -/
def referring : Bool := (List.range c.program.atoms.size).all fun i =>
  let a := c.program.atoms[i]!
  !(Frames.named a.data || c.places.base.contains (a.file,a.data.index)) ||
    let d := c.data i
    (List.range d.relocs.size).all fun n => if follows d n then c.apartFrom a.file d.relocs[n]! else c.refers a.file d d.relocs[n]! &&
      (Frames.named a.data || c.targets (c.link.key a.file d.relocs[n]!.symbol) d.relocs[n]!.addend)

/-- The same for the unwind records that the file has. -/
def recording : Bool := c.allShown.all fun ((i,start),_) => let a := c.program.atoms[i]!
  ((Frames.records a.data).toOption.getD #[]).all fun r => r.start != start || r.relocs.all fun s => c.targets (c.link.key a.file s.symbol) s.addend

/-- What the linker changed in this section. Instructions that it may replace are not data. A static program needs neither the GOT nor a call to find
a thread-local variable at a known distance from the thread pointer. -/
def replaces (base : Nat) (d : Contribution) : Bool := (d.size != 0 && !d.zero || d.relocs.isEmpty) && (List.range d.relocs.size).all fun n =>
  let r := d.relocs[n]!
  let a := base+r.offset
  let next := d.relocs[n+1]?
  (![9,35,41,42,43].contains r.code || !d.writes && !c.writable base d.size && (r.code == 35 || r.offset+4 ≤ d.size)) &&
  (!(r.code == 19 || r.code == 20) || !next.any fun y => [19,20,34,35,45].contains y.code) &&
  (!(r.code == 19 || r.code == 20) || !(3 ≤ r.offset && c.has (a-3) (before d r 3) && c.file.still a 4)) &&
  (r.code != 19 || ((gdForm (before d r 4) (after d r)).or (gdForm (before d r 3) (after d r))).all fun f => (c.value base r f.1).isSome) &&
  (![34,45].contains r.code || let n := if r.code == 34 then 3 else 4
    r.offset < n || !c.has (a-n) (before d r n) && !c.has (a-n) ((before d r n).set (n-2) 0x8b)) &&
  (r.code != 35 || !c.has a [0xff,0x10])

/-- Where the offsets in the block of thread-local variables count from, if code of this section finds that place. -/
def starts (base file : Nat) (d : Contribution) : Option (List (Option Nat)) :=
  ((List.range d.relocs.size).filter fun n => let r := d.relocs[n]!; r.code == 20 || [34,45].contains r.code && c.label (c.link.key file r.symbol) == moduleBase).mapM
    fun n => (c.access base file d d.relocs[n]! d.relocs[n+1]? none).map (·.start)

/-- They count from the start of the block or from its end, and the name for that place agrees. -/
def counts (base file : Nat) (d : Contribution) : Bool := (c.starts base file d).any fun all =>
  let start := all.headD none
  start.all (fun a => c.view.template.isSome && (a == c.block.1 || a == c.block.2)) && (d.code || start.isNone) && d.relocs.all fun r => let k := c.link.key file r.symbol
    c.label k != moduleBase || c.view.template.isSome && c.place k matches .layout _ && c.places.edge[moduleBase]? == some (if d.code then start.getD c.block.2 else c.block.1)

def replacing : Bool := c.present.all fun (i,base) => let d := c.data i
  !whole d || c.replaces base d && c.counts base c.program.atoms[i]!.file d

/-- A program with resolvers for its startup code has code that asks for the list of them. -/
def requested : Bool := c.view.kind != 2 || c.view.entries.isEmpty || c.present.any fun (i,_) =>
  let d := c.data i
  whole d && (List.range d.relocs.size).any fun n => !follows d n && let k := c.link.key c.program.atoms[i]!.file d.relocs[n]!.symbol
    c.label k == "__rela_iplt_start" && c.place k matches .layout _

/-- One address of an indirect function in the file has one PLT entry. -/
def entries : Bool := oneEach <| (List.range c.link.source.files.size).flatMap fun f => (List.range c.link.source.files[f]!.symbols.size).filterMap fun n =>
    let k := c.link.key f n
    if c.plan.kind k != 10 then none else match c.place k with
      | .inside g s off => (c.home (g,s) off).map fun a => (a,c.places.spot[((g,s),off)]?)
      | _ => none

/-! ### Names and sections of the inputs -/

/-- Some file has a section with this name for memory. -/
def titles : HashSet String := HashSet.ofList (c.link.source.files.toList.flatMap fun f => (f.sections.toList.filter (·.alloc)).map (·.name))

/-- COMMON storage is for variables. The inputs define none of the names that the linker always sets, and refer to no name of the linker that the short
description doesn't know. -/
def titled : Bool :=
  let all := c.titles
  c.link.source.files.all fun f => f.symbols.all fun y =>
    (y.location != .common || y.kind == 1 && y.value != 0) && (y.binding == 0 || !(y.location != .undefined && (Resolved.assignedNames).contains y.name) &&
      !["__GNU_EH_FRAME_HDR","__rel_iplt_start","__rel_iplt_end","__tdata_start"].contains y.name && (Live.Graph.bounds y.name).all fun s => !all.contains s || Resolved.identifier s)

/-- Sections with constants that linkers merge are ordinary data without references. -/
def flat : Bool := c.link.source.files.all fun f => f.sections.all fun s =>
  (s.alloc || !Frames.named s) && (!s.alloc || !mergeable s || s.flags &&& 0x405 == 0 && s.kind != 0 && s.kind != 8 && s.stride != 0 && s.relocs.isEmpty && s.data.size == s.size &&
    !Frames.named s && s.name != ".ctors" && s.name != ".dtors" && !s.name.startsWith ".ctors." && !s.name.startsWith ".dtors.")

/-- Each section for memory has a type, and an old list of constructors consists of words. -/
def typed : Bool := c.link.source.files.all fun f => f.sections.all fun s =>
  !s.alloc || s.kind != 0 && (!backwards s || !s.code && s.kind != 8 && s.size % 8 == 0)

/-- The program has a table of the sections with this name: constructors, startup routines, or those between `__start_x` and `__stop_x`. -/
def tabled (d : Contribution) : Bool := Live.implicit d || outputName d.name == ".preinit_array" || c.places.edge.contains ("__start_"++d.name) || c.places.edge.contains ("__stop_"++d.name)

/-- No section is missing that has to be there: any without `--gc-sections`, and those of tables and unwind records. Linkers make notes of their own
for two names. -/
def complete : Bool :=
  let known := c.program.sections
  let source := c.link.source
  oneEach ((List.range c.program.atoms.size).map fun i => ((c.program.atoms[i]!.file,c.program.atoms[i]!.data.index),i)) &&
  c.places.spot.toList.all (fun ((s,_),_) => known.contains s) &&
  (List.range source.files.size).all (fun f => (List.range source.files[f]!.sections.size).all fun n => let d := source.files[f]!.sections[n]!
    !Live.candidate source f n || d.size == 0 && !Frames.named d || [".note.gnu.property",".note.gnu.build-id",".sframe"].contains d.name || known.contains (f,n) ||
      c.options.gc && !c.tabled d && !Frames.named d)

/-- The program has an entry symbol, which is in an ordinary section. -/
def entered : Bool := (c.link.source.index[c.options.entry.getD "_start"]?).any fun k => match c.place k with
  | .inside g n _ => !mergeable c.link.source.files[g]!.sections[n]!
  | _ => false

/-- The parts of a table: they are not merged, in the order of the file, and both descriptions read the same priority. -/
def lined : Bool :=
  let all := c.program.atoms.toList.filter fun a => c.tabled c.link.source.files[a.file]!.sections[a.data.index]!
  all.all (fun a => !mergeable a.data) &&
  ((all.zip (all.drop 1)).all fun (a,b) => a.file < b.file || a.file == b.file && a.data.index < b.data.index) &&
  all.all fun a => [".init_array",".fini_array",".preinit_array"].all fun name => outputName a.data.name != name ||
    SystemLink.priority a.data.name == Short.priority (Short.ascii name) (letters a.data.name)

/-- A name like `__start_x` comes with its other end. -/
def paired : Bool :=
  (["preinit_array","init_array","fini_array"].all fun f => c.places.edge.contains ("__"++f++"_start") == c.places.edge.contains ("__"++f++"_end")) &&
  c.places.edge.toList.all fun (name,_) => (Live.Graph.bounds name).all fun s => Resolved.identifier s &&
    c.places.edge.contains ("__start_"++s) && c.places.edge.contains ("__stop_"++s) && (c.link.source.index["__start_"++s]?).any fun k => c.place k matches .layout _

/-- No resolver writes between the parts of a startup routine or where the program finds its own headers. -/
def untouched : Bool :=
  ([".init",".fini"].all fun name => (c.parts (·.name == name)).all fun parts => (parts.zip (parts.drop 1)).all fun ((i,a),(_,b)) =>
    c.file.still (a+(c.data i).size) (b-(a+(c.data i).size))) &&
  ["__ehdr_start","__executable_start"].all fun name => (c.places.edge[name]?).all fun a =>
    c.file.still a 64 && c.file.still (a+Elf.number c.bytes 32 8) (56*Elf.number c.bytes 56 2)

/-- Only an empty section with unwind records has an address of its own, which the startup code refers to. -/
def marked : Bool := (List.range c.program.atoms.size).all (fun i => let d := c.program.atoms[i]!.data
    !Frames.named d || (d.size != 0 || d.relocs.isEmpty) && d.relocs.all fun r => let file := c.program.atoms[i]!.file
      c.label (c.link.key file r.symbol) != moduleBase && c.apartFrom file r) &&
  c.present.all fun (i,_) => !Frames.named c.program.atoms[i]!.data || c.program.atoms[i]!.data.size == 0 && c.program.atoms[i]!.data.relocs.isEmpty

/-- The kernel accepts the addresses of the file, and nothing in the program has a larger one. A program that can move has no list of resolvers. -/
def low : Bool := (c.view.segments.all fun s => s.kind != 1 || (c.view.kind != 2 || 0x10000 ≤ s.vaddr) && s.vaddr+s.memsz ≤ 2^46) &&
  c.places.base.toList.all (·.2 ≤ 2^46) && c.places.edge.toList.all (·.2 ≤ 2^46) &&
  (!c.plan.options.kind.pic || c.view.kind != 2 && ["__rela_iplt_start","__rela_iplt_end"].all fun name => (c.places.edge[name]?).isNone)

/-- The startup code of a program at a fixed address finds a list of resolvers, which can be empty. Nothing else is in the list. -/
def started : Bool := c.view.kind != 2 || c.places.startup.any fun (a,b) => b-a == 24*c.view.entries.length

/-- A program that can be anywhere applies its own relocations, which only move words or call resolvers and write where the program can. Its parts
have alignments for which the kernel's choice of an address is right. -/
def movable : Bool := c.view.kind == 2 ||
  c.places.startup.isNone && !c.view.tags.isEmpty && (c.view.entries.all fun e => [8,37].contains e.code && c.view.allows 2 e.site 8) &&
  (c.link.source.files.all fun f => f.sections.all fun s => !s.alloc || 2^21 % max 1 s.align == 0) &&
  (c.present.all fun (i,_) => 2^21 % max 1 (c.data i).align == 0) && (c.view.access.all fun (s,_,align) => s.kind != 7 || 2^21 % max 1 align == 0) &&
  -- Code that counts from the GOT asks for its address.
  (c.places.edge.contains "_GLOBAL_OFFSET_TABLE_" || c.present.all fun (i,_) => (c.data i).relocs.all fun r => ![3,25,27,30,31].contains r.code)

/-- The conditions for any program or shared object. -/
def ordinary : List (String × Bool) := [("tidy",c.tidy),("list",c.lists.all c.listCalm),("table",c.tableCalm),("once",c.once),("joined",c.stems)]

/-- Those for a program without a loader. -/
def alone : List (String × Bool) := [("startup",c.started),("moves",c.movable),("addresses",c.low),("libraries",c.link.source.libraries.isEmpty),("entry",c.entered),("references",c.referring),("records",c.recording),("replaced code",c.replacing),("resolvers",c.requested),("indirect functions",c.entries),("names",c.titled),
  ("constants",c.flat),("types",c.typed),("complete",c.complete),("tables",c.lined),("ends of tables",c.paired),("untouched",c.untouched),("marked",c.marked)]

/-- The conditions that the file or its inputs break. The theorem is not about commands that allow missing names. -/
def unusual : List String := ((c.ordinary ++ if c.loaded || c.options.tolerant || !c.options.ignored.isEmpty then [] else c.alone).filter (!·.2)).map (·.1)

end SystemLink.Meaning.Case
