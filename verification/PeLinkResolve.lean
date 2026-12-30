import PeLinkInput
import CoreLinkWalk
import CoreLinkCommand

/-! Choose the files that take part and one definition for each global name.
The core keeps the table and loads library members when names ask for them. This
module says what COFF symbols offer, how COMDAT groups compete and in which order
files are read, which is LLD's. -/
namespace PeLink
open CoreLink
open Std

/-- Whether other files can see the symbol. -/
def Symbol.isGlobal (s : Symbol) : Bool := s.storage == 2 || s.storage == 105

/-- What competes for a name. -/
inductive Claim where
  | regular
  /-- The leader of a COMDAT group, with what its selection compares. -/
  | comdat (selection : Selection) (data : ByteArray) (size length : Nat)
  | common (size : Nat)
  | absolute (value : Nat)
  /-- From a short import record. -/
  | imported
  /-- A weak external, which stands for its fallback. That has a name if other files can see it, and is `null` for a name that
  only this file can do without. `search` is IMAGE_WEAK_EXTERN_*. -/
  | fallback (name : Option String) (null : Bool) (search : Nat)
  deriving Inhabited

/-- The second fallback of a name. -/
def WeakRule.join (rule : WeakRule) (name : String) (old new : Option String × Bool × Nat) : Result Bool :=
  let same := old.1.isSome && old.1 == new.1
  let clash := .error s!"duplicate symbol {name}"
  match rule with
  | .first => .ok false
  | .defined => .ok (old.2.1 && !new.2.1)
  | .single => if same || new.2.2 == 4 then .ok false else if old.2.2 == 4 then .ok true else clash
  | .alias => if new.2.2 != 3 then .ok false else if old.2.2 == 4 then .ok true else if same then .ok false else clash

/-- The first definition stands unless the newcomer is a larger tentative one or, except for GNU ld, a larger member of
a `largest` group. Anything defined beats tentative
storage, and an object's own definition beats an import. Every other
definition beats a fallback, but as in LLD none is loaded from a library
once there is a fallback. -/
def Claim.join (rule : WeakRule) : Join Claim := fun name old new =>
  let clash := .error s!"duplicate symbol {name}"
  match old, new with
  | .fallback a b c, .fallback d e f => do
    let replace ← rule.join name (a,b,c) (d,e,f)
    return (replace,if replace then new else old)
  | _, .fallback .. => .ok (false,old)
  | .fallback .., _ => .ok (true,new)
  | .comdat s a n k, .comdat t b m l =>
    -- GNU ld keeps the first copy, and only warns if they differ.
    if rule == .first then if [s,t].contains .noDuplicates then clash else .ok (false,old) else
    -- Clang lets a group of the C++ library be any copy, where GCC asks for equal sizes. LLD allows that only with MinGW.
    let mixed := [s,t].contains .any && ([s,t].contains .largest || rule == .defined && [s,t].contains .sameSize)
    if s != t && !mixed then .error s!"COMDAT groups of {name} disagree" else
    match s, t with
    | .noDuplicates, _ => clash
    | .sameSize, _ | _, .sameSize => if n == m || rule == .defined && k == l then .ok (false,old) else clash
    | .exactMatch, _ => if n == m && a == b then .ok (false,old) else clash
    -- As in LLD, a copy that wins this way has the rule `largest` from then on. One that stays has its own.
    | .largest, _ | _, .largest => .ok (n < m,if n < m then .comdat .largest b m l else old)
    | .newest, _ => .error s!"COMDAT group of {name} asks for the newest file"
    | _, _ => .ok (false,old)
  | .common n, .common m => .ok (n < m,if n < m then new else old)
  | .common _, .imported | .imported, .imported => .ok (false,old)
  | .common _, _ => .ok (true,new)
  | _, .common _ => .ok (false,old)
  | .absolute a, .absolute b => if a == b then .ok (false,old) else clash
  | .imported, _ => .ok (true,new)
  | _, .imported => .ok (false,old)
  | _, _ => clash

/-- The same, but where two definitions contradict each other the first one stands. -/
def Claim.lax (rule : WeakRule) : Join Claim := fun name old new =>
  match Claim.join rule name old new with
  | .ok x => .ok x
  | .error _ => .ok (false,old)

/-- The section whose group the symbol leads. -/
def ObjectFile.leads (o : ObjectFile) (k : Nat) : Option Comdat :=
  match (o.symbols[k]!).location with
  | .inside n => ((o.sections[n]?).bind (·.comdat)).filter (·.leader == some k)
  | _ => none

/-- What a group competes with. -/
def ObjectFile.copy (o : ObjectFile) (n : Nat) (c : Comdat) : Claim := let x := o.sections[n]!; .comdat c.selection x.data x.size c.length

/-- Sections of groups that lose to the copy of an earlier file. -/
def ObjectFile.losers (o : ObjectFile) (join : Join Claim) (t : Table Claim) : HashSet Nat := Id.run do
  let mut out := {}
  for n in [:o.sections.size] do
    if let some c := o.sections[n]!.comdat then
      if let some k := c.leader then
        let s := o.symbols[k]!
        if s.isGlobal && ((t.find? s.name).bind (·.chosen)).any (fun d => d.claim matches .comdat .. && !(join s.name d.claim (o.copy n c) matches .ok (true,_))) then
          out := out.insert n
  return out

/-- What a symbol offers to other files. A leader always competes, so that
the groups are compared. The other symbols of a losing group do not. -/
def ObjectFile.offer (o : ObjectFile) (lost : HashSet Nat) (k : Nat) : Option (Offer Claim) := do
  let s ← o.symbols[k]?
  if !s.isGlobal then none else
  match s.location with
  | .undefined => match s.weak with
    | some w =>
      let t := o.symbols[w.fallback]!
      some ⟨s.name,k,.fallback (if t.isGlobal then some t.name else none) (t.location == .absolute && t.value == 0) w.search⟩
    | none => none
  | .absolute => some ⟨s.name,k,.absolute s.value⟩
  | .common => some ⟨s.name,k,.common s.value⟩
  | .debug => none
  | .inside n =>
    if let some c := o.leads k then
      some ⟨s.name,k,o.copy n c⟩
    else if lost.contains n then none else some ⟨s.name,k,.regular⟩

/-- Whether a symbol needs a definition from elsewhere. -/
def Symbol.needs (s : Symbol) : Bool := s.isGlobal && s.location == .undefined && s.weak.isNone

def ObjectFile.summary (o : ObjectFile) (lost : HashSet Nat) : Summary Claim :=
  let rows := List.range o.symbols.size
  ⟨o.path,(rows.filterMap (o.offer lost)).toArray,(rows.filterMap fun k =>
    (o.symbols[k]?.filter Symbol.needs).map fun s => ⟨s.name,k,true,true⟩).toArray⟩

/-- The words of the object's `.drectve` section. LLD obeys only the last of several and GNU ld only the first.
LLD skips empty words, which quotation marks can give. -/
def ObjectFile.words (o : ObjectFile) (bfd : Bool := false) : List String :=
  (((if bfd then o.directives.head? else o.directives.getLast?).map Command.splitWindows).getD []).filter (· != "")

/-- What a word of a `.drectve` text gives for an option. -/
def valueOf (option arg : String) : Option String :=
  let size := option.length+2
  if [s!"/{option}:",s!"-{option}:"].contains (arg.take size).toString.toLower then some (arg.drop size).toString else none

/-- What the object's `.drectve` text gives for an option. -/
def ObjectFile.values (o : ObjectFile) (option : String) : List String :=
  o.words.filterMap (valueOf option)

/-- Give a library name from a directive its extension. -/
def withLib (name : String) : String := if (name.splitOn ".").length > 1 then name else name ++ ".lib"

/-- Whether a link leaves out a library. `none` bans all. -/
def leavesOut (banned : List (Option String)) (name : String) : Bool :=
  banned.any (·.all fun b => (withLib b).toLower == (withLib name).toLower)

/-- One word of a `.drectve` text: a file asks for a library, or bans one from there on. -/
def askLibrary (s : List String × List (Option String)) (arg : String) : List String × List (Option String) :=
  match valueOf "defaultlib" arg with
  | some v => if leavesOut s.2 v then s else (s.1 ++ [v],s.2)
  | none => (s.1,s.2 ++ (valueOf "nodefaultlib" arg).toList.map some)

/-- The libraries that an object asks for, and what is banned after it. -/
def ObjectFile.libraries (o : ObjectFile) (banned : List (Option String)) : List String × List (Option String) :=
  o.words.foldl askLibrary ([],banned)

/-- Row 0 is the address slot and row 1 the function or constant itself. -/
def ImportFile.summary (i : ImportFile) : Summary Claim :=
  let slot : Offer Claim := ⟨"__imp_" ++ i.symbol,0,.imported⟩
  ⟨i.path,if i.kind == .data then #[slot] else #[slot,⟨i.symbol,1,.imported⟩],#[]⟩

/-- A file of the link. -/
inductive Loaded where
  | object (file : ObjectFile)
  | import (file : ImportFile)
  deriving Inhabited

/-- The files chosen so far, numbered as in the table. -/
structure Resolved where
  table : Table Claim := {}
  files : Array Loaded := #[]
  /-- Names that the command line or a file asks for. -/
  roots : List String := []
  /-- The files that give a name of a DLL's data the place of its import slot. -/
  automatic : HashSet Nat := {}
  /-- Go on after definitions that contradict each other. No linker does so without an option for it, but
  it shows what the files of such a link are. -/
  lax : Bool := false
  weaks : WeakRule := .first
  /-- The first file is the linker's, and its names come last. See `Resolved.begin`. -/
  own : Bool := false
  /-- The libraries that files or the command line have asked for, by the names there. -/
  wanted : List String := []
  deriving Inhabited

namespace Resolved

def join (r : Resolved) : Join Claim := if r.lax then Claim.lax r.weaks else Claim.join r.weaks

def ask (r : Resolved) (names : List String) : Result Resolved := do
  return {r with table := ← r.table.need (names.map fun name => ⟨name,0,true,true⟩), roots := names ++ r.roots}

def load (r : Resolved) : Input → Result Resolved
  | .object f => do
    let table ← r.table.add r.join (f.summary (f.losers r.join r.table))
    ask {r with table, files := r.files.push (.object f)} (f.values "include")
  | .import f => return {r with table := ← r.table.add r.join f.summary, files := r.files.push (.import f)}
  | .other path reason => .error s!"{path}: {reason}"
  | .archive path .. => .error s!"{path}: a library inside another library"

/-- Names that always mean what the linker makes. They are lists that it has to know. For the others a definition in a file counts, but
see `headers`. -/
def lists : List String :=
  ["__CTOR_LIST__","___CTOR_LIST__","__DTOR_LIST__","___DTOR_LIST__","__RUNTIME_PSEUDO_RELOC_LIST__","___RUNTIME_PSEUDO_RELOC_LIST__",
   "__RUNTIME_PSEUDO_RELOC_LIST_END__","___RUNTIME_PSEUDO_RELOC_LIST_END__"]

/-- GNU ld also has these before it reads any file, so they mean its own and it asks no library for them. -/
def headers : List String := ["__ImageBase","___ImageBase","__image_base__"]

/-- Whether the linker's own file has one of `headers`, which is spelled differently on i386. -/
def headed (r : Resolved) (name : String) : Bool :=
  headers.contains name && r.files[0]?.any fun
    | .object o => o.symbols.any (·.name == name)
    | .import _ => false

/-- Take the linker's own file into the link, without these of its names. Libraries are asked for them all the same, and files can define them. -/
def begin (r : Resolved) (o : ObjectFile) (late : String → Bool := fun _ => true) : Result Resolved := do
  let s := o.summary {}
  return {r with table := ← r.table.add r.join {s with offers := s.offers.filter (!late ·.name)}, files := r.files.push (.object o), own := true}

/-- What the linker's file, which is the first, says of a name. -/
def give (rule : WeakRule) (x : Offer Claim) (g : Global Claim) : Result (Global Claim) :=
  .ok (if g.chosen.isNone || (lists.contains x.name || rule == .first && headers.contains x.name) then {g with chosen := some ⟨0,x.symbol,x.claim⟩} else g)

/-- Give the linker's own file its names, when all others are read. -/
def finish (r : Resolved) (o : ObjectFile) : Result Resolved := do
  return {r with table := ← (o.summary {}).offers.toList.foldlM (fun t x => t.put x.name (give r.weaks x)) r.table}

end Resolved

/-- `/alternatename:A=B`: `A` means `B` when no file defines it. -/
def alternate (names : String × String) : ObjectFile :=
  ⟨s!"</alternatename:{names.1}={names.2}>",none,#[],
    #[⟨names.1,.undefined,0,105,false,some ⟨1,3⟩⟩,⟨names.2,.undefined,0,2,false,none⟩],[],0,#[]⟩

/-- MinGW code can use data of a DLL without saying that it is imported. The
name then means the slot for its address, and the runtime corrects each use
of it. See `Plan.corrections`. -/
def automatic (name : String) : ObjectFile :=
  {alternate (name,"__imp_" ++ name) with path := s!"<automatic import of {name}>"}

/-- `__imp_NAME` for a function or variable that is not imported after all:
a slot that holds its address. -/
def localImport (m : Machine) (name : String) : ObjectFile :=
  -- The IMAGE_REL_* type of a pointer.
  let kind := match m with
    | .x64 => 1
    | .i386 => 6
    | .arm64 => 14
  let w := m.width
  ⟨s!"<import of {name}>",none,
    #[⟨".rdata",0x40001040,some w,w,CoreLink.le w 0,#[{ offset := 0, kind, target := 1 }],some ⟨.noDuplicates,some 0,w,0⟩⟩],
    #[⟨"__imp_" ++ name,.inside 0,0,2,false,none⟩,⟨name,.undefined,0,2,false,none⟩],[],0,#[]⟩

/-- What a link consists of. -/
structure Request where
  inputs : List Input
  /-- The linker's own file. It becomes the first. -/
  own : Option ObjectFile := none
  /-- Names that are asked for before any file is read. -/
  includes : List String := []
  /-- Libraries that files ask for with `/defaultlib:`, and the position here for
  each spelling. A name without a position asks for nothing. -/
  libraries : List Input := []
  positions : HashMap String Nat := {}
  /-- Those that the command line asks for. They come after all inputs. -/
  defaults : List String := []
  /-- Those that the command line leaves out. `none` stands for all. -/
  banned : List (Option String) := []
  /-- Names that are asked for when all that has been read. -/
  entry : List String := []
  /-- Names that are asked for only if a library has them, again and again until all is read. -/
  offered : List String := []
  /-- `/alternatename:` on the command line. -/
  alternates : List (String × String) := []
  /-- Names that can mean the same function under another calling convention. -/
  guessed : String → Bool := fun _ => false
  /-- Import data that no file defines, if a library has it. -/
  automatic : Bool := false
  target : Machine := .x64
  /-- As in `Resolved`. -/
  lax : Bool := false
  weaks : WeakRule := .first
  /-- Names that no library member is loaded for. -/
  skips : List String := []
  deriving Inhabited

/-- LLD keeps a queue. Its work is done in order, and a library member goes
to the end when a name asks for it. -/
inductive Task where
  | load (file : Input)
  /-- A library is read: the names of its symbol index, each with a member. -/
  | offer (rows : List (String × Nat))
  | ask (names : List String)
  | libraries (names : List String)
  /-- Those of the names that a library has. -/
  | offered (names : List String)
  /-- `/alternatename:` for the names that are still missing and whose alternate is there. -/
  | ready
  /-- The same where only a chain of alternates leads to something that is there. -/
  | chains
  /-- Other calling conventions for the names that are still missing. -/
  | guesses
  /-- Import the data that is still missing. -/
  | automatic
  /-- Give the linker's own file its names. -/
  | own
  /-- Make slots for the definitions that only imports are missing of. -/
  | locals

structure Choosing where
  resolved : Resolved := {}
  suppliers : Suppliers := {}
  /-- Members of the pool that stand for a whole library. -/
  libraries : HashMap String Nat := {}
  /-- What no file can ask for any more. -/
  banned : List (Option String) := []
  alternates : List (String × String) := []
  /-- These are as in `Request`. -/
  guessed : String → Bool := fun _ => false
  automatic : Bool := false
  target : Machine := .x64

/-- `s` is `name` with the size of the arguments, as i386 `__stdcall`
functions have it. -/
def isStdcall (name s : String) : Bool :=
  s.startsWith (name ++ "@") && ((s.drop (name.length+1)).toString.toNat?).isSome

namespace Choosing

def load (c : Choosing) (x : Input) : Result (Choosing × List Nat) := do
  let r ← c.resolved.load x
  let asks := fun names => names.flatMap (r.table.supplier c.suppliers)
  match x with
  | .object o =>
    let (names,banned) := o.libraries c.banned
    let c := {c with resolved := {r with wanted := r.wanted ++ names}, banned, alternates := c.alternates ++ (o.values "alternatename").filterMap equation}
    return (c,asks ((o.symbols.filter Symbol.needs).toList.map (·.name)) ++ asks (o.values "include") ++
      names.filterMap (c.libraries[·]?))
  | _ => return ({c with resolved := r},[])

/-- LLD goes through these names in order. -/
def substitute (c : Choosing) : List (String × String) → Result (Choosing × List Nat)
  | [] => .ok (c,[])
  | a::as => do
    if c.resolved.table.missing a.1 then
      let (c,asked) ← c.load (.object (alternate a))
      let (c,more) ← c.substitute as
      return (c,asked ++ more)
    else c.substitute as

/-- What a missing i386 name stands for if only the calling convention is
wrong: `_f` for `_f@8` and `@f@8`, or the other way around `_f@8` for `_f`. -/
def guess (c : Choosing) (name : String) : Option String :=
  match (name.drop 1).toString.splitOn "@" with
  | [_] => ((c.resolved.table.globals.toList.filterMap fun g => if g.chosen.isSome then some g.name else none) ++
      c.suppliers.keys).filter (fun s => isStdcall name s || isStdcall ("@" ++ (name.drop 1).toString) s) |>.min?
  | base::_ =>
    let plain := "_" ++ base
    let known := c.suppliers.contains plain || ((c.resolved.table.find? plain).bind (·.chosen)).isSome
    if known then some plain else none
  | [] => none

/-- The guesses for all names that are still missing. -/
def guesses (c : Choosing) : List (String × String) :=
  (c.resolved.table.undefined.filter c.guessed).filterMap fun name => (c.guess name).map (name,·)

/-- Whether a name has a meaning, or a library that was read can give it one. -/
def offers (c : Choosing) (name : String) : Bool :=
  c.suppliers.contains name || ((c.resolved.table.find? name).bind (·.chosen)).isSome

/-- `substitute` for the names whose alternate is `there`, unless a library has the name itself, whose member waits to be loaded. LLD tries the others
again when more has been read, since a library that comes later can define the name itself. -/
def substituteReady (there : Choosing → String → Bool) (c : Choosing) : List (String × String) → Result (Choosing × List Nat)
  | [] => .ok (c,[])
  | a::as => do
    if c.resolved.table.missing a.1 && !c.suppliers.contains a.1 && there c a.2 then
      let (c,asked) ← c.load (.object (alternate a))
      let (c,more) ← c.substituteReady there as
      return (c,asked ++ more)
    else c.substituteReady there as

/-- Load one more file for each of these names. -/
def supply (c : Choosing) (file : String → ObjectFile) : List String → Result (Choosing × List Nat)
  | [] => .ok (c,[])
  | n::ns => do
    let (c,asked) ← c.load (.object (file n))
    let (c,more) ← c.supply file ns
    return (c,asked ++ more)

/-- The missing names that have an import slot, or can get one from a library. -/
def importable (c : Choosing) : List String :=
  if c.automatic then c.resolved.table.undefined.filter fun name =>
    let slot := "__imp_" ++ name
    ((c.resolved.table.find? slot).bind (·.chosen)).isSome || c.suppliers.contains slot
  else []

/-- The names whose definition is here but is needed through a slot. -/
def slotless (c : Choosing) : List String :=
  c.resolved.table.undefined.filterMap fun slot =>
    if slot.startsWith "__imp_" then
      let name := (slot.drop 6).toString
      if ((c.resolved.table.find? name).bind (·.chosen)).isSome then some name else none
    else none

/-- LLD goes through alternates by name. A name has one. -/
def sorted (c : Choosing) : Result (List (String × String)) := do
  let l := c.alternates.mergeSort fun a b => !decide (b.1 < a.1)
  if let some (a,b) := (l.zip l.tail).find? fun (a,b) => a.1 == b.1 && a.2 != b.2 then throw s!"conflicting /alternatename for {a.1}: {a.2} and {b.2}"
  return l

/-- Whether the alternates of a name lead to something that is there. The first one of a name counts. -/
def leads (c : Choosing) : Nat → String → Bool
  | 0, _ => false
  | fuel+1, name => c.offers name || (c.alternates.find? (·.1 == name)).any (c.leads fuel ·.2)

/-- Ask for names, and say which members have them. -/
def ask (c : Choosing) (names : List String) : Result (Choosing × List Nat) := do
  let r ← c.resolved.ask names
  return ({c with resolved := r},names.flatMap (r.table.supplier c.suppliers))

def step (c : Choosing) : Task → Result (Choosing × List Nat)
  | .load x => c.load x
  | .offer rows =>
    let (suppliers,asked) := c.resolved.table.offer c.suppliers rows
    .ok ({c with suppliers},asked)
  | .ask names => c.ask names
  | .libraries names =>
    let names := names.filter (!leavesOut c.banned ·)
    .ok ({c with resolved := {c.resolved with wanted := c.resolved.wanted ++ names}},names.filterMap (c.libraries[·]?))
  | .offered names => c.ask (names.filter c.suppliers.contains)
  | .ready => do c.substituteReady offers (← c.sorted)
  -- No chain of different names is longer.
  | .chains => do c.substituteReady (fun c => c.leads (c.alternates.length+1)) (← c.sorted)
  | .guesses => c.substitute c.guesses
  | .automatic =>
    let names := c.importable
    let files := (List.range names.length).map (c.resolved.files.size+·)
    {c with resolved := {c.resolved with automatic := c.resolved.automatic.insertMany files}}.supply PeLink.automatic names
  | .own => match c.resolved.own, c.resolved.files[0]? with
    | true, some (Loaded.object o) => do return ({c with resolved := ← c.resolved.finish o},[])
    | _, _ => .ok (c,[])
  | .locals => c.supply (localImport c.target) c.slotless

def walk : Walk Choosing Task := ⟨step,false⟩

/-- `work` waits while names get their alternates and `offered` names are asked for. Then all of it is done. LLD repeats this until nothing is left
to do, and leaves a name undefined if only a chain of alternates would help it. Here such chains come last, as `link.exe` and Bald follow them.

A name can get its meaning from a member that brings alternates of its own. -/
def settle (offered : List String) : Nat → Bool → Choosing → Pool Task → List Task → Result Resolved
  | 0, _, _, _, _ => .error "files keep adding alternate names"
  | fuel+1, last, c, pool, work => do
    let (d,asked) ← c.step (if last then .chains else .ready)
    let new := d.resolved.files.size != c.resolved.files.size
    if last && !new then return (← walk.run d pool [.own,.locals]).1.resolved
    let (d,more) ← d.step (.offered offered)
    let (pool,todo) := pool.take (asked ++ more)
    let todo := work ++ todo
    if new || !todo.isEmpty then
      let (d,pool) ← walk.run d pool todo
      return ← settle offered fuel (last && !d.automatic && d.guesses.isEmpty) d pool []
    let (e,pool) ← walk.run d pool [.guesses,.automatic]
    settle offered fuel (e.resolved.files.size == d.resolved.files.size) e pool []

end Choosing

/-- The names by which a library's index lists a member. -/
def Input.names : Input → List String
  | .object f => (f.summary {}).offers.toList.map (·.name)
  | .import f => f.summary.offers.toList.map (·.name)
  | _ => []

/-- Put the members of a library into the pool. Gives the work of reading the input. -/
def Input.shelve (pool : Pool Task) (skips : List String := []) : Input → Pool Task × List Task
  | .archive _ members whole sorted =>
    if whole then (pool,members.toList.map .load) else
    let rows := (members.toList.mapIdx fun k m => (m.names.filter (!skips.contains ·)).map (·,pool.size+k)).flatten
    (pool ++ members.map fun m => some [.load m],
      [.offer (if sorted then rows.mergeSort fun a b => !decide (b.1 < a.1) else rows)])
  | x => (pool,[.load x])

/-- Read all inputs, then what they still need. Windows linkers go back to
earlier libraries. -/
def Resolved.run (q : Request) : Result Resolved := do
  let (pool,work) := q.inputs.foldl (init := (#[],[])) fun (pool,work) x =>
    let (pool,new) := x.shelve pool q.skips
    (pool,new::work)
  let (pool,places) := q.libraries.foldl (init := (pool,#[])) fun (pool,places) x =>
    let (pool,new) := x.shelve pool q.skips
    (pool.push (some new),places.push pool.size)
  let libraries := q.positions.fold (init := {}) fun m name i => (places[i]?).elim m (m.insert name)
  let start : Resolved := {lax := q.lax, weaks := q.weaks}
  let c : Choosing := {resolved := ← q.own.elim (.ok start) (start.begin ·), libraries, banned := q.banned, alternates := q.alternates, guessed := q.guessed, automatic := q.automatic, target := q.target}
  let (c,pool) ← Choosing.walk.run c pool (.ask q.includes :: work.reverse.flatten)
  let (c,pool) ← Choosing.walk.run c pool [.libraries q.defaults]
  -- LLD sets fallbacks before it loads what the entry point needs. A library that comes with that is too late for them.
  let (c,asked) ← c.step (.ask q.entry)
  let (pool,work) := pool.take asked
  c.settle q.offered 1024 false pool work

/-- Whether an object defines a name for others outside of COMDAT groups, and the value if that is only a number. None if it doesn't define it. -/
private def ObjectFile.plain (o : ObjectFile) (s : Symbol) : Option (Bool × Option Nat) :=
  if !s.isGlobal then none else match s.location with
  | .inside n => some ((o.sections[n]?).all (·.comdat.isNone),none)
  | .absolute => some (true,some s.value)
  | _ => none

/-- Names that an object of the command line and another file of the link both define, not both in COMDAT groups. -/
def Request.twice (q : Request) (r : Resolved) : List String :=
  let mine : HashMap String (Bool × Option Nat) := .ofList <| q.inputs.flatMap fun
    | .object o => o.symbols.toList.filterMap fun s => (o.plain s).map (s.name,·)
    | _ => []
  let paths := HashSet.ofList (q.inputs.filterMap fun
    | .object o => some o.path
    | _ => none)
  (r.files.toList.flatMap fun
    | .object o => if paths.contains o.path || q.own.any (·.path == o.path) then [] else o.symbols.toList.filterMap fun s => do
      let (plain,value) ← o.plain s
      let (first,known) ← mine[s.name]?
      if (plain || first) && (value.isNone || value != known) then some s.name else none
    | .import _ => []).eraseDups

/-- A library member can be loaded for a name that a later object of the command line defines. LLD then has two definitions. Microsoft's linker
reads the objects first and does not need the member, and so Bald leaves it out too. If something else needs the member, it is an error for all. -/
def Resolved.choose (q : Request) : Nat → Result Resolved
  | 0 => .error "too many definitions in libraries are not needed"
  | fuel+1 => match Resolved.run {q with lax := false} with
    | .ok r => .ok r
    | .error e => match Resolved.run {q with lax := true} with
      | .error _ => .error e
      | .ok r => match (q.twice r).filter (!q.skips.contains ·) with
        | [] => if q.lax then .ok r else .error e
        | more => Resolved.choose {q with skips := q.skips ++ more} fuel

namespace Resolved

/-- Follow a symbol to its definition: a file and a row in its symbols. None
if nothing defines it. -/
def follow (r : Resolved) : Nat → Nat × Nat → Option (Nat × Nat)
  | 0, _ => none
  | fuel+1, at_ =>
    match r.files[at_.1]? with
    | some (.object o) => do
      let s ← o.symbols[at_.2]?
      if !s.isGlobal then return at_
      let d ← (r.table.find? s.name).bind (·.chosen)
      if (d.file,d.symbol) != at_ then r.follow fuel (d.file,d.symbol)
      else match s.weak with
        | some w => r.follow fuel (at_.1,w.fallback)
        | none => return at_
    | _ => some at_

/-- The definition of a symbol. Weak externals can only lead through each
name twice without going in circles. -/
def definition (r : Resolved) (file row : Nat) : Option (Nat × Nat) :=
  r.follow (2*r.table.globals.size+2) (file,row)

private def leadsToSlot (r : Resolved) : Nat → Nat × Nat → Bool
  | 0, _ => false
  | fuel+1, at_ =>
    r.automatic.contains at_.1 || match r.files[at_.1]? with
    | some (.object o) => ((do
      let s ← o.symbols[at_.2]?
      if !s.isGlobal then return false
      let d ← (r.table.find? s.name).bind (·.chosen)
      if (d.file,d.symbol) != at_ then return r.leadsToSlot fuel (d.file,d.symbol)
      return s.weak.any fun w => r.leadsToSlot fuel (at_.1,w.fallback)) : Option Bool).getD false
    | _ => false

/-- Whether `definition` gives the import slot in place of the data that a
symbol stands for. -/
def isAutomatic (r : Resolved) (file row : Nat) : Bool :=
  !r.automatic.isEmpty && r.leadsToSlot (2*r.table.globals.size+2) (file,row)

/-- Why the files of a link contradict each other, if they do: loaded one after the other, one defines
a name that an earlier one has defined too, and nothing says which of them counts. -/
def clash (r : Resolved) : Option String :=
  match (r.files.toList.drop (if r.own then 1 else 0)).foldlM (init := ({} : Table Claim)) (fun t => fun
    | .object o => t.add (Claim.join r.weaks) (o.summary (o.losers (Claim.join r.weaks) t))
    | .import i => t.add (Claim.join r.weaks) i.summary) with
  | .ok _ => none
  | .error e => some e

def named (r : Resolved) (name : String) : Option (Nat × Nat) :=
  ((r.table.find? name).bind (·.chosen)).bind fun d => r.definition d.file d.symbol

/-- Whether the command line, an option in a file or a relocation refers to a name. -/
def uses (r : Resolved) (name : String) : Bool :=
  r.roots.contains name || r.files.any fun
    | .object o => o.sections.any fun s => s.fixups.any fun q =>
      (o.symbols[q.target]?).any fun s => s.isGlobal && s.name == name
    | .import _ => false

/-- Names that a file needs, though the link has only weak definitions of them. With `null` they are those of files that can do without. -/
def disputed (r : Resolved) (null : Bool) : List String :=
  (r.table.globals.toList.filter fun g => g.strict && g.chosen.any fun d => match d.claim with
    | .fallback _ n _ => n == null
    | _ => false).map (·.name)

/-- Whether symbol `row` of a file is a weak name that nothing defines. -/
def absent (r : Resolved) (file row : Nat) : Bool := match r.files[file]? with
  | some (.object o) => (o.symbols[row]?).any fun s => ((r.table.find? s.name).bind (·.chosen)).any (·.claim matches .fallback _ true _)
  | _ => false

/-- Whether symbol `row` of a file is a name that some file defines as the plain number zero. -/
def zeroed (r : Resolved) (file row : Nat) : Bool :=
  !r.absent file row && (r.definition file row).any fun d => (r.files[d.1]?).any fun
    | .object o => (o.symbols[d.2]?).any fun s => s.location == .absolute && s.value == 0
    | .import _ => false

/-- Whether symbol `row` of a file needs a name for which there is only a null fallback. For GNU ld that is as good as none. -/
def unmet (r : Resolved) (file row : Nat) : Bool :=
  r.weaks == .first && match r.files[file]? with
    | some (.object o) => (o.symbols[row]?).any fun s => s.needs &&
      ((r.table.find? s.name).bind (·.chosen)).any (·.claim matches .fallback _ true _)
    | _ => false

/-- Whether a section lost to another file. -/
def discarded (r : Resolved) (file : Nat) (o : ObjectFile) (n : Nat) : Bool :=
  match (o.sections[n]!.comdat).bind (·.leader) with
  | some k =>
    let s := o.symbols[k]!
    s.isGlobal && ((r.table.find? s.name).bind (·.chosen)).any fun d => d.file != file || d.symbol != k
  | none => false

end Resolved
end PeLink
