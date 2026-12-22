import SystemLinkInput
import CoreLinkTable
import CoreLinkSearch

/-! Choose the files that take part and one owner for each global name.
The core keeps the table of names and searches the archives. This module
says how ELF definitions compete, what COMDAT groups, versions and shared
libraries offer, and combines visibility once all files are known. -/
namespace SystemLink
open Std
open CoreLink (Offer Demand Summary Table Search)

inductive Input where
  | object (file : ObjectFile)
  | archive (members : Array ObjectFile) (whole : Bool)
  | shared (file : SharedFile) (asNeeded : Bool)
  | group (items : List Input)
  deriving Inhabited

inductive Owner where
  | undefined
  | regular (file symbol : Nat)
  /-- Tentative storage of this size and alignment. -/
  | common (size align : Nat)
  | shared (library symbol : Nat)
  /-- A name whose address comes from the finished layout. -/
  | layout
  deriving DecidableEq, Repr, Inhabited

structure Global where
  name : String
  owner : Owner := .undefined
  /-- The chosen definition is weak. -/
  weak : Bool := false
  /-- Some object has a strong reference. -/
  strong : Bool := false
  /-- Some object mentions the name. Otherwise only libraries do. -/
  regular : Bool := false
  /-- A library has a strong undefined reference. -/
  wanted : Bool := false
  visibility : Nat := 0
  deriving Inhabited

structure Resolved where
  files : Array ObjectFile := #[]
  /-- The global of each nonlocal symbol, by file and symbol index. -/
  names : Array (Array (Option Nat)) := #[]
  /-- Sections that lost to an earlier group of the same signature. -/
  dropped : Array (HashSet Nat) := #[]
  globals : Array Global := #[]
  index : HashMap String Nat := {}
  libraries : Array SharedFile := #[]
  deriving Inhabited

/-- `name@VERSION` refers to one version. An undefined `name@@VERSION`
means the same. -/
def splitVersion (name : String) : String × Option String :=
  match name.splitOn "@" with
  | [base,v] | [base,"",v] => (base,some v)
  | _ => (name,none)

/-- The names that a definition answers to. The default version
`name@@VERSION` is also the plain name. -/
def definedNames (name : String) : List String :=
  match name.splitOn "@" with
  | [base,"",v] => [base,base ++ "@" ++ v]
  | _ => [name]

/-- The one spelling of the name that a reference asks for. -/
def referenceName (name : String) : String :=
  match splitVersion name with
  | (_,none) => name
  | (base,some v) => base ++ "@" ++ v

/-- The start of thread-local storage, for local dynamic access through a
TLS descriptor. -/
def moduleBase := "_TLS_MODULE_BASE_"

/-- Names given by the layout unless an object defines them. Shared
libraries can export their own `_end`, which must not be used. -/
def layoutNames : List String :=
  ["_GLOBAL_OFFSET_TABLE_", "_DYNAMIC", "__ehdr_start", "__executable_start",
   "_etext", "etext", "__etext", "_edata", "edata", "__bss_start", "_end", "end",
   "__preinit_array_start", "__preinit_array_end", "__init_array_start", "__init_array_end",
   "__fini_array_start", "__fini_array_end", "__GNU_EH_FRAME_HDR",
   "__rela_iplt_start", "__rela_iplt_end", moduleBase]

/-- The more restrictive of two ELF visibilities. -/
def strict (a b : Nat) : Nat := if a == 0 then b else if b == 0 then a else min a b

/-- What competes for a name. -/
inductive Claim where
  | regular (weak : Bool)
  /-- Tentative storage of this size and alignment. -/
  | common (size align : Nat)
  | shared
  deriving DecidableEq, Repr, Inhabited

/-- Two strong definitions conflict. Tentative storage grows to fit every
request, and beats a weak definition. A shared definition gives way to any
other, and the first library that has a name supplies it. With `multiple`,
the first strong definition wins instead. -/
def Claim.join (multiple : Bool) : CoreLink.Join Claim := fun name old new =>
  match old, new with
  | .regular _, .regular true => .ok (false,old)
  | .regular true, .regular false => .ok (true,new)
  | .regular false, .regular false =>
    if multiple then .ok (false,old) else .error s!"multiple definition of `{name}'"
  | .regular weak, .common .. => .ok (weak,if weak then new else old)
  | .common .., .regular weak => .ok (!weak,if weak then old else new)
  | .common n a, .common m b => .ok (false,.common (max n m) (max a b))
  | _, .shared => .ok (false,old)
  | .shared, _ => .ok (true,new)

/-- Whether a definition is not used, because its section lost to an earlier
group of the same signature or is never loaded. -/
def ObjectFile.loses (file : ObjectFile) (dropped : HashSet Nat) (s : InputSymbol) : Bool :=
  match s.location with
  | .inside n => dropped.contains n || !file.sections[n]!.alloc
  | _ => false

def ObjectFile.summary (file : ObjectFile) (dropped : HashSet Nat) : Summary Claim := Id.run do
  let mut offers := #[]
  let mut demands := #[]
  for i in [1:file.symbols.size] do
    let s := file.symbols[i]!
    if s.binding == 0 then continue
    if s.location == .undefined then
      demands := demands.push ⟨referenceName s.name,i,s.binding != 2,s.binding != 2⟩
    else if !file.loses dropped s then
      let claim := if s.location == .common then .common s.size s.value else .regular (s.binding == 2)
      for name in definedNames s.name do offers := offers.push ⟨name,i,claim⟩
  return ⟨file.path,offers,demands⟩

/-- Only the default version answers to the plain name. -/
def SharedFile.summary (lib : SharedFile) : Summary Claim := Id.run do
  let mut offers := #[]
  let mut demands := #[]
  for i in [:lib.symbols.size] do
    let s := lib.symbols[i]!
    if !s.defined then
      if s.binding != 2 then demands := demands.push ⟨s.name,i,true,false⟩
    else
      if !s.hidden && !layoutNames.contains s.name then offers := offers.push ⟨s.name,i,.shared⟩
      if let some v := s.version then offers := offers.push ⟨s.name ++ "@" ++ v,i,.shared⟩
  return ⟨lib.path,offers,demands⟩

inductive Candidate where
  | object (file : ObjectFile) (always : Bool) (summary : Summary Claim)
  | shared (file : SharedFile) (always : Bool) (summary : Summary Claim)

/-- Everything one input adds to its group. Groups do not nest. -/
def Input.pools : Input → List (List Candidate)
  | .object f => [[.object f true (f.summary {})]]
  | .shared lib asNeeded => [[.shared lib (!asNeeded) lib.summary]]
  | .archive members whole => [members.toList.map fun f => .object f whole (f.summary {})]
  | .group items => go items
where go : List Input → List (List Candidate)
  | [] => []
  | x::xs => x.pools ++ go xs

/-- A file of the link, by its position among the objects or libraries. -/
inductive Loaded where
  | object (index : Nat)
  | shared (index : Nat)
  deriving Inhabited

/-- The files chosen so far. -/
structure Choosing where
  table : Table Claim := {}
  order : Array Loaded := #[]
  files : Array ObjectFile := #[]
  dropped : Array (HashSet Nat) := #[]
  comdats : HashSet String := {}
  libraries : Array SharedFile := #[]
  /-- Whether the first of several strong definitions wins. -/
  multiple : Bool := false

namespace Choosing

/-- GNU ld keeps an --as-needed library when it defines a name that is
strongly referenced at this point. A reference from another library
counts only if that library does not name this dependency itself. -/
def wants (c : Choosing) : Candidate → Bool
  | .object _ always s => always || c.table.wants s
  | .shared lib always s =>
    let named := c.libraries.any (·.needed.contains lib.soname)
    !c.libraries.any (·.soname == lib.soname) && (always ||
      s.offers.any fun o => (c.table.find? o.name).any fun g => g.missing && (g.strict || !named))

def load (c : Choosing) : Candidate → Result Choosing
  | .object file _ summary => do
    let mut comdats := c.comdats
    let mut dropped : HashSet Nat := {}
    for g in file.comdats do
      if comdats.contains g.signature then dropped := dropped.insertMany g.members
      else comdats := comdats.insert g.signature
    let table ← c.table.add (Claim.join c.multiple) (if dropped.isEmpty then summary else file.summary dropped)
    return {c with table, comdats, order := c.order.push (.object c.files.size)
                   files := c.files.push file, dropped := c.dropped.push dropped}
  | .shared lib _ summary => do
    return {c with table := ← c.table.add (Claim.join c.multiple) summary, order := c.order.push (.shared c.libraries.size)
                   libraries := c.libraries.push lib}

def search : Search Choosing Candidate := ⟨wants,load⟩

/-- The owner of a name, and whether its definition is weak. -/
def owner (c : Choosing) (name : String) : Owner × Bool :=
  match (c.table.find? name).bind (·.chosen) with
  | none => (.undefined,false)
  | some d =>
    match d.claim, c.order[d.file]! with
    | .common n a, _ => (.common n a,false)
    | claim, .object f => (.regular f d.symbol,claim == .regular true)
    | _, .shared l => (.shared l d.symbol,false)

end Choosing

namespace Resolved

def intern (c : Choosing) (r : Resolved) (name : String) (f : Global → Global) : Resolved × Nat :=
  match r.index[name]? with
  | some i => ({r with globals := r.globals.modify i f},i)
  | none =>
    let i := r.globals.size
    let (owner,weak) := c.owner name
    ({r with globals := r.globals.push (f {name,owner,weak}), index := r.index.insert name i},i)

/-- Number the names that the files mention, and note how. -/
def collect (c : Choosing) (roots : List String) : Resolved := Id.run do
  let mut r : Resolved := {files := c.files, dropped := c.dropped, libraries := c.libraries}
  for name in roots do r := (r.intern c name fun g => {g with strong := true}).1
  for loaded in c.order do
    match loaded with
    | .shared l =>
      for s in c.libraries[l]!.symbols do
        if !s.defined && s.binding != 2 then r := (r.intern c s.name fun g => {g with wanted := true}).1
    | .object f =>
      let file := c.files[f]!
      let mut names := #[none]
      for s in file.symbols.toSubarray 1 do
        if s.binding == 0 then
          names := names.push none
          continue
        let undefined := s.location == .undefined
        let see := fun (g : Global) => {g with
          regular := true, visibility := strict g.visibility s.visibility
          strong := g.strong || (undefined && s.binding != 2)}
        let answers := if undefined then [referenceName s.name] else definedNames s.name
        let (r',k) := r.intern c (answers.headD s.name) see
        r := r'
        names := names.push (some k)
        if !file.loses c.dropped[f]! s then
          for name in answers.drop 1 do
            r := (r.intern c name fun g => {g with visibility := strict g.visibility s.visibility}).1
      r := {r with names := r.names.push names}
  return r

/-- Turn a missing name into one that the layout supplies. -/
private def reserve (sections : HashSet String) (g : Global) : Global :=
  let bound := fun (p : String) => (g.name.dropPrefix? p).any fun s => sections.contains s.toString
  if g.owner == .undefined && (layoutNames.contains g.name || bound "__start_" || bound "__stop_") then
    {g with owner := .layout, visibility := strict g.visibility 2}
  else g

/-- References that a library leaves open must be satisfied in this
link. A library with a dependency outside the link is not checked,
since that dependency can define the name. LLD uses the same rule. -/
def complete (r : Resolved) (ignored : List String := []) : Result Unit := do
  for lib in r.libraries do
    if !lib.needed.all fun n => r.libraries.any (·.soname == n) then continue
    for s in lib.symbols do
      if s.defined || s.binding == 2 || ignored.contains s.name then continue
      if let some k := r.index[s.name]? then
        require (r.globals[k]!.owner != .undefined) s!"{lib.path}: undefined reference to `{s.name}'"

/-- Whether an object defines the name. -/
def Global.own (g : Global) : Bool :=
  match g.owner with
  | .regular .. | .common .. => true
  | _ => false

/-- Hide the definitions that a version script makes local. For a name
with a version, only the node of that version counts, as in GNU ld. -/
def localize (r : Resolved) (o : Options) : Result Resolved := do
  let script := o.versions
  if !script.active then return r
  if o.versionsDefined then
    -- This includes symbols of unloaded sections, such as Rust metadata.
    let defined : HashSet String := r.files.foldl (init := {}) fun set f =>
      f.symbols.foldl (init := set) fun set s =>
        if s.binding != 0 && s.location != .undefined then set.insert (splitVersion s.name).1 else set
    for rule in script.rules do
      if let .literal name := rule.pattern then
        require (rule.hidden || defined.contains (ofLetters name))
          s!"version script names {ofLetters name}, which is not defined"
  return {r with globals := r.globals.map fun g =>
    if !Global.own g then g else
      let written := match g.owner with
        | .regular f i => (r.files[f]!.symbols[i]!).name
        | _ => g.name
      let version := (splitVersion written).2.map fun v => ⟨letters v,(definedNames written).length == 1,none⟩
      if (script.select (letters (splitVersion written).1) version).any (·.hidden) then
        {g with visibility := strict g.visibility 2} else g}

/-- Only a C identifier has automatic `__start_` and `__stop_` symbols. -/
def identifier (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c::cs =>
    let first := fun (c : Char) => c.isAlpha || c == '_'
    first c && cs.all fun c => first c || c.isDigit

def finish (r : Resolved) : Resolved :=
  let sections := r.files.foldl (init := {}) fun set f =>
    f.sections.foldl (init := set) fun set s => if s.alloc && identifier s.name then set.insert s.name else set
  {r with globals := r.globals.map (reserve sections)}

/-- Resolve in GNU ld's order: search an archive once, where it stands. -/
def run (inputs : List Input) (roots : List String) (multiple := false) : Result Resolved := do
  let table ← Table.need {} (roots.map fun name => ⟨name,0,true,true⟩)
  let c ← Choosing.search.run {table, multiple} (inputs.map Input.pools)
  return (collect c roots).finish

end Resolved
end SystemLink
