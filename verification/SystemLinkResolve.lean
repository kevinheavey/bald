import SystemLinkInput

/-! Choose the files that take part and one owner for each global name.
Inputs are read in command order. A regular definition always beats a
shared one, and archives supply members only for names still missing. -/
namespace SystemLink
open Std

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
  comdats : HashSet String := {}
  libraries : Array SharedFile := #[]
  /-- Positions of the definitions of each name, by library. -/
  provides : Array (HashMap String (List Nat)) := #[]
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

/-- Names given by the layout unless an object defines them. Shared
libraries can export their own `_end`, which must not be used. -/
def layoutNames : List String :=
  ["_GLOBAL_OFFSET_TABLE_", "_DYNAMIC", "__ehdr_start", "__executable_start",
   "_etext", "etext", "__etext", "_edata", "edata", "__bss_start", "_end", "end",
   "__preinit_array_start", "__preinit_array_end", "__init_array_start", "__init_array_end",
   "__fini_array_start", "__fini_array_end", "__GNU_EH_FRAME_HDR",
   "__rela_iplt_start", "__rela_iplt_end"]

/-- The definition a reference selects in one library. Without a
version it must be the default one. -/
def SharedFile.lookup (lib : SharedFile) (table : HashMap String (List Nat)) (name : String) : Option Nat :=
  let (base,version) := splitVersion name
  (table.getD base []).find? fun i =>
    match version with
    | none => !lib.symbols[i]!.hidden
    | some v => lib.symbols[i]!.version == some v

namespace Resolved

def provider (r : Resolved) (name : String) : Owner := Id.run do
  if layoutNames.contains name then return .undefined
  for l in [:r.libraries.size] do
    if let some i := r.libraries[l]!.lookup r.provides[l]! name then return .shared l i
  return .undefined

def intern (r : Resolved) (name : String) : Resolved × Nat :=
  match r.index[name]? with
  | some i => (r,i)
  | none =>
    let i := r.globals.size
    ({r with globals := r.globals.push {name, owner := r.provider name}, index := r.index.insert name i},i)

/-- The more restrictive of two ELF visibilities. -/
def strict (a b : Nat) : Nat := if a == 0 then b else if b == 0 then a else min a b

/-- Combine the current owner with a definition in an object. Two
strong definitions conflict. Tentative storage grows to fit every
request, and beats a weak definition. -/
def define (path : String) (g : Global) (owner : Owner) (weak : Bool) : Result Global := do
  match g.owner, owner with
  | .regular .., .regular .. =>
    if weak then return g
    require g.weak s!"{path}: multiple definition of `{g.name}'"
    return {g with owner, weak}
  | .regular .., .common .. => return if g.weak then {g with owner, weak} else g
  | .common .., .regular .. => return if weak then g else {g with owner, weak}
  | .common n a, .common m b => return {g with owner := .common (max n m) (max a b)}
  | _, _ => return {g with owner, weak}

def addObject (r : Resolved) (file : ObjectFile) : Result Resolved := do
  let mut r := r
  let mut dropped : HashSet Nat := {}
  for c in file.comdats do
    if r.comdats.contains c.signature then dropped := dropped.insertMany c.members
    else r := {r with comdats := r.comdats.insert c.signature}
  let id := r.files.size
  let mut names := #[]
  for i in [:file.symbols.size] do
    let s := file.symbols[i]!
    if i == 0 || s.binding == 0 then
      names := names.push none
      continue
    let answers := if s.location == .undefined then [s.name] else definedNames s.name
    let (r',k) := r.intern (answers.headD s.name)
    r := r'
    names := names.push (some k)
    let lost := match s.location with
      | .inside n => dropped.contains n || !file.sections[n]!.alloc
      | _ => false
    let owner := match s.location with
      | .undefined => .undefined
      | .common => .common s.size s.value
      | _ => if lost then .undefined else .regular id i
    let g := r.globals[k]!
    let g := {g with regular := true, visibility := strict g.visibility s.visibility}
    let g ← if owner == .undefined then
        pure {g with strong := g.strong || (s.binding != 2 && !lost)}
      else define file.path g owner (s.binding == 2)
    r := {r with globals := r.globals.set! k g}
    if owner != .undefined then
      for name in answers.drop 1 do
        let (r',k) := r.intern name
        let g ← define file.path r'.globals[k]! owner (s.binding == 2)
        r := {r' with globals := r'.globals.set! k {g with visibility := strict g.visibility s.visibility}}
  return {r with files := r.files.push file, names := r.names.push names, dropped := r.dropped.push dropped}

/-- A reference that an archive member should satisfy. -/
def Global.missing (g : Global) := g.owner == .undefined && (g.strong || g.wanted)

def answers (r : Resolved) (file : ObjectFile) : Bool :=
  file.symbols.any fun s => s.binding != 0 && s.location != .undefined &&
    (definedNames s.name).any fun n => (r.index[n]?).any fun k => Global.missing r.globals[k]!

/-- Repeat passes over the archive until no member is needed. -/
private def extract (members : Array ObjectFile) : Nat → Resolved → HashSet Nat → Result Resolved
  | 0, r, _ => .ok r
  | fuel+1, r, taken => do
    let mut r := r
    let mut now := taken
    for i in [:members.size] do
      if !now.contains i && r.answers members[i]! then
        r ← r.addObject members[i]!
        now := now.insert i
    if now.size == taken.size then return r
    extract members fuel r now

private def shareTable (lib : SharedFile) : HashMap String (List Nat) := Id.run do
  let mut out := {}
  for i in [:lib.symbols.size] do
    let s := lib.symbols[i]!
    if s.defined then out := out.insert s.name (i :: out.getD s.name [])
  return out

/-- GNU ld keeps an --as-needed library when it defines a name that is
strongly referenced at this point. A reference from another library
counts only if that library does not name this dependency itself. -/
def useful (r : Resolved) (lib : SharedFile) (table : HashMap String (List Nat)) : Bool :=
  let named := r.libraries.any (·.needed.contains lib.soname)
  r.globals.any fun g => g.owner == .undefined && (g.strong || (g.wanted && !named)) &&
    !layoutNames.contains g.name && (lib.lookup table g.name).isSome

def addShared (r : Resolved) (lib : SharedFile) (asNeeded : Bool) : Resolved := Id.run do
  if r.libraries.any (·.soname == lib.soname) then return r
  let table := shareTable lib
  if asNeeded && !r.useful lib table then return r
  let id := r.libraries.size
  let mut r := {r with libraries := r.libraries.push lib, provides := r.provides.push table}
  for i in [:r.globals.size] do
    let g := r.globals[i]!
    if g.owner == .undefined && !layoutNames.contains g.name then
      if let some s := lib.lookup table g.name then
        r := {r with globals := r.globals.set! i {g with owner := .shared id s}}
  for s in lib.symbols do
    if !s.defined && s.binding != 2 then
      let (r',k) := r.intern s.name
      r := {r' with globals := r'.globals.modify k fun g => {g with wanted := true}}
  return r

private def size (r : Resolved) := r.files.size + r.libraries.size

mutual
private def add (r : Resolved) : Input → Result Resolved
  | .object f => r.addObject f
  | .shared lib asNeeded => return r.addShared lib asNeeded
  | .archive members true => members.foldlM addObject r
  | .archive members false => extract members (members.size+1) r {}
  | .group items => do
    -- Whole archives, objects and libraries enter once. Then search the
    -- lazy inputs again while anything changes.
    let mut r ← addAll r items
    let fuel := total items
    for _ in [:fuel] do
      let next ← again r items
      if next.size == r.size then return next
      r := next
    return r

private def addAll (r : Resolved) : List Input → Result Resolved
  | [] => .ok r
  | x::xs => do addAll (← add r x) xs

private def again (r : Resolved) : List Input → Result Resolved
  | [] => .ok r
  | x::xs => do
    let r ← match x with
      | .archive _ false | .shared .. => add r x
      | _ => pure r
    again r xs

private def total : List Input → Nat
  | [] => 1
  | .archive ms _ :: xs => ms.size + total xs
  | _ :: xs => 1 + total xs
end

/-- Turn a missing name into one that the layout supplies. -/
private def reserve (sections : HashSet String) (g : Global) : Global :=
  let bound := fun (p : String) => (g.name.dropPrefix? p).any fun s => sections.contains s.toString
  if g.owner == .undefined && (layoutNames.contains g.name || bound "__start_" || bound "__stop_") then
    {g with owner := .layout, visibility := strict g.visibility 2}
  else g

/-- References that a library leaves open must be satisfied in this
link. A library with a dependency outside the link is not checked,
since that dependency can define the name. LLD uses the same rule. -/
def complete (r : Resolved) : Result Unit := do
  for lib in r.libraries do
    if !lib.needed.all fun n => r.libraries.any (·.soname == n) then continue
    for s in lib.symbols do
      if s.defined || s.binding == 2 then continue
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

def run (inputs : List Input) (roots : List String) : Result Resolved := do
  let mut r : Resolved := {}
  for name in roots do
    let (r',k) := r.intern name
    r := {r' with globals := r'.globals.modify k fun g => {g with strong := true}}
  r ← addAll r inputs
  let sections := r.files.foldl (init := {}) fun set f =>
    f.sections.foldl (init := set) fun set s => if s.alloc && identifier s.name then set.insert s.name else set
  return {r with globals := r.globals.map (reserve sections)}

end Resolved
end SystemLink
