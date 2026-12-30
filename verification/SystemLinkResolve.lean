import SystemLinkTidy
import SystemLinkScriptSelect
import CoreLinkTable
import CoreLinkSearch
import CoreLinkSplit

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
  /-- A library that is not in the command, but which other libraries need. -/
  | behind (file : SharedFile)
  /-- Not a file: from here on, the command asks for this name, as with `--defsym x=name`. -/
  | asks (name : String)
  deriving Inhabited

/-- The libraries of an input, for those behind it: the SONAME of each, and what it needs. -/
def Input.rows : Input → List (String × List String)
  | .shared lib _ => [(lib.soname,lib.needed)]
  | .group items => go items
  | _ => []
where go : List Input → List (String × List String)
  | [] => []
  | .shared lib _ :: xs => (lib.soname,lib.needed) :: go xs
  | _ :: xs => go xs

mutual
/-- Number the libraries, from `n`, and tell each which ones are in front of it. -/
def Input.place (n : Nat) (x : Input) (before : List (String × List String) := []) : Nat × Input := match x with
  | .shared lib asNeeded => (n+1,.shared {lib with place := n, optional := asNeeded, before} asNeeded)
  | .group items => let (n,items) := Input.placeAll n items before; (n,.group items)
  | x => (n,x)
def Input.placeAll (n : Nat) (xs : List Input) (before : List (String × List String) := []) : Nat × List Input := match xs with
  | [] => (n,[])
  | x::xs => let (n,y) := x.place n before; let (n,xs) := Input.placeAll n xs (before ++ x.rows); (n,y::xs)
end

inductive Owner where
  | undefined
  | regular (file symbol : Nat)
  /-- Tentative storage of this size and alignment. -/
  | common (size align : Nat)
  | shared (library symbol : Nat)
  /-- A name whose value comes from the finished layout, and whether it is
  an address, which moves with the image. -/
  | layout (moves : Bool)
  deriving DecidableEq, Repr, Inhabited

structure Global where
  name : String
  owner : Owner := .undefined
  /-- The chosen definition is weak. -/
  weak : Bool := false
  /-- Some object has a strong reference, or tentative storage, which a library's definition can replace. -/
  strong : Bool := false
  /-- Some object mentions the name. Otherwise only libraries do. -/
  regular : Bool := false
  /-- A library has a strong undefined reference. -/
  wanted : Bool := false
  /-- Some object says that calls need more than the usual registers. -/
  variant : Bool := false
  visibility : Nat := 0
  /-- An option lets the link do without a definition. The loader still has to find one if it is asked. -/
  excused : Bool := false
  deriving Inhabited

/-- The loader stops the program without a definition. -/
def Global.firm (g : Global) : Bool := g.strong || g.excused

/-- A file of the link, by its position among the objects or libraries. -/
inductive Loaded where
  | object (index : Nat)
  | shared (index : Nat)
  | script
  deriving Inhabited

/-- A variable of a library that takes the place of the program's tentative storage only after section collection. It keeps the size and the
alignment of the storage. -/
structure Lent where
  library : Nat
  symbol : Nat
  size : Nat
  align : Nat
  deriving Inhabited, Repr, DecidableEq

structure Resolved where
  machine : Machine := .x86
  /-- The combined e_flags, once there is an object with code. -/
  flags : Option Nat := none
  files : Array ObjectFile := #[]
  /-- The global of each nonlocal symbol, by file and symbol index. -/
  names : Array (Array (Option Nat)) := #[]
  /-- Sections that lost to an earlier group of the same signature. -/
  dropped : Array (HashSet Nat) := #[]
  globals : Array Global := #[]
  index : HashMap String Nat := {}
  libraries : Array SharedFile := #[]
  /-- Libraries that the output does not need, but whose names a program exports. -/
  outside : List SharedFile := []
  /-- The files in the order in which the link took them, by their places in `files` and `libraries`. -/
  order : Array Loaded := #[]
  lent : List Lent := []
  /-- The file that has a section for each tentative definition, once that is made. -/
  storage : Option Nat := none
  deriving Inhabited

/-- The size and the alignment of the storage that this address of a library replaces, if any. -/
def Resolved.replaces (r : Resolved) (library value : Nat) : Nat × Nat :=
  (r.lent.filter fun x => x.library == library && (r.libraries[library]!.symbols[x.symbol]!).value == value).foldl (init := (0,1)) fun (n,a) x => (max n x.size,max a x.align)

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

/-- Names that the layout gives for some kind of output, unless an object defines them. -/
def layoutNames : List String :=
  ["_GLOBAL_OFFSET_TABLE_", "_DYNAMIC", "__ehdr_start", "__executable_start",
   "_etext", "etext", "__etext", "_edata", "edata", "__bss_start", "_end", "end",
   "__preinit_array_start", "__preinit_array_end", "__init_array_start", "__init_array_end",
   "__fini_array_start", "__fini_array_end", "__GNU_EH_FRAME_HDR",
   "__rela_iplt_start", "__rela_iplt_end", "__rel_iplt_start", "__rel_iplt_end", moduleBase]

/-- What the output is, as far as the names of the layout depend on it. -/
structure OutputForm where
  shared : Bool := false
  pic : Bool := false
  static : Bool := false
  lld : Bool := false
  /-- The machine keeps the addends of relocations in the fields. The table of a static program has the name that fits. -/
  rel : Bool := false

/-- The names that the layout gives, with the visibility that they have at least. Other modules see those with zero, as with
GNU ld and LLD. Shared libraries can export their own `_end`, which must not be used. A shared object of GNU ld finds the names of
the startup tables elsewhere, if at all. -/
def OutputForm.names (f : OutputForm) : List (String × Nat) :=
  -- LLD has a header for the search table of `.eh_frame`, but no name for it.
  ((if f.lld then [moduleBase,"_GLOBAL_OFFSET_TABLE_","_DYNAMIC","__ehdr_start"] else
    [moduleBase,"_GLOBAL_OFFSET_TABLE_","_DYNAMIC","__ehdr_start","__GNU_EH_FRAME_HDR"]).map (·,2)) ++
  (["_etext","etext","_edata","edata","__bss_start","_end","end"].map (·,0)) ++
  (if f.lld || !f.shared then ["__preinit_array_start","__preinit_array_end","__init_array_start","__init_array_end",
    "__fini_array_start","__fini_array_end"].map (·,2) else []) ++
  (if f.static || !f.pic then (if f.rel then ["__rel_iplt_start","__rel_iplt_end"] else ["__rela_iplt_start","__rela_iplt_end"]).map (·,2) else []) ++
  if f.lld then [("__executable_start",2),("__dso_handle",2)] else
    ("__etext",0)::if f.shared then [] else [("__executable_start",0),("__tdata_start",2)]

/-- The values that the ABI gives to a base register. -/
def registerNames : Machine → List String
  | .riscv => ["__global_pointer$"]
  | .power => [".TOC."]
  -- Where a static program finds its unwind table.
  | .arm => ["__exidx_start","__exidx_end"]
  | .ppc32 => ["_SDA_BASE_"]
  | _ => []

/-- The more restrictive of two ELF visibilities. -/
def strict (a b : Nat) : Nat := if a == 0 then b else if b == 0 then a else min a b

/-- What a definition in a library does to tentative storage in the objects. -/
inductive Meets where
  /-- Nothing: it is weak, a function or thread-local. -/
  | yields
  /-- It has only zeros, so the storage grows to its size and alignment. -/
  | grows (size align : Nat)
  /-- Its initial value counts, so the program uses the library's variable. -/
  | replaces
  deriving DecidableEq, Repr, Inhabited

/-- What competes for a name. -/
inductive Claim where
  | regular (weak : Bool)
  /-- Tentative storage of this size and alignment. Other modules cannot define it if it is hidden. -/
  | common (size align : Nat) (hidden : Bool)
  | shared (meets : Meets)
  /-- An assignment in a script, which comes before every file. -/
  | assigned
  deriving DecidableEq, Repr, Inhabited

/-- Two strong definitions conflict. Tentative storage grows to fit every
request, and beats a weak definition. A shared definition gives way to any
other, apart from tentative storage that it replaces, and the first library
that has a name supplies it. With `multiple`, the first strong definition wins instead. -/
def Claim.join (multiple : Bool) : CoreLink.Join Claim := fun name old new =>
  match old, new with
  | .assigned, _ => .ok (false,old)
  | .regular _, .regular true => .ok (false,old)
  | .regular true, .regular false => .ok (true,new)
  | .regular false, .regular false =>
    if multiple then .ok (false,old) else .error s!"multiple definition of `{name}'"
  | .regular weak, .common .. => .ok (weak,if weak then new else old)
  | .common .., .regular weak => .ok (!weak,if weak then old else new)
  | .common n a h, .common m b k => .ok (false,.common (max n m) (max a b) (h || k))
  | .common n a false, .shared (.grows m b) => .ok (false,.common (max n m) (max a b) false)
  | .shared (.grows n a), .common m b false => .ok (true,.common (max n m) (max a b) false)
  | .common _ _ false, .shared .replaces => .ok (true,new)
  | .shared .replaces, .common _ _ false => .ok (false,old)
  | _, .shared _ => .ok (false,old)
  | _, _ => .ok (true,new)

/-- Limits of the image that linkers can export without being asked. GNU ld and Bald export most of them only if a library of the link defines the name. -/
def limits : List String := ["_edata","__bss_start","_end","edata","end","etext","_etext","__etext","__executable_start"]

/-- If a library has a variable of this name, GNU ld exports its own limit of the image or of a section with the type and size of the variable. -/
def lends (name : String) : Bool := limits.contains name || name.startsWith "__start_" || name.startsWith "__stop_"

/-- Whether a definition is not used, because its section lost to an earlier
group of the same signature or never enters the output (SHF_EXCLUDE). A definition in a section that
the loader ignores counts, although no code can use it. -/
def ObjectFile.loses (file : ObjectFile) (dropped : HashSet Nat) (s : InputSymbol) : Bool :=
  match s.location with
  | .inside n => dropped.contains n || file.sections[n]!.flags &&& 0x80000000 != 0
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
      let claim := if s.location == .common then .common s.size s.value (s.visibility != 0) else .regular (s.binding == 2)
      for name in definedNames s.name do offers := offers.push ⟨name,i,claim⟩
  return ⟨file.path,offers,demands⟩

/-- How a link looks at the definitions of its libraries. -/
structure Outlook where
  /-- Names that no library supplies, because the layout gives them. -/
  supplied : HashSet String := {}
  /-- For LLD, tentative storage only grows, unless `SharedSymbol.takes` says otherwise. -/
  lld : Bool := false

def SharedSymbol.meets (lld : Bool) (s : SharedSymbol) : Meets :=
  if lld then if s.takes then .replaces else .grows s.size 1
  -- Functions, thread-local variables and indirect functions.
  else if s.binding == 2 || [2,6,10].contains s.kind then .yields
  else if s.zeros then .grows s.size s.align else .replaces

/-- Only the default version answers to the plain name. A library does not
supply the names that the layout gives. -/
def SharedFile.summary (outlook : Outlook) (lib : SharedFile) : Summary Claim := Id.run do
  let mut offers := #[]
  let mut demands := #[]
  for i in [:lib.symbols.size] do
    let s := lib.symbols[i]!
    if !s.defined then
      if s.binding != 2 then demands := demands.push ⟨s.wanted,i,true,false⟩
    else
      if !s.hidden && !outlook.supplied.contains s.name then offers := offers.push ⟨s.name,i,.shared (s.meets outlook.lld)⟩
      if let some v := s.version then offers := offers.push ⟨s.name ++ "@" ++ v,i,.shared (s.meets outlook.lld)⟩
  return ⟨lib.path,offers,demands⟩

inductive Candidate where
  | object (file : ObjectFile) (always : Bool) (summary : Summary Claim)
  | shared (file : SharedFile) (always : Bool) (summary : Summary Claim)

/-- Everything one input adds to its group. Groups do not nest. -/
def Input.pools (outlook : Outlook) : Input → List (List Candidate)
  | .object f => [[.object f true (f.summary {})]]
  | .shared lib asNeeded => [[.shared lib (!asNeeded) (lib.summary outlook)]]
  | .archive members whole => [members.toList.map fun f => .object f whole (f.summary {})]
  | .group items => go items
  | .behind _ | .asks _ => []
where go : List Input → List (List Candidate)
  | [] => []
  | x::xs => x.pools outlook ++ go xs

/-- The files chosen so far. -/
structure Choosing where
  machine : Machine := .x86
  flags : Option Nat := none
  table : Table Claim := {}
  order : Array Loaded := #[]
  files : Array ObjectFile := #[]
  dropped : Array (HashSet Nat) := #[]
  comdats : HashSet String := {}
  libraries : Array SharedFile := #[]
  /-- Whether the first of several strong definitions wins. -/
  multiple : Bool := false
  /-- As LLD does, let definitions that lose restrict the visibility too. -/
  strictest : Bool := false

namespace Choosing

/-- A file so far wants this name from the same output, so no library can supply it. -/
def sheltered (c : Choosing) (name : String) : Bool :=
  c.files.any fun f => f.symbols.any fun s => s.location == .undefined && s.visibility != 0 && s.name == name

/-- GNU ld keeps an --as-needed library when it defines a name that is
strongly referenced at this point. A reference from another library
counts only if the loader does not find this one through the others. -/
def wants (c : Choosing) : Candidate → Bool
  | .object _ always s => always || c.table.wants s
  | .shared lib always s =>
    let named := lib.named c.libraries.toList
    !c.libraries.any (·.soname == lib.soname) && (always ||
      s.offers.any fun o => (c.table.find? o.name).any fun g => g.missing && (g.strict || !named) && !c.sheltered o.name)

/-- Take the table out, so that nothing else holds it and it can change in
place. A copy for each file would make a large link quadratic. -/
@[noinline] def split (c : Choosing) : Table Claim × Choosing := (c.table,{c with table := {}})
theorem split_exact (c : Choosing) : split c = (c.table,{c with table := {}}) := rfl

/-- The same for the signatures of all groups so far. -/
@[noinline] def release (c : Choosing) : HashSet String × Choosing := (c.comdats,{c with comdats := {}})
theorem release_exact (c : Choosing) : release c = (c.comdats,{c with comdats := {}}) := rfl

/-- Groups compete by signature. The first one stays, and the members of the
others are dropped. -/
def compete (seen : HashSet String) (groups : List Comdat) : HashSet String × HashSet Nat :=
  groups.foldl (init := (seen,({} : HashSet Nat))) fun (seen,dropped) (g : Comdat) =>
    if seen.contains g.signature then (seen,dropped.insertMany g.members) else (seen.insert g.signature,dropped)

/-- The e_flags with this file. One without code can leave them at zero. -/
def joined (c : Choosing) (file : ObjectFile) : Result (Option Nat) :=
  if file.sections.any fun s => s.code && s.size != 0 then
    label file.path (some <$> c.machine.joinFlags (c.flags.getD file.flags) file.flags)
  else .ok c.flags

/-- Let a file into the link. -/
def load (c : Choosing) : Candidate → Result Choosing
  | .object file _ summary => do
    require (file.machine == c.machine) s!"{file.path}: expected a file for {c.machine.describe}, found {file.machine.describe}"
    let tidy ← Tidy.run file
    let flags ← c.joined tidy
    let (comdats,c) := c.release
    let (comdats,dropped) := compete comdats tidy.comdats
    let (table,c) := c.split
    let table ← table.add (Claim.join c.multiple) (if dropped.isEmpty then summary else file.summary dropped)
    return {c with table, flags, comdats, order := c.order.push (.object c.files.size)
                   files := c.files.push tidy, dropped := c.dropped.push dropped}
  | .shared lib _ summary => do
    require (lib.machine == c.machine) s!"{lib.path}: expected a file for {c.machine.describe}, found {lib.machine.describe}"
    let (table,c) := c.split
    return {c with table := ← table.add (Claim.join c.multiple) summary, order := c.order.push (.shared c.libraries.size)
                   libraries := c.libraries.push lib}

/-- GNU ld also loads an archive member or an --as-needed library that initializes
a tentative definition. A weak definition or a function does not count, and a
library does not if a file wants the name from the same output. -/
def initializes (c : Choosing) : Candidate → Bool
  | .object f _ s => s.offers.any fun o => o.claim == .regular false && f.symbols[o.symbol]!.kind != 2 &&
    ((c.table.find? o.name).bind (·.chosen)).any (·.claim matches .common ..)
  | .shared lib _ s => !c.libraries.any (·.soname == lib.soname) && s.offers.any fun o => o.claim == .shared .replaces &&
    ((c.table.find? o.name).bind (·.chosen)).any (·.claim matches .common _ _ false) && !c.sheltered o.name

def search : Search Choosing Candidate := ⟨fun c x => c.initializes x || c.wants x,load⟩

/-- The owner of a name, and whether its definition is weak. -/
def owner (c : Choosing) (name : String) : Owner × Bool :=
  match (c.table.find? name).bind (·.chosen) with
  | none => (.undefined,false)
  | some d =>
    match d.claim, c.order[d.file]! with
    | .common n a _, _ => (.common n a,false)
    | claim, .object f => (.regular f d.symbol,claim == .regular true)
    | _, .shared l => (.shared l d.symbol,false)
    | _, .script => (.layout true,false)

/-- The places of the libraries in the order of the command. A group can load a library after one that follows it. -/
def places (c : Choosing) : List Nat :=
  (List.range c.libraries.size).mergeSort fun i j => c.libraries[i]!.place ≤ c.libraries[j]!.place

/-- Number the libraries in the order of the command, in which the output names them. -/
def arrange (c : Choosing) : Choosing :=
  if c.places == List.range c.libraries.size then c else
    {c with
      libraries := (c.places.map (c.libraries[·]!)).toArray
      order := c.order.map fun | .shared l => .shared (c.places.idxOf l) | x => x}

end Choosing

/-- What one mention of a name says. -/
structure Note where
  name : String
  /-- An object needs a definition. -/
  strong : Bool := false
  regular : Bool := false
  wanted : Bool := false
  variant : Bool := false
  visibility : Nat := 0

def Note.apply (n : Note) (g : Global) : Global :=
  {g with strong := g.strong || n.strong, regular := g.regular || n.regular, wanted := g.wanted || n.wanted
          variant := g.variant || n.variant, visibility := strict g.visibility n.visibility}

/-- A symbol of an object, with the name that it is numbered by first. An
undefined one asks for its name. A definition that stays also restricts the
visibility of its other names. -/
def InputSymbol.notes (m : Machine) (file : ObjectFile) (dropped : HashSet Nat) (s : InputSymbol) : List Note :=
  if s.binding == 0 then [] else
    let undefined := s.location == .undefined
    let answers := if undefined then [referenceName s.name] else definedNames s.name
    ⟨answers.headD s.name,undefined && s.binding != 2 || s.location == .common,true,false,m.variant s.other,s.visibility⟩ ::
      if file.loses dropped s then [] else (answers.drop 1).map fun name => {name, visibility := s.visibility}

/-- GNU ld ignores the visibility of a strong definition that loses to an earlier one, but not that of a copy whose group
is dropped. -/
def Choosing.overruled (c : Choosing) (f i : Nat) : Bool :=
  let s := c.files[f]!.symbols[i]!
  c.multiple && !c.strictest && s.binding != 2 && (s.location matches .inside _ | .absolute) &&
    !c.files[f]!.loses c.dropped[f]! s &&
    match c.owner ((definedNames s.name).headD s.name) with
    | (.regular g j,false) => g != f || j != i
    | _ => false

/-- What a symbol of a chosen object says. A definition that stays is hidden if --exclude-libs names its archive, for LLD only
if it wins. -/
def Choosing.mentions (c : Choosing) (f i : Nat) : List Note :=
  let file := c.files[f]!
  let s := file.symbols[i]!
  let hidden := file.withheld && s.location != .undefined && !file.loses c.dropped[f]! s &&
    (!c.strictest || ((c.owner ((definedNames s.name).headD s.name)).1 matches .common ..) ||
      (c.owner ((definedNames s.name).headD s.name)).1 == .regular f i)
  let seen := fun v => if c.overruled f i then 0 else if hidden then strict v 2 else v
  (s.notes c.machine file c.dropped[f]!).map fun n => {n with visibility := seen n.visibility}

/-- The names that a library cannot do without. -/
def SharedFile.notes (l : SharedFile) : List Note :=
  (l.symbols.toList.filter fun s => !s.defined && s.binding != 2).map fun s => {name := s.wanted, wanted := true}

namespace Resolved

def intern (c : Choosing) (r : Resolved) (name : String) (f : Global → Global) : Resolved × Nat :=
  match r.index[name]? with
  | some i => ({r with globals := r.globals.modify i f},i)
  | none =>
    let i := r.globals.size
    let (owner,weak) := c.owner name
    ({r with globals := r.globals.push (f {name,owner,weak}), index := r.index.insert name i},i)

def note (c : Choosing) (r : Resolved) (n : Note) : Resolved × Nat := r.intern c n.name n.apply

/-- Number the names that the files mention, and note how. -/
def collect (c : Choosing) (roots : List String) : Resolved := Id.run do
  -- Functions that change a row must not hold `r`, or it would be copied.
  let mut r : Resolved := {machine := c.machine, flags := c.flags, files := c.files, dropped := c.dropped, libraries := c.libraries, order := c.order}
  for n in roots.map fun name => ({name, strong := true} : Note) do r := (r.note c n).1
  for loaded in c.order do
    match loaded with
    | .script => pure ()
    | .shared l => for n in c.libraries[l]!.notes do r := (r.note c n).1
    | .object f =>
      let file := c.files[f]!
      let mut names := #[none]
      for i in [1:file.symbols.size] do
        match c.mentions f i with
        | [] => names := names.push none
        | n::ns =>
          let (r',k) := r.note c n
          r := r'
          names := names.push (some k)
          for n in ns do r := (r.note c n).1
      r := {r with names := r.names.push names}
  return r

/-- Whether an object or the script defines the name. -/
def _root_.SystemLink.Global.own (g : Global) : Bool :=
  match g.owner with
  | .regular .. | .common .. | .layout _ => true
  | _ => false

/-- `__start_name` and `__stop_name`, for a section with this name. -/
def bound (sections : HashSet String) (name : String) : Bool :=
  ["__start_","__stop_"].any fun p => (name.dropPrefix? p).any fun s => sections.contains s.toString

/-- Turn a missing name into one that the layout supplies. The ends of a section count even if a library defines such a name.
Other modules can see them, but not replace them. -/
def reserve (names : List (String × Nat)) (sections : HashSet String) (g : Global) : Global :=
  if (g.owner matches .undefined | .shared ..) && bound sections g.name then
    {g with owner := .layout true, visibility := strict g.visibility 3}
  else if g.owner == .undefined then match names.lookup g.name with
    | some v => {g with owner := .layout true, visibility := strict g.visibility v}
    | none => g
  else g

/-- GNU ld does not ask a loader for the limits of an input section that a script puts under another name, not even if a library
has such a name. A weak one is null. -/
def settle (names : HashSet String) (g : Global) : Global :=
  if !bound names g.name then g else match g.owner with
    | .undefined => {g with visibility := strict g.visibility 2}
    | .shared .. => {g with owner := if g.strong then g.owner else .layout false, visibility := strict g.visibility 2}
    | _ => g

/-- The libraries among the inputs. -/
def shareds : List Input → List SharedFile
  | [] => []
  | .shared lib _::rest | .behind lib::rest => lib::shareds rest
  | .group items::rest => shareds items ++ shareds rest
  | _::rest => shareds rest

/-- Inputs which the link leaves out, but which one of its libraries loads
when the program starts, directly or through others. -/
def indirect (r : Resolved) (inputs : List Input) : List SharedFile :=
  let rest := (shareds inputs).filter fun l => !r.libraries.any (·.soname == l.soname)
  rest.foldl (init := []) fun found _ =>
    let loaded := r.libraries.toList ++ found
    rest.filter fun l => loaded.any (·.needed.contains l.soname)

/-- The libraries that count although the link leaves them out. For GNU ld, those are the ones that the program loads through others,
and for LLD all that the command names. -/
def around (r : Resolved) (lld : Bool) (inputs : List Input) : List SharedFile :=
  if lld then (shareds inputs).filter fun l => !r.libraries.any (·.soname == l.soname) else r.indirect inputs

def surround (r : Resolved) (lld : Bool) (inputs : List Input) : Resolved := {r with outside := r.around lld inputs}

/-- References that a library leaves open must be satisfied by this link
or by what is around it. A library with a dependency that is not at hand
is not checked, since that dependency can define the name. LLD uses the same rule for every library of
the command, even if the link leaves it out. A library behind others can have an old version of a name without a version.
Without --gc-sections, GNU ld leaves a name that an object needs to the check of the object's relocations (`checked`). So a library can
call `__tls_get_addr` if an object did before its code changed. -/
def complete (r : Resolved) (lld checked : Bool) (inputs : List Input) (ignored : List String := []) : Result Unit :=
  let others := r.around lld inputs
  let known := r.libraries.toList ++ others
  let offers := fun (old : Bool) (l : SharedFile) => (l.symbols.filter (·.defined)).toList.flatMap fun s =>
    if s.hidden && !old then [s.wanted] else [s.name,s.wanted]
  let later : HashSet String := .ofList (r.libraries.toList.flatMap (offers false) ++ others.flatMap (offers !lld))
  let missing := (known.filter fun lib => lib.needed.all fun n => known.any (·.soname == n)).flatMap fun lib =>
    (lib.symbols.toList.filter fun s => !(s.defined || s.binding == 2 || ignored.contains s.name || later.contains s.wanted ||
      (r.index[s.wanted]?).any (fun k => r.globals[k]!.own || checked && r.globals[k]!.firm))).map (lib,·)
  match missing with
  | [] => .ok ()
  | (lib,s)::_ => .error s!"{lib.path}: undefined reference to `{s.wanted}'"

/-- The name by which a reference finds this definition. -/
def _root_.SystemLink.SharedSymbol.request (s : SharedSymbol) : String :=
  match s.version with
  | some v => if s.hidden then s!"{s.name}@{v}" else s.name
  | none => s.name

/-- An earlier library than `l` has a symbol of this name and version, so the loader finds that one. -/
def shadowed (r : Resolved) (l : Nat) (s : SharedSymbol) : Bool :=
  (r.libraries.toList.take l).any fun lib => lib.symbols.any fun x => x.defined && x.name == s.name && x.version == s.version

/-- GNU ld refuses a name that is thread-local in one definition and not in another, even if a
library has the one that loses. -/
def consistent (r : Resolved) : Result Unit := do
  for lib in r.libraries do
    for s in lib.symbols do
      if !s.defined || s.hidden then continue
      let some k := r.index[s.name]? | continue
      let thread := match r.globals[k]!.owner with
        | .shared l i => r.libraries[l]!.symbols[i]!.kind == 6
        | .regular f i => r.files[f]!.symbols[i]!.kind == 6
        | .common .. => false
        | _ => s.kind == 6
      require ((s.kind == 6) == thread) s!"{lib.path}: {s.name} is thread-local in one definition and not in another"

/-- Library variables can have several names of different sizes, and the loader copies as much as
the name in the request covers. The longest name of each variable that the program uses. -/
def longest (r : Resolved) : List String := Id.run do
  let mut best : Array (HashMap Nat SharedSymbol) := #[]
  for lib in r.libraries do
    let mut table : HashMap Nat SharedSymbol := {}
    for s in lib.symbols do
      if s.defined && s.kind ≤ 1 && (table[s.value]?).all (·.size < s.size) then table := table.insert s.value s
    best := best.push table
  return r.globals.toList.filterMap fun g => match g.owner with
    | .shared l i =>
      let s := r.libraries[l]!.symbols[i]!
      (best[l]![s.value]?).bind fun t => if s.kind ≤ 1 && s.size < t.size then some t.request else none
    | _ => none

/-- Whether a file names the right libraries, in the order of the link. One after `--as-needed` that defines nothing for the link
can be left out. GNU ld names it if a later object replaced its definition, and Bald does not. -/
def loads (r : Resolved) (names : List (Option (List Nat))) : Bool :=
  let used := HashSet.ofList <| r.globals.toList.filterMap fun g => match g.owner with | .shared l _ => some l | _ => none
  let named := fun (ls : List Nat) => ls.map fun l => some (letters r.libraries[l]!.soname)
  let all := List.range r.libraries.size
  (named (all.filter fun l => used.contains l || !r.libraries[l]!.optional)).isSublist names && names.isSublist (named all)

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
    if !g.own then g else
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

/-- Most section names start with a dot, so look at the first character before listing them all. -/
def identifierFast (s : String) : Bool :=
  let c := String.Pos.Raw.get s 0
  if c.isAlpha || c == '_' then identifier s else false

@[csimp] theorem identifier_fast : identifier = identifierFast := by
  funext s
  unfold identifierFast
  dsimp only
  split
  · rfl
  · rename_i no
    cases h : s.toList with
    | nil => simp [identifier,h]
    | cons c cs =>
      have : String.Pos.Raw.get s 0 = c := by simp [String.Pos.Raw.get,String.Pos.Raw.utf8GetAux,h]
      rw [this] at no
      simp only [identifier,h]
      simp [Bool.not_eq_true] at no ⊢
      simp [no]

/-- Names with a value even when the script does not define them. -/
def scriptNames : List String :=
  ["_GLOBAL_OFFSET_TABLE_", "_DYNAMIC", "__ehdr_start", "__executable_start", "__GNU_EH_FRAME_HDR",
   "__rela_iplt_start", "__rela_iplt_end", "__rel_iplt_start", "__rel_iplt_end", moduleBase]

def undefined (r : Resolved) (name : String) : Bool :=
  (r.index[name]?).any fun k => r.globals[k]!.owner == .undefined

/-- The PROVIDE names in use: those that are still missing, and those
that the value of another active assignment reads. -/
private def requested (r : Resolved) (s : Scripted.Source) : Nat → HashSet String → HashSet String
  | 0, active => active
  | fuel+1, active =>
    let offers := (s.assignments.filter (·.1.provide)).map (·.1.name)
    let read := (s.activate active.contains).expressions.flatMap Scripted.references
    let next := read.filter fun n => offers.contains n && !active.contains n && (r.undefined n || !r.index.contains n)
    if next.isEmpty then active else requested r s fuel (active.insertMany next)

/-- Give the script's active assignments their names. As in GNU ld, only HIDDEN and
PROVIDE_HIDDEN keep a name inside the file. --defsym takes the place of a PROVIDE. -/
def script (r : Resolved) (s : Scripted.Source) (defined : List String) (lld : Bool) : Resolved × Scripted.Source := Id.run do
  let offers := (s.assignments.filter (·.1.provide)).map (·.1.name)
  let offers := offers.filter (!defined.contains ·)
  let active := requested r s (offers.length+1) (HashSet.ofList (offers.filter r.undefined))
  let s := s.activate active.contains
  let input := fun (name : String) => match (r.index[name]?).map fun k => r.globals[k]!.owner with
    | some (.regular f i) => if (r.files[f]!.symbols[i]!).location == .absolute then 0 else 1
    | _ => 1
  let mut r := r
  for (a,_) in s.assignments do
    let some k := r.index[a.name]? | continue
    -- LLD's own names of the layout stay inside.
    let hide := a.hidden || lld && layoutNames.contains a.name
    r := {r with globals := r.globals.modify k fun g =>
      {g with owner := .layout (s.moving input a.name), visibility := if hide then strict g.visibility 2 else g.visibility}}
  return (r,s)

end Resolved

/-- What a link asks for before it reads a file. -/
structure Request where
  machine : Machine := .x86
  /-- Names that the command refers to. -/
  roots : List String := []
  /-- Those that LLD looks for from the start. -/
  early : List String := []
  source : Option Scripted.Source := none
  /-- Names that --defsym defines. -/
  defined : List String := []
  /-- Keep the first of several definitions. -/
  multiple : Bool := false
  /-- Follow LLD where the linkers treat tentative definitions differently. -/
  lld : Bool := false
  /-- The output, for the names that the layout gives. -/
  form : OutputForm := {}
  /-- With `--gc-sections`, GNU ld drops a section of which only a library has the limits. -/
  gc : Bool := false

namespace Request
variable (q : Request)

private def assignments : List Scripted.Assign := ((q.source.map Scripted.Source.assignments).getD []).map (·.1)

/-- The names that a script always assigns. -/
def assigned : List String :=
  ((q.assignments.filter fun a => !a.provide && a.name != ".").map (·.name)).eraseDups

/-- Without a script there are none. -/
theorem assigned_none (h : q.source = none) : q.assigned = [] := by simp [assigned,assignments,h]

private def offers : List String := (q.assignments.filter (·.provide)).map (·.name)

/-- The names that the layout gives, with their visibility. -/
def boundaries : List (String × Nat) :=
  let names := {q.form with lld := q.lld}.names
  (registerNames q.machine).map (·,2) ++ if q.source.isSome then
    -- In GNU ld, only its own script has `__executable_start`.
    names.filter fun (n,_) => Resolved.scriptNames.contains n && (q.lld || n != "__executable_start" || q.source.any (·.adds)) else names

/-- Names that no library supplies, because the layout gives them. -/
def supplied : Outlook := ⟨HashSet.ofList (q.boundaries.map (·.1) ++ q.assigned ++ q.offers),q.lld⟩

/-- Names to look for: those of the command, and those that a script reads. -/
def wanted : List String :=
  let read := (q.source.map fun s => (s.activate fun _ => false).expressions.flatMap Scripted.references).getD []
  q.roots ++ read.filter fun n => !q.offers.contains n

/-- A script assigns its names before the first file. -/
def begin_ : Result Choosing := do
  let table ← Table.add (Claim.join q.multiple) {}
    ⟨"linker script",(q.assigned.map fun n => ⟨n,0,.assigned⟩).toArray,#[]⟩
  return {machine := q.machine, table, multiple := q.multiple, strictest := q.lld, order := #[.script]}

/-- Names of the layout that a library defines, as those of old linkers do, or uses with a weak reference. The output then has
them too, although nothing else refers to them. No library has `__executable_start`, which linkers only give to programs. -/
def shadowed (r : Resolved) : List String :=
  let open_ := (q.boundaries.filter fun (n,v) => v == 0 && n != "__executable_start").map (·.1)
  r.libraries.toList.flatMap fun l => (l.symbols.toList.filter fun s => (if s.defined then !s.hidden else s.binding == 2) &&
    ((!s.defined || !q.gc || q.lld) && (s.name.startsWith "__start_" || s.name.startsWith "__stop_") || open_.contains s.name)).map (·.name)

def collect (c : Choosing) : Resolved :=
  let r := q.assigned.foldl (fun r n => (r.intern c n id).1) (Resolved.collect c q.wanted)
  let r := r.longest.foldl (fun r n => (r.intern c n id).1) r
  (q.shadowed r).foldl (fun r n => (r.intern c n id).1) r

/-- The names of output sections. In LLD, one can have a name that no input has. In GNU ld, it has no `__start_` and `__stop_` then. -/
def outputs (s : Scripted.Source) (sections : HashSet String) : HashSet String :=
  if !q.lld then sections else s.statements.foldl (init := sections) fun all x => match x with
    | .output o => if Resolved.identifier o.name then all.insert o.name else all
    | _ => all

/-- Give the layout the names that are left, and find the PROVIDE
assignments that are needed. -/
def finish (r : Resolved) : Resolved × Option Scripted.Source := Id.run do
  let table := q.source.map fun s => Scripted.Table.make s (r.files.toList.map (·.path)) <|
    r.files.toList.flatMap fun f => (f.sections.toList.filter fun s => s.alloc && Resolved.identifier s.name).map (·.name)
  let mut sections : HashSet String := {}
  for f in [:r.files.size] do
    for s in r.files[f]!.sections do
      if s.alloc && Resolved.identifier s.name then
        sections := sections.insert ((table.map (·.destination f s.name)).getD s.name)
  let some s := q.source | return ({r with globals := r.globals.map (Resolved.reserve q.boundaries sections)},none)
  sections := q.outputs s sections
  let (done,s) := Resolved.script r s q.defined q.lld
  let done := {done with globals := done.globals.map (Resolved.reserve q.boundaries sections)}
  let names := HashSet.ofList <| r.files.toList.flatMap fun f => (f.sections.toList.filter fun s => s.alloc && Resolved.identifier s.name).map (·.name)
  return (if q.lld then done else {done with globals := done.globals.map (Resolved.settle names)},some s)

end Request

/-- The name that the command asks for at this place. -/
def Input.asked : Input → Option String
  | .asks name => some name
  | _ => none

/-- All names that it asks for, also between the items of a group. -/
def Input.names : Input → List String
  | .asks name => [name]
  | .group items => items.filterMap Input.asked
  | _ => []

/-- Ask for a name between the inputs. It only counts if nothing before mentions it, not even with a weak reference. -/
def Request.ask (q : Request) (c : Choosing) (name : String) : Result Choosing :=
  if !q.wanted.contains name || (c.table.find? name).isSome then .ok c
  else match c.table.need [⟨name,0,true,true⟩] with
    | .error e => .error e
    | .ok table => .ok {c with table}

/-- The first round over a group with such names: the files so far, and the candidates that are left. -/
def Request.round (q : Request) : Choosing → List Input → Result (Choosing × List (List Candidate))
  | c, [] => .ok (c,[])
  | c, x::xs => match x.asked with
    | some name => match q.ask c name with
      | .error e => .error e
      | .ok c => q.round c xs
    | none => match Choosing.search.round c (x.pools q.supplied) with
      | .error e => .error e
      | .ok (c,left) => match q.round c xs with
        | .error e => .error e
        | .ok (c,more) => .ok (c,left ++ more)

/-- What happens to an input before the ordinary search. -/
def Request.enter (q : Request) (c : Choosing) (x : Input) : Result (Choosing × List (List Candidate)) :=
  match x with
  | .group items => if x.names.isEmpty then .ok (c,x.pools q.supplied) else q.round c items
  | x => .ok (c,x.pools q.supplied)

/-- Go through the inputs in GNU ld's order. -/
def Request.walk (q : Request) : Choosing → List Input → Result Choosing
  | c, [] => .ok c
  | c, x::xs => match x.asked with
    | some name => match q.ask c name with
      | .error e => .error e
      | .ok c => q.walk c xs
    | none => match q.enter c x with
      | .error e => .error e
      | .ok (c,pools) => match Choosing.search.settle c pools with
        | .error e => .error e
        | .ok (c,_) => q.walk c xs

/-- Choose the files in GNU ld's order: search an archive once, where it stands. In the end, all names count that the command asks for. -/
def Request.choose (q : Request) (inputs : List Input) : Result Choosing := do
  let c ← q.begin_
  let (later,first) := q.wanted.partition (inputs.flatMap Input.names).contains
  let table ← c.table.need (first.map fun name => ⟨name,0,true,true⟩)
  let c ← q.walk {c with table} inputs
  let table ← c.table.need (later.map fun name => ⟨name,0,true,true⟩)
  return ({c with table} : Choosing).arrange

/-- Both definitions are numbers, and the same one. LLD refuses that for zero. -/
def ObjectFile.concurs (lld : Bool) (a b : ObjectFile) (i j : Nat) : Bool :=
  a.symbols[i]!.location == .absolute && b.symbols[j]!.location == .absolute && a.symbols[i]!.value == b.symbols[j]!.value &&
    !(lld && a.symbols[i]!.value == 0)

/-- The strong definitions in the files of the link, as name, file and symbol. -/
def Choosing.strongs (c : Choosing) : List (String × Nat × Nat) :=
  (List.range c.files.size).flatMap fun f => (c.files[f]!.summary (c.dropped[f]?.getD {})).offers.toList.filterMap fun o =>
    if o.claim == .regular false then some (o.name,f,o.symbol) else none

/-- Each definition concurs with the first one of the name. -/
def Choosing.concurring (lld : Bool) (c : Choosing) : List (String × Nat × Nat) → HashMap String (Nat × Nat) → Bool
  | [], _ => true
  | (n,f,i)::xs, seen => match seen[n]? with
    | none => c.concurring lld xs (seen.insert n (f,i))
    | some (g,j) => c.files[g]!.concurs lld c.files[f]! j i && c.concurring lld xs seen

/-- The files define no name twice, except as the same number. -/
def Choosing.harmless (lld : Bool) (c : Choosing) : Bool := c.concurring lld c.strongs {}

/-- The search finds nothing but such definitions. -/
def Request.harmless (q : Request) (inputs : List Input) : Bool := match ({q with multiple := true} : Request).choose inputs with
  | .ok c => c.harmless false
  | .error _ => false

/-- Resolve in that order. -/
def Resolved.run (q : Request) (inputs : List Input) : Result (Resolved × Option Scripted.Source) := do
  return q.finish (q.collect (← q.choose inputs))
end SystemLink
