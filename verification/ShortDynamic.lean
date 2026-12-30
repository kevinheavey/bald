import ShortLoader

/-! What a correct x86-64 program or shared library with a dynamic section is. `ShortProgram` says what its own sections are in memory, and
that part is the same here. What is new is a name that another file can define. The claim is that in every process, wherever
its files are and in whatever order they are searched, a reference leads to what the loader finds for the name and version that the
inputs ask for (`Dynamic.runs`). The rest of `Dynamic` is about what the file tells the loader and other files. -/
namespace Short

/-! ## The libraries of a link -/

def Object.shared (o : Object) : Bool := num o.bytes 16 2 == 3

/-- All rows of the library's dynamic symbol table. A linker finds their number in the section headers, by the kind SHT_DYNSYM. -/
def Object.rows (o : Object) : List NameRow :=
  ((readSections o.bytes).toList.find? (·.kind == 11)).elim [] fun t => (List.range (t.size/24)).map (nameRow o.bytes)

/-- A linker can use the definition. Number 0 is for names that only the library itself uses. -/
def NameRow.defines (r : NameRow) : Bool :=
  [1,2,10].contains r.bind && r.place != 0 && (r.visibility == 0 || r.visibility == 3) && r.number != 0

/-- A name with a version, as assemblers write it: `f@V`, or `f@@V` for a definition that also counts for plain `f`. -/
def versioned (n v : Name) : Name := n ++ [64] ++ v
def splitName (n : Name) : Name × Option (Name × Bool) :=
  let base := n.takeWhile (· != 64)
  match n.drop base.length with
  | 64 :: 64 :: v => (base,some (v,true))
  | 64 :: v => (base,some (v,false))
  | _ => (base,none)

/-- The names by which an object can ask for this definition. A reference only has one name. -/
def NameRow.names (r : NameRow) : List Name :=
  let full := r.version.toList.map fun v => versioned r.name v.2
  if r.hidden || r.place == 0 && r.version.isSome then full else r.name :: full

/-- A variable with initial values, which can take the place of COMMON storage. -/
def Object.fills (o : Object) (r : NameRow) : Bool := r.bind == 1 && r.kind == 1 && stored o.bytes r.value < o.bytes.size

/-- The library as a file of the link: its definitions count like weak ones, except those that a linker looks for if there is only COMMON storage. What it refers to is
needed from others. Its section keeps the name by which programs ask for the library: that in DT_SONAME, or else that of the file. -/
def Object.opened (o : Object) : Object := if !o.shared then o else { o with
  sections := (tag o.bytes 14).elim o.sections (fun i => #[{ (default : Section) with name := string o.bytes i }])
  symbols := (o.rows.flatMap fun r =>
    if r.defines then r.names.map fun n => { (default : Symbol) with name := n, bind := if o.fills r then 1 else 2, kind := r.kind, place := 0xfff1, value := r.bind }
    else if r.place = 0 ∧ r.bind ≠ 0 then r.names.map fun n => { (default : Symbol) with name := n, bind := r.bind, kind := r.kind } else []).toArray }

def Object.needed (o : Object) : Name := o.sections[0]!.name

def libraries (x : Inputs) : List Object := x.toList.filter (·.shared)

/-- `f@@V` is the definition of `f`. -/
def Symbol.plain (s : Symbol) : Symbol := match splitName s.name with
  | (n,some (_,true)) => {s with name := n}
  | _ => s

/-- The files of the link that are not libraries. -/
def plainObjects (x : Inputs) : Inputs := (x.filter (!·.shared)).map fun o => {o with symbols := o.symbols.map Symbol.plain}

/-- The symbols of an object with the names that decide about visibility. For LLD those are the names in the file, also with `--wrap`. -/
def Object.judged (o : Object) : Array Symbol := if o.lld then (readSymbols o.bytes o.sections).map Symbol.plain else o.symbols

/-- The strictest visibility that any object asks for: STV_INTERNAL (1), STV_HIDDEN (2), STV_PROTECTED (3) and then STV_DEFAULT (0). A name of `--defsym` takes
that of the other name too, but not by LLD's rules. -/
def visibility (x : Inputs) (n : Name) : Nat :=
  let names := n :: (plainObjects x).toList.flatMap fun o => o.symbols.toList.filterMap fun s => if s.name = n ∧ !o.lld then s.same.map (·.1) else none
  (plainObjects x).foldl (fun v o =>
    let table := (o.sections.toList.find? (·.kind == 2)).elim 0 (·.offset)
    o.judged.toList.zipIdx.foldl (fun v (s,i) =>
      let w := byte o.bytes (table+24*i+5) % 4
      if !names.contains s.name || s.bind == 0 || w == 0 then v else if v == 0 then w else min v w) v) 0

/-- The definition that a library of the command has for a name. The first library counts. -/
def supplied (x : Inputs) (n : Name) : Option (Object × NameRow) :=
  (libraries x).findSome? fun o => (o.rows.find? fun r => r.defines && r.names.contains n).map (o,·)

/-- How many objects stand before the library that takes the place of COMMON storage for the name. That is the first one whose variable has initial values, if it stands behind
the storage or before all other libraries with the name. `keeping` can say otherwise. -/
def replacer (x : Inputs) (n : Name) : Option Nat :=
  let has := fun (o : Object) => o.rows.find? fun r => o.shared && r.defines && r.names.contains n
  ((List.range x.size).find? fun i =>
    let before := (x.take i).toList
    !x[i]!.keeps.contains n && (has x[i]!).any x[i]!.fills &&
      (before.all (fun o => (has o).isNone) || before.any fun o => !o.shared && o.symbols.any fun s => s.common && s.plain.name == n)).map fun i => ((x.take i).filter (!·.shared)).size

/-- COMMON storage gives way to a library's variable, unless the name is hidden. -/
def yields (x : Inputs) (n : Name) : Bool := strongest (plainObjects x) n == 2 && (visibility x n == 0 || visibility x n == 3) && (replacer x n).isSome

/-- COMMON storage that gives way is only a reference, and so is a weak definition before the library. One behind it counts. -/
def Symbol.settled (x : Inputs) (i : Nat) (s : Symbol) : Symbol := if s.bind ≠ 0 ∧ yields x s.name ∧ (s.common ∨ (replacer x s.name).any (i < ·)) then {s with place := 0} else s

/-- The files whose sections go into the output. -/
def objects (x : Inputs) : Inputs := (plainObjects x).mapIdx fun i o => {o with symbols := o.symbols.map (·.settled x i)}

/-- A library has such a row for the name. `n` is the name in the object file, perhaps with a version. -/
def spoken (x : Inputs) (counts : Object → NameRow → Bool) (n : Name) : Bool :=
  let names := match splitName n with
    | (base,none) => [base]
    | (base,some (v,default)) => versioned base v :: if default then [base] else []
  (libraries x).any fun o => o.rows.any fun r => r.bind != 0 && counts o r && r.names.any names.contains

/-- A library refers to the name or defines it, so it may see the program's definition. -/
def mentioned (x : Inputs) (n : Name) : Bool := spoken x (fun _ _ => true) n

/-- One type is that of a function and the other that of data. -/
def otherKind (a b : Nat) : Bool := a != 0 && b != 0 && (a == 2 || a == 10) != (b == 2 || b == 10)

/-- The row can stand for something of type `kind`. For LLD each can. -/
def NameRow.suits (kind : Nat) (o : Object) (r : NameRow) : Bool := o.lld || r.place == 0 || !otherKind r.kind kind

/-- A library has to see the program's definition of type `kind`. If each has only a function of this name and the program a variable, or the other way around,
GNU ld decides by the order of the files. -/
def mustShow (x : Inputs) (kind : Nat) (n : Name) : Bool := spoken x (NameRow.suits kind) n

/-- A library of the command needs one that the command doesn't have. Linkers differ in whether they look for it. -/
def behind (x : Inputs) : Bool := (libraries x).any fun o => (tags o.bytes).any fun t => t.1 == 1 && !((libraries x).map (·.needed)).contains (string o.bytes t.2)

/-! ## Which names others can find -/

/-- A line of a version script. -/
structure Rule where
  version : Name
  /-- It stands behind `local:`. -/
  hides : Bool
  /-- A name in which `*` stands for any text and `?` for one character. -/
  pattern : Name
  deriving Repr

/-- The text without comments. Each `/* ... */` becomes a blank, and so does the rest of a line behind `#`. -/
def uncommented : List Char → List Char
  | [] => []
  | '/' :: '*' :: cs => ' ' :: inside cs
  | '#' :: cs => ' ' :: line cs
  | c :: cs => c :: uncommented cs
where
  inside : List Char → List Char
    | [] => []
    | '*' :: '/' :: cs => uncommented cs
    | _ :: cs => inside cs
  line : List Char → List Char
    | [] => []
    | '\n' :: cs => uncommented cs
    | _ :: cs => line cs

/-- The words of a version script. They end at blanks, and each of the four signs is a word of its own. -/
def versionWords (cs : List Char) : List String :=
  ((cs.foldr (fun c ws => if c.isWhitespace then [] :: ws else if "{}:;".toList.contains c then [] :: [c] :: ws else (c :: ws.headD []) :: ws.tail) [[]]).filter (!·.isEmpty)).map String.ofList

/-- The lines of one part, where what is `local` comes last. Other patterns, as in `extern "C++"`, have no meaning here. -/
def rulesIn (version : Name) : (hides : Bool) → List String → Option (List Rule)
  | _, [] => some []
  | hides, "global" :: ":" :: ws => if hides then none else rulesIn version false ws
  | _, "local" :: ":" :: ws => rulesIn version true ws
  | hides, ";" :: ws => rulesIn version hides ws
  | hides, w :: ws => if ["extern",":","{"].contains w then none else (rulesIn version hides ws).map (⟨version,hides,ascii w⟩ :: ·)

/-- `VERSION { global: NAME; local: NAME; } OLDER;`, once for each version. No loader reads which version is older. -/
def rules : (fuel : Nat) → List String → Option (List Rule)
  | _, [] => some []
  | 0, _ => none
  | fuel+1, ws =>
    let part := fun (v : Name) (ws : List String) => do
      let body := ws.takeWhile (· != "}")
      return (← rulesIn v false body) ++ (← rules fuel (((ws.drop body.length).dropWhile (· != ";")).drop 1))
    match ws with
    | "{" :: ws => part [] ws
    | v :: "{" :: ws => part (ascii v) ws
    | _ => none

def readRules (files : List ByteArray) : Option (List Rule) :=
  (files.mapM fun b =>
    let text := uncommented ((slice b 0 b.size).map Char.ofNat)
    let ws := versionWords text
    -- Quotes, sets of characters, escapes and letters beyond ASCII have no meaning here.
    if text.any fun c => "\"[\\/".toList.contains c || 127 < c.toNat then none else rules ws.length ws).map List.flatten

def fits : Name → Name → Bool
  | [], n => n.isEmpty
  | 42 :: p, [] => fits p []
  | 42 :: p, c :: n => fits p (c :: n) || fits (42 :: p) n
  | q :: p, c :: n => (q == 63 || q == c) && fits p n
  | _, [] => false

/-- The rule for a name: one that spells it out, or else the last pattern that shows it, or else the last one. A single `*` counts least. -/
def ruleFor (rs : List Rule) (n : Name) : Option Rule :=
  let all := rs.filter (fits ·.pattern n)
  let last := fun (rs : List Rule) => (rs.filter (!·.hides)).getLast?.or rs.getLast?
  (all.find? (·.pattern == n)).or ((last (all.filter (·.pattern != [42]))).or (last all))

variable (x : Inputs) (c : Request)

/-- With LLD's rules, COMMON storage also stays if it is larger than the library's variable, if a weak definition stands before it, if an object asks for any
visibility, and if the version script spells the name out or hides it. LLD itself always keeps it, but [that is a fault](https://github.com/llvm/llvm-project/issues/73693). -/
def keeping : Inputs := if c.lld ≠ some true then x else
  let rs := (readRules c.script.toList).getD []
  let own := plainObjects x
  let names := own.toList.flatMap fun o => (o.symbols.toList.filter (·.common)).map (·.name)
  let stays := fun (n : Name) => visibility x n != 0 || (own.findSome? fun o => o.symbols.find? fun s => s.name == n && s.bind != 0 && s.place != 0).any (·.bind == 2) ||
    rs.any (·.pattern == n) || (ruleFor rs n).any (·.hides) || (supplied x n).any fun d => d.2.size < (commonSize own n).1
  x.map fun o => {o with keeps := names.eraseDups.filter stays}

/-- The version with which others find a definition, and whether only those that ask for the version do. `n` is its name in the object file.
There is none if the script hides it. -/
def tagged (n : Name) : Option (Option Version × Bool) :=
  let rs := (readRules c.script.toList).getD []
  let tag := fun (v : Name) => if v = [] then none else some (sysvHash v,v)
  match splitName n with
  | (base,some (v,default)) => if (ruleFor (rs.filter (·.version == v)) base).any (·.hides) then none else some (tag v,!default)
  | (base,none) => (ruleFor rs base).elim (some (none,false)) fun r => if r.hides then none else some (tag r.version,false)

/-- The definition of a name in an object: the kind of thing, and the name with its version. -/
def ownDefinition (n : Name) : Option (Nat × Name) :=
  let raw := x.filter (!·.shared)
  let all := (List.range raw.size).flatMap fun o => (List.range raw[o]!.symbols.size).filterMap fun i =>
    let s := (objects x)[o]!.symbols[i]!
    if s.name = n ∧ strength (objects x) o s ≠ 0 then some (strength (objects x) o s,s.kind,raw[o]!.symbols[i]!.name) else none
  (all.find? (·.1 == strongest (objects x) n)).map (·.2)

/-- `--dynamic-list` has the name. -/
def listed (n : Name) : Bool := (ruleFor ((readRules c.lists).getD []) n).isSome

/-- The version of a definition that other files are allowed to find. -/
def offers (n : Name) : Option (Option Version × Bool) :=
  if visibility x n = 0 ∨ visibility x n = 3 then (ownDefinition x n).bind fun d => tagged c d.2 else none

/-- Other files find the definition: every one of a library, and those of a program that the command asks for or that its libraries make it show. -/
def outside (known : Nat → Name → Bool) (n : Name) : Bool := c.shared || c.exports || listed c n || c.shown.any (fits · n) || (ownDefinition x n).any fun d => known d.1 d.2

/-- Other files may find it. -/
def wantedOutside (n : Name) : Bool := outside x c (fun _ => mentioned x) n

/-- They have to. -/
def requiredOutside (n : Name) : Bool := outside x c (mustShow x) n

/-- A library uses its own definition, whatever others define. For an indirect function or a thread-local variable, the options leave this
to the linker, since GNU ld doesn't follow them there. `unasked` has its choice. -/
def bindsOwn (unasked : List Name) (n : Name) : Bool :=
  let kind := (ownDefinition x n).elim 0 (·.1)
  (c.symbolic || !c.lists.isEmpty && !listed c n || c.symbolicFunctions && (kind == 2 || kind == 10)) && (kind != 10 && kind != 6 || unasked.contains n)

/-- The name and version for which the loader has to look, if a reference to `n` leads to whatever the loader finds. A program can
take zero for an optional name that nothing in the link defines, without asking the loader. It is in `unasked` then. -/
def asked (unasked : List Name) (n : Name) : Option (Name × Option Version) :=
  let (base,version) := splitName n
  if visibility x n ≠ 0 then none
  else if (ownDefinition x n).isSome then if c.shared && !bindsOwn x c unasked n then (offers x c n).map (base,·.1) else none
  else if (purpose (objects x) n).isSome || unasked.contains n then none
  else some (base,match supplied x n with
    | some (_,r) => r.version
    | none => version.map fun v => (sysvHash v.1,v.1))

/-! ## References to names that the loader finds -/

/-- The object, section and number of a relocation. -/
abbrev Site := Nat × Nat × Nat

/-- What a linker decides about names that the loader finds. The loader does the right thing in each case. -/
structure Decisions where
  /-- Optional names without a definition, and names of a library for its own things, for which the loader isn't asked. -/
  unasked : List Name := []
  /-- Relocations that stay as they are, for optional names without a definition. -/
  cleared : List Site := []
  /-- Calls that go to the address of the function, as other references do. If a program gives the function an address of its own, there is code that goes on to the function. -/
  direct : List Site := []

/-- The relocation is only for calls: R_X86_64_PLT32 and R_X86_64_PLTOFF64. -/
def Reloc.calls (r : Reloc) : Bool := r.kind == 4 || r.kind == 31

/-- The objects of the link, where each reference to a name that the loader has to find leads to the address that it finds, as to a plain number. `answer` gives this
address with the kind and size of the thing. It gets what the reference needs, whether that is a thread-local variable, and the name with its version. -/
def bound (w : Decisions) (ask : Name → Option (Name × Option Version)) (answer : Need → Bool → Name → Option Version → Option (Nat × Nat × Nat)) (x : Inputs) : Inputs :=
  x.mapIdx fun i o =>
    let found := fun (need : Need) (s : Symbol) => if s.bind = 0 then none else (ask s.name).bind fun (n,v) => answer need (s.kind == 6) n v
    let numbers := fun (need : Need) => o.symbols.map fun s => (found need s).elim default fun (a,kind,size) =>
      { (default : Symbol) with name := s.name, kind, place := 0xfff1, value := a, size }
    { o with
      symbols := o.symbols ++ numbers .address ++ numbers .call
      relocs := o.relocs.mapIdx fun s rs => rs.mapIdx fun n r =>
        let call := r.calls && !w.direct.contains (i,s,n)
        if (found (if call then .call else .address) o.symbols[r.symbol]!).isSome && !w.cleared.contains (i,s,n)
        then {r with symbol := r.symbol+(if call then 2 else 1)*o.symbols.size} else r }

/-- What file `k` of a process finds. The place of a thread-local variable is that in the block of the thread. An entry that stands for a function of another file
has the address of an ordinary function. -/
def Process.answer (p : Process) (k : Nat) (need : Need) (thread : Bool) (n : Name) (v : Option Version) : Option (Nat × Nat × Nat) :=
  (p.find k (if thread then .call else need) n v).map fun f =>
    (if thread then p[k]!.threadPlace f.1 f.2.value else f.address,if f.2.place = 0 then 2 else f.2.kind,f.2.size)

/-- Entry `e` of a file has all that the loader needs to fill in its word. -/
def Process.serves (p : Process) (k : Nat) (e : Fixup) : Prop :=
  e.kind = 36 ∨ e.kind = 5 ∨ (p[k]!.filled (p.find k) e).isSome = true

/-- A late call of a name that no library of the command has, but that one of them needs. A library may leave names to the program, except with `-z defs`. GNU ld can keep such an entry when no code uses it any more.
The claim leaves out what happens with LD_BIND_NOW: the loader then looks for the name at the start. The row gives others no address (a value). -/
def Idle (b : ByteArray) (e : Fixup) : Prop := let r := nameRow b e.symbol
  (c.shared = true → "defs" ∈ c.settings) ∧ e.kind = 7 ∧ eager b = false ∧ r.version = none ∧ r.value = 0 ∧ supplied x r.name = none ∧
    ∃ o ∈ libraries x, ∃ q ∈ o.rows, q.place = 0 ∧ q.bind ≠ 0 ∧ q.bind ≠ 2 ∧ r.name ∈ q.names

/-- File `k` of the process is this one, and it runs: the loader finds everything that the file needs. -/
structure Process.Holds (p : Process) (k : Nat) (b : ByteArray) : Prop where
  here : k < p.length ∧ p[k]!.file = b
  /-- The file is somewhere in memory, aligned as its headers ask. One with type EXEC is where it says. -/
  placed : (∀ h ∈ loads b, p[k]!.bias % max page h.align = 0) ∧ p[k]!.bias ≤ 2^46 ∧ (num b 16 2 = 2 → p[k]!.bias = 0)
  numbers : p.Pairwise fun m n => m.number ≠ n.number
  /-- The thread pointer is at the end of the program's block, and the number of the program is 1. The block of a library can be anywhere. -/
  program : c.shared = false → k = 0 ∧ p[k]!.number = 1 ∧ p[k]!.below = threadSize (headers b)
  found : ∀ e ∈ entries b, p.serves k e ∨ Idle x c b e

/-! ## What others find in the file -/

variable (b : ByteArray) (l : Layout)

/-- This row says all that others have to know about definition `i` of object `o`. -/
def Presents (o i : Nat) (r : NameRow) : Prop :=
  let y := objects x
  let s := y[o]!.symbols[i]!
  let t := s.target o
  let a := l.address y t
  r.name = (splitName s.name).1 ∧ some (r.version,r.hidden) = offers x c s.name ∧
  -- With LLD's rules, `f` of `--wrap f` can have the binding of `__real_f`.
  (r.bind = s.bind ∨ c.lld = some true ∧ s.name ∈ c.wrapped) ∧ r.visibility = visibility x s.name ∧
  l.Has y (.fixed b []) t ∧ r.place ≠ 0 ∧
  -- In a file that moves, SHN_ABS says that the value doesn't.
  (num b 16 2 = 3 → r.kind ≠ 6 → (r.place = 0xfff1 ↔ t matches .number _)) ∧
  -- `--defsym` can name a thread-local variable.
  if s.kind = 6 ∨ s.same.isSome = true ∧ r.kind = 6 then r.kind = 6 ∧ (s.same.isSome = true ∨ r.size = s.size ∨ s.size = 0) ∧ a = (template (headers b)).elim 0 (·.address)+r.value
  -- An indirect function that has a second address is an ordinary function there, under all of its names.
  else if s.kind = 10 then (match l.stub a with
    | none => r.kind = 10 ∧ r.value = a
    | some p => r.kind = 2 ∧ r.value = p)
  -- A linker can take the type and size from a library if the object has none, and the type if the definition is weak.
  else r.value = a ∧ (s.kind = 0 ∧ r.kind ≤ 2 ∨
    if s.common then
      -- COMMON storage grows to the size of a library's variable. Nothing else is there.
      r.kind = 1 ∧ (commonSize y s.name).1 ≤ r.size ∧ (∀ d ∈ supplied x s.name, (d.1.lld = true ∨ d.2.bind = 1) → d.2.kind = 1 → d.2.size ≤ r.size) ∧
      ∀ d ∈ l.data y, d.1 = a ∨ d.1+d.2.1 ≤ a ∨ a+r.size ≤ d.1
    else (r.kind = s.kind ∨ s.bind = 2 ∧ s.kind ≤ 2 ∧ r.kind ≤ 2) ∧ (r.size = s.size ∨ s.size = 0))

/-- The definition is in a section that takes no memory, such as Rust's metadata. Then the row for its name says nothing. -/
def Unloaded (o i : Nat) : Prop := match (objects x)[o]!.symbols[i]!.target o with
  | .inside _ s _ => ((objects x).at_ (o,s)).loaded = false
  | _ => False

/-- The library of the command that has the variable of a copy, and the variable. -/
def copySource (e : Fixup) : Option (Object × NameRow) :=
  let r := nameRow b e.symbol
  supplied x (r.version.elim r.name fun v => versioned r.name v.2)

/-- Others find the row under one of the names that a library has for a copied variable. It can lack the version. -/
def Shares (r : NameRow) : Prop :=
  ∃ e ∈ entries b, e.kind = 5 ∧ r.value = e.site ∧ ∃ d ∈ copySource x b e, ∃ q ∈ d.1.rows,
    q.defines = true ∧ q.value = d.2.value ∧ r.name = q.name ∧ (r.version = q.version ∨ r.version = none) ∧ r.kind = q.kind ∧ r.size = q.size

/-- Each hash table leads to all that others can find, and to nothing else. -/
structure Exports : Prop where
  /-- All tables lead to the same rows. -/
  alike : tables b ≠ [] ∧ ∀ t ∈ tables b, ∀ u ∈ tables b, ∀ n, ∀ i ∈ t n, (nameRow b i).place ≠ 0 ∨ (nameRow b i).value ≠ 0 → i ∈ u n
  /-- With `--gc-sections`, a program can leave out what only `-E` or a list asks for. -/
  complete : ∀ o i, Wins (objects x) o i → let s := (objects x)[o]!.symbols[i]!
    (offers x c s.name).isSome = true → requiredOutside x c s.name = true →
      (∃ t ∈ tables b, ∃ j ∈ t (splitName s.name).1, Presents x c b l o i (nameRow b j)) ∨ Unloaded x o i ∨
      c.collect = true ∧ c.shared = false ∧ (ownDefinition x s.name).all (fun d => !mentioned x d.2) = true ∧ (o,s.place) ∉ l.kept
  honest : ∀ t ∈ tables b, ∀ n, ∀ j ∈ t n, let r := nameRow b j
    r.place ≠ 0 →
      (∃ o i, Wins (objects x) o i ∧ (Presents x c b l o i r ∧ (wantedOutside x c (objects x)[o]!.symbols[i]!.name = true ∨ behind x = true) ∨ Unloaded x o i ∧ (splitName (objects x)[o]!.symbols[i]!.name).1 = r.name)) ∨ (c.shared = false ∧ Shares x b r) ∨
      -- Names of the linker, such as `_end`, and the versions themselves.
      (∃ q ∈ purpose (objects x) r.name, ownDefinition x r.name = none ∧ Serves (objects x) (.fixed b []) l (some r.value) q) ∨
      r.place = 0xfff1 ∧ ∃ v ∈ versions b, v.version.2 = r.name
  /-- A file that asks for a name without a version doesn't find a hidden one. The row for the address of a library's function is only hidden if the library's is. -/
  hidden : ∀ t ∈ tables b, ∀ n, ∀ j ∈ t n, let r := nameRow b j
    r.place = 0 → r.value ≠ 0 → r.hidden = true → ∃ d ∈ supplied x (r.version.elim r.name fun v => versioned r.name v.2), d.2.hidden = true

/-! ## What the loader is told -/

/-- The loader protects none of these bytes. -/
def Unprotected (a n : Nat) : Prop := ∀ h ∈ headers b, h.kind = 0x6474e552 →
  let first := h.address/page*page
  let last := (h.address+h.size)/page*page
  last ≤ first ∨ a+n ≤ first ∨ last ≤ a

/-- The tags that this description knows. Others could tell the loader something, such as DT_REL, DT_TEXTREL or DT_FILTER. DT_DEBUG (21) is for debuggers, and
the last two are for the code by which older versions of glibc fill in a descriptor late. -/
def knownTags : List Nat := List.range' 1 16 ++ [20,21] ++ List.range' 23 8 ++ [32,33,35,36,37,0x6ffffef5,0x6ffffff0,0x6ffffff9,0x6ffffffb,0x6ffffffc,0x6ffffffd,
  0x6ffffffe,0x6fffffff,0x6ffffef6,0x6ffffef7,0x6ffffdf4]

/-- The file has all of these bytes, and they are in memory together. -/
def Present (a n : Nat) : Prop := n = 0 ∨ ∃ h ∈ loads b, h.address ≤ a ∧ a+n ≤ h.address+h.stored

/-- A search in a hash table stays in memory and ends, for any name. -/
structure Searchable : Prop where
  /-- DT_GNU_HASH: each bucket is empty, or the last of its rows has a hash with the lowest bit. -/
  gnu : ∀ t ∈ tag b 0x6ffffef5, let word := fun a => numberAt b a 4
    let buckets := t+16+8*word (t+8)
    let hash := fun i => buckets+4*word t+4*(i-word (t+4))
    0 < word t ∧ 0 < word (t+8) ∧ Present b t (16+8*word (t+8)+4*word t) ∧ ∀ k < word t, let first := word (buckets+4*k)
      first = 0 ∨ word (t+4) ≤ first ∧ ∃ last ≥ first, word (hash last) % 2 = 1 ∧ Present b (hash first) (4*(last-first+1))
  /-- DT_HASH: following the rows from any bucket leads to row 0. -/
  sysv : ∀ t ∈ tag b 4, let word := fun i => numberAt b (t+4*i) 4
    let next := fun i => word (2+word 0+i)
    0 < word 0 ∧ Present b t (4*(2+word 0+word 1)) ∧ (∀ i < word 0+word 1, word (2+i) < word 1) ∧ ∀ k < word 0, ∃ n, Nat.repeat next n (word (2+k)) = 0

/-- The entries make sense: each is of a kind that the loader knows, and changes bytes of its own that can be written. -/
structure Orders : Prop where
  known : ∀ e ∈ entries b, [8,37].contains e.kind ∧ e.symbol = 0 ∨ [16,17,18,36].contains e.kind ∨ [1,5,6,7,32,33].contains e.kind ∧ e.symbol ≠ 0
  /-- An entry without a name has the number of the first row, and glibc looks there if it has to find something. -/
  unnamed : ∀ e ∈ entries b, e.symbol = 0 → (nameRow b 0).bind = 0
  /-- glibc ignores the addend of these, as the specification says, and musl adds it. -/
  plain : ∀ e ∈ entries b, [6,7,16].contains e.kind → e.addend = 0
  apart : (entries b).Pairwise fun e f => e.site+e.width b ≤ f.site ∨ f.site+f.width b ≤ e.site
  writable : ∀ e ∈ entries b, ∀ i < e.width b, access b (e.site+i) &&& 2 = 2
  /-- The loader takes the first DT_RELACOUNT entries of DT_RELA for R_X86_64_RELATIVE without a look at them. -/
  counted : ∀ e ∈ (((tag b 7).elim [] fun a => records b a ((tag b 8).getD 0)).take ((tag b 0x6ffffff9).getD 0)), e.kind = 8
  /-- The size of each kind of record, and that DT_JMPREL has the same kind as DT_RELA. The loader needs the last one to look at DT_JMPREL. -/
  sizes : (∀ t ∈ [(9,24),(11,24),(20,7),(37,8)], ∀ v ∈ tag b t.1, v = t.2) ∧ ((tag b 23).isSome = true → (tag b 20).isSome = true)
  understood : ∀ t ∈ tags b, t.1 ∈ knownTags
  /-- The tables of entries and names are in memory: DT_RELA, DT_JMPREL, DT_RELR and DT_STRTAB, each with its size. -/
  inside : ∀ t ∈ [(7,8),(23,2),(36,35),(5,10)], ∀ a ∈ tag b t.1, ∃ n ∈ tag b t.2, Present b a n
  searchable : Searchable b
  /-- What a program header names is in memory at its address: the dynamic section, notes, the first values of thread-local variables and more. The size of notes (PT_NOTE and PT_GNU_PROPERTY)
  is that in memory. -/
  headers : ∀ h ∈ headers b, h.stored ≤ h.size ∧ (h.kind = 4 ∨ h.kind = 0x6474e553 → h.size = h.stored) ∧ (h.stored = 0 ∨ ∃ g ∈ loads b, g.address ≤ h.address ∧ h.address+h.stored ≤ g.address+g.stored ∧ h.offset+g.address = g.offset+h.address)
  /-- Only the names of libraries can repeat. -/
  directory : (((tags b).map (·.1)).filter (· != 1)).Nodup

/-- The code for a call that the loader binds late: `push $i; jmp HEAD`, where the head is the same for all: `push GOT+8(%rip); jmp *GOT+16(%rip)`. The code at the
third word of the GOT fills in the word of entry `i` in DT_JMPREL. Some jumps have the prefix `bnd`, and `endbr64` can come first. -/
def Late (i : Nat) (e : Fixup) : Prop :=
  let m : Memory := fun a => (mapped b a).map .byte
  let has := fun (a : Nat) (code : List Nat) => ∀ i < code.length, m (a+i) = some (.byte code[i]!) ∧ access b (a+i) &&& 1 = 1
  let a := wordAt b e.site
  ∃ got ∈ tag b 3, ∃ front ∈ [[],[0xf3,0x0f,0x1e,0xfa]], ∃ one ∈ [[],[0xf2]], ∃ two ∈ [[],[0xf2]], ∃ head,
    let p := a+front.length
    has a (front ++ [0x68]) ∧ m.number (p+1) 4 = some i ∧ has (p+5) (one ++ [0xe9]) ∧ m.names (p+6+one.length) 4 (-4) = some head ∧
    has head [0xff,0x35] ∧ m.names (head+2) 4 (-4) = some (got+8) ∧ has (head+6) (two ++ [0xff,0x25]) ∧ m.names (head+8+two.length) 4 (-4) = some (got+16) ∧
    -- The loader writes these words before it protects anything, and takes them for the work of another tool if they aren't zero.
    wordAt b (got+8) = 0 ∧ wordAt b (got+16) = 0 ∧ (∀ i < 16, access b (got+8+i) &&& 2 = 2) ∧ Unprotected b e.site 8

/-- The alignment of the section around an address of a library. -/
def alignmentAt (b : ByteArray) (a : Nat) : Nat := ((readSections b).toList.zipIdx.findSome? fun (s,i) =>
  let first := num b (num b 40 8+64*i+16) 8
  if s.loaded && !s.threads && first ≤ a && a < first+s.size then some s.align else none).getD 1

/-- The program has a variable of a library in its own memory. All of it is there, aligned as in the library, and all its names lead to it. -/
def Copied (e : Fixup) : Prop :=
  let r := nameRow b e.symbol
  -- The loader wouldn't look for a name with another visibility.
  c.shared = false ∧ r.place ≠ 0 ∧ (r.visibility = 0 ∨ r.visibility = 3) ∧ r.bind ≠ 0 ∧ r.value = e.site ∧ ∃ d ∈ copySource x b e, let v := d.2.value
    d.2.visibility = 0 ∧ d.2.kind ≤ 1 ∧ d.2.size = r.size ∧
    e.site % Nat.gcd (alignmentAt d.1.bytes v) v = 0 ∧
    (∀ i < r.size, access b (e.site+i) % 8 = 6) ∧
    -- What the library can write stays writable.
    (access d.1.bytes v &&& 2 = 2 → Unprotected d.1.bytes v r.size → Unprotected b e.site r.size) ∧
    ∀ q ∈ d.1.rows, q.defines = true → q.value = v → q.kind ≤ 1 → q.size ≤ r.size ∧
      -- The loader finds the definition of the program or of an earlier library for some names. A weak name can be missing if the program doesn't use it.
      ∀ n ∈ q.names, ownDefinition x n = none → supplied x n = some (d.1,q) → (q.bind = 1 ∨ ∃ o ∈ objects x, ∃ s ∈ o.symbols, s.bind ≠ 0 ∧ s.name = n) →
        ∃ t ∈ tables b, ∃ j ∈ t q.name, let r := nameRow b j; r.place ≠ 0 ∧ r.value = e.site ∧ (r.version = q.version ∨ r.version = none) ∧
          -- A file that asks without a version doesn't find a hidden one.
          (r.hidden = true → q.hidden = true)

/-- The libraries that the file asks for: DT_NEEDED. -/
def neededNames : List Name := ((tags b).filter (·.1 == 1)).map (string b ·.2)

/-- The files of the link. A library that `--as-needed` made optional isn't one of them if the output doesn't ask for it. -/
def taken : Inputs := x.filter fun o => !(o.shared && o.member) || (neededNames b).contains o.needed

/-- By LLD's rules, a program also shows others the names that a library mentions which isn't needed in the end. -/
def seen : Request :=
  let left := (libraries x).filter fun o => o.member && !(neededNames b).contains o.needed
  if c.lld ≠ some true ∨ c.shared then c else {c with shown := c.shown ++ left.flatMap fun o => (o.rows.filter (·.bind != 0)).flatMap (·.names)}

/-- Settings behind `-z` for the loader, with their bits in DT_FLAGS_1. -/
def loaderFlags : List (String × Nat) := [("global",2),("nodelete",8),("loadfltr",0x10),("initfirst",0x20),("nodlopen",0x40),("origin",0x80),("interpose",0x400),("nodefaultlib",0x800)]

/-- Settings that this description needs no words for: they are about protection, the layout or errors. -/
def settings : List String := ["now","lazy","defs","undefs","relro","norelro","text","nocopyreloc","noexecstack","combreloc","separate-code","noseparate-code",
  "pack-relative-relocs","nopack-relative-relocs","unique","nounique"] ++ loaderFlags.map (·.1)

/-- A program refers to the name, but nothing in the link defines it, and no object insists on it. -/
def Optional (n : Name) : Prop := c.shared = false ∧ supplied x n = none ∧ ownDefinition x n = none ∧
  ∀ o ∈ objects x, ∀ s ∈ o.symbols, s.name = n → s.bind = 0 ∨ s.bind = 2

/-- The file asks for the libraries of the command, and for nothing that the command doesn't give it a reason for. -/
structure Requests (w : Decisions) : Prop where
  /-- A program names the loader that the command names, with a zero behind it. -/
  loader : c.shared = true ∨ ∃ h ∈ (headers b).find? (·.kind == 3), some (text b h.offset) = c.loader ∧ h.stored = (text b h.offset).length+1
  /-- The loader gets the address of the program headers from the kernel. PT_PHDR (6) has their address in the file, and the difference is how far
  the program was moved. -/
  located : c.shared = true ∨ (∀ h ∈ headers b, h.kind = 6 → stored b h.address = num b 32 8) ∧ (num b 16 2 = 3 → ∃ h ∈ headers b, h.kind = 6)
  /-- The libraries of the link in the order of the command, each once. -/
  needed : neededNames b = ((libraries x).map (·.needed)).eraseDups
  /-- DT_SONAME, and DT_RUNPATH or DT_RPATH. -/
  named : (tag b 14).map (string b) = c.soname ∧ let paths := if c.paths = [] then none else some ([58].intercalate c.paths)
    (tag b 29).map (string b) = (if c.oldPaths then none else paths) ∧ (tag b 15).map (string b) = if c.oldPaths then paths else none
  /-- The loader has to find each name that it insists on: in this file, in a library of the command, or, if this is a library, in the program that loads it.
  An object or `-u` insists on that name, too, at some version. If one insists on just what the row asks for, the file does so as well. -/
  names : ∀ e ∈ entries b, let r := nameRow b e.symbol
    let insists := fun (n : Name) => n ∈ c.asked ∨ ∃ o ∈ objects x, ∃ s ∈ o.symbols, s.name = n ∧ s.bind ≠ 0 ∧ s.bind ≠ 2
    e.symbol = 0 ∨ e.kind = 5 ∨ r.place ≠ 0 ∧ (∃ t ∈ tables b, e.symbol ∈ t r.name) ∨ r.place = 0 ∧ r.visibility = 0 ∧
      (r.bind = 2 ∧ (∀ n, insists n → asked x c [] n ≠ some (r.name,r.version)) ∨ r.bind ≠ 2 ∧ (∃ n, insists n ∧ (splitName n).1 = r.name) ∧
      ((supplied x (r.version.elim r.name fun v => versioned r.name v.2)).isSome = true ∨ c.shared = true ∧ "defs" ∉ c.settings ∧ r.version = none ∨ Idle x c b e))
  /-- The loader follows the records of versions until one has no next. That is the last one by their number too. The format of all records is number 1. -/
  records : (∀ p ∈ versionTable b 0x6ffffffe 12 ++ versionTable b 0x6ffffffc 16, numberAt b p 2 = 1) ∧ let last := fun (next : Nat) (ps : List Nat) => ∀ p ∈ ps.getLast?, numberAt b (p+next) 4 = 0
    last 12 (versionTable b 0x6ffffffe 12) ∧ last 16 (versionTable b 0x6ffffffc 16) ∧ ∀ p ∈ versionTable b 0x6ffffffe 12, last 12 (neededBy b p)
  /-- Each number of a version stands for one, and only for one. -/
  numbered : ((versions b).map (·.number)).Nodup ∧ ∀ i, (∃ e ∈ entries b, e.symbol = i) ∨ (∃ t ∈ tables b, ∃ n, i ∈ t n) → (nameRow b i).number < 2 ∨ (nameRow b i).version ≠ none
  /-- glibc only accepts DT_RELR (36) from a file that asks its C library for a version of this name. -/
  packed : (tag b 36).isSome = true → ∀ v ∈ versions b, v.library = some (ascii "libc.so.6") →
    ∃ w ∈ versions b, w.library = v.library ∧ w.version.2 = ascii "GLIBC_ABI_DT_RELR"
  versions : ∀ v ∈ versions b, ∀ lib ∈ v.library, v.flags &&& 2 = 2 ∨ ∃ o ∈ libraries x, o.needed = lib ∧ ∃ w ∈ versions o.bytes, w.library = none ∧ w.version = v.version
  optional : ∀ n ∈ w.unasked, (ownDefinition x n).isSome = true ∨ Optional x c n
  /-- Such a word holds zero although the loader looks for the name elsewhere. No library of the link has it, so all of its references are zero with them. -/
  cleared : ∀ s ∈ w.cleared, ∃ r ∈ (objects x)[s.1]!.relocs[s.2.1]![s.2.2]?, Optional x c (objects x)[s.1]!.symbols[r.symbol]!.name ∧
    ∃ f ∈ formula r.kind, f.1 = .plain ∨ f.1 = .relative
  /-- How the loader treats the file as a whole. -/
  flags : (∀ s ∈ c.settings, s ∈ settings ∨ s.startsWith "max-page-size=" = true ∨ s.startsWith "common-page-size=" = true) ∧
    (itselfFirst b = true → c.symbolic = true) ∧
    (eager b = true ↔ (c.settings.filter fun s => s == "now" || s == "lazy").getLast? = some "now") ∧
    -- DT_GNU_FLAGS_1: `dlmopen` shares this file between all namespaces.
    (tag b 0x6ffffdf4).getD 0 = (if c.lld ≠ some true ∧ (c.settings.filter fun s => s == "unique" || s == "nounique").getLast? = some "unique" then 1 else 0) ∧
    (c.shared = true → (∀ f ∈ loaderFlags, (tag b 0x6ffffffb).getD 0 &&& f.2 ≠ 0 ↔ f.1 ∈ c.settings) ∧
      -- DF_1_PIE marks a program, which the loader doesn't take for a library.
      (tag b 0x6ffffffb).getD 0 &&& 0x08000000 = 0 ∧
      -- DF_STATIC_TLS: the block of this library has to be at a fixed distance from the thread pointer.
      ((∃ e ∈ entries b, e.kind = 18) → (tag b 30).getD 0 &&& 16 = 16))
  understood : (readRules c.script.toList).isSome = true ∧ (readRules c.lists).isSome = true ∧ ¬(c.shared = true ∧ (c.lists ≠ [] ∨ c.shown ≠ []) ∧ c.symbolic = true)

/-- The loader finds the constructors and destructors, in order. -/
structure Starts : Prop where
  /-- DT_INIT and DT_FINI are functions of the program. -/
  functions : ∀ f ∈ [(12,c.init),(13,c.fini)], (∀ o i, Wins (objects x) o i → (objects x)[o]!.symbols[i]!.name = f.2 →
      let t := (objects x)[o]!.symbols[i]!.target o
      l.Has (objects x) (.fixed b []) t ∧ tag b f.1 = some (l.address (objects x) t)) ∧ (ownDefinition x f.2 = none → tag b f.1 = none)
  /-- DT_PREINIT_ARRAY, DT_INIT_ARRAY and DT_FINI_ARRAY, with their sizes. -/
  rows : ∀ f ∈ [(".preinit_array",32,33),(".init_array",25,27),(".fini_array",26,28)], let name := ascii f.1
    ∃ stop, Row (objects x) (.fixed b []) l name false stop ∧ (tag b f.2.2).getD 0 = stop-l.first name ∧
      (l.row name ≠ [] → tag b f.2.1 = some (l.first name) ∧ (c.shared = true → f.1 ≠ ".preinit_array"))

/-! ## All together -/

/-- `b` is right for these inputs, with its parts at the places in `l`. -/
structure Dynamic (w : Decisions) : Prop where
  orders : Orders b
  requests : Requests x c b w
  starts : Starts x c b l
  exports : Exports x c b l
  copied : ∀ e ∈ entries b, e.kind = 5 → Copied x c b e
  /-- The loader only knows how to wait with functions. The others in the same table are descriptors and resolvers. -/
  late : eager b = false → ∀ q ∈ (((tag b 23).elim [] fun a => records b a ((tag b 2).getD 0)).zipIdx), q.1.kind = 7 ∧ Late b q.2 q.1 ∨ q.1.kind = 36 ∨ q.1.kind = 37
  /-- In every process with this file, each reference leads to what the loader finds, and the program is as in `Program`. -/
  runs : ∀ (p : Process) k, p.Holds x c k b → let m := p[k]!
    let g := m.image (p.find k) fun n => p.find? (·.number = n)
    let y := bound w (asked x c w.unasked) (p.answer k) (objects x)
    Program y g (l.shift m.bias) c ∧
    -- A function of a library that has an address in the program runs when that is called.
    ∀ t ∈ tables b, ∀ n, ∀ j ∈ t n, let r := nameRow b j
      r.place = 0 → r.value ≠ 0 → c.shared = false ∧ ∀ f ∈ p.find k .call r.name r.version, (l.shift m.bias).Jumps y g.memory (m.bias+r.value) f.word

/-- The file is a correct program or library for these inputs and this request. -/
def DynamicLinks : Prop :=
  Mappable (c.moves || c.shared) b ∧ (c.shared = false → Visible b) ∧ Single (objects x) ∧ ∃ l w, Dynamic x c b l w

/-- The file is a correct output for the words of a linker's command, given what each path holds. A program without libraries needs no loader. -/
def CorrectOutput (files : Name → Option ByteArray) (words : List String) (b : ByteArray) : Prop :=
  ∃ x c, (Command.inputs files words Object.opened).map (fun r => (keeping r.1 r.2,r.2)) = some (x,c) ∧
    (DynamicLinks (taken x b) (seen x c b) b ∨ libraries x = [] ∧ c.shared = false ∧ Links x b c)

end Short
