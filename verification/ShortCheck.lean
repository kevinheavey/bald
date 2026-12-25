import ShortProgram
import Std.Data.HashMap

/-! Checks the short description on real files. `solve` looks for the layout and is not trusted: it follows
the references of the program from its entry point, whichever linker made the file. `check` then
tests every clause of `Program` for that layout. -/
namespace Short.Check
open Std

/-- The definitions of all names, computed once. -/
structure Bound where
  x : Inputs
  globals : HashMap (List Nat) (Nat × Nat × Nat)
  drops : Array (Array Bool)
  deriving Inhabited

def bind (x : Inputs) : Bound := Id.run do
  let mut seen : HashMap (List Nat) Nat := {}
  let mut drops := #[]
  for o in [:x.size] do
    let mut row := Array.replicate x[o]!.sections.size false
    for (n,ss) in x[o]!.groups do
      match seen[n]? with
      | some _ => for s in ss do row := row.setIfInBounds s true
      | none => seen := seen.insert n o
    drops := drops.push row
  let mut globals : HashMap (List Nat) (Nat × Nat × Nat) := {}
  for o in [:x.size] do
    for i in [:x[o]!.symbols.size] do
      let s := x[o]!.symbols[i]!
      if s.same.isSome then globals := globals.insert s.name (4,o,i); continue
      if s.bind == 0 || s.place == 0 then continue
      let gone := !s.common && !s.absolute && drops[o]![s.place]!
      let n := if s.common then 2 else if gone then 0 else if s.bind == 2 then 1 else 3
      if n == 0 then continue
      if (globals[s.name]?).all (·.1 < n) then globals := globals.insert s.name (n,o,i)
  return ⟨x,globals,drops⟩

/-! ## Selecting files -/

/-- The same as `select`, with tables of the names that are needed and defined so far. -/
structure Picked where
  x : Inputs := #[]
  groups : HashMap (List Nat) Unit := {}
  needs : HashMap (List Nat) Unit := {}
  /-- All global names so far, and those with a weak reference. -/
  known : HashMap (List Nat) Unit := {}
  weak : HashMap (List Nat) Unit := {}
  /-- The strongest definition of each name. -/
  has : HashMap (List Nat) Nat := {}

def Picked.add (p : Picked) (o : Object) : Picked := Id.run do
  let mut lost : HashMap Nat Unit := {}
  let mut groups := p.groups
  for (n,ss) in o.groups do
    if groups.contains n then for s in ss do lost := lost.insert s ()
    groups := groups.insert n ()
  let mut needs := p.needs
  let mut has := p.has
  let mut known := p.known
  let mut weak := p.weak
  for s in o.symbols do
    if s.bind == 0 then continue
    known := known.insert s.name ()
    if s.place == 0 then
      if s.bind != 2 then needs := needs.insert s.name () else weak := weak.insert s.name ()
    else
      let k := if s.same.isSome then 4 else if s.common then 2 else if !s.absolute && lost.contains s.place then 0
        else if s.bind == 2 then 1 else 3
      if k > has.getD s.name 0 then has := has.insert s.name k
  return ⟨p.x.push o,groups,needs,known,weak,has⟩

def Picked.wants (p : Picked) (m : Candidate) : Bool :=
  m.2 || m.1.symbols.any fun s => s.bind != 0 && s.place != 0 &&
    let k := p.has.getD s.name 0
    (k == 0 && p.needs.contains s.name || k == 2 && s.bind != 2 && !s.common && s.kind != 2)

def Picked.settle (p : Picked) (g : Group) : Picked := Id.run do
  let mut p := p
  let mut left := g
  let mut again := true
  while again do
    again := false
    let mut next := []
    for pool in left do
      let mut pool := pool
      let mut more := true
      while more do
        more := false
        let mut rest := []
        for m in pool do
          if p.wants m then p := p.add m.1; more := true; again := true else rest := m :: rest
        pool := rest.reverse
      next := pool :: next
    left := next.reverse
  return p

/-- The same as `selectAhead`, with tables. -/
def pickAhead (asked late wrapped : List Name) (files : Array Candidate) : Inputs × List Name × HashMap Name Nat := Id.run do
  let mut p : Picked := {needs := HashMap.ofList (asked.map (·,()))}
  let mut offers : HashMap Name Nat := {}
  let mut taken : HashMap Nat Unit := {}
  let mut used : List Name := []
  let wraps := wrapped.eraseDups.toArray
  -- As in `awaited`: whether a name without a definition has a strong reference, and whether an object or the command has one at all.
  let mut waits : HashMap Name (Bool × Bool) := HashMap.ofList (asked.map (·,(true,true)))
  let refer := fun (waits : HashMap Name (Bool × Bool)) (o : Object) =>
    let object := num o.bytes 16 2 != 3
    o.symbols.foldl (init := waits) fun t s => if s.bind == 0 || s.place != 0 then t else
      t.insert s.name (match t[s.name]? with
        | none => (s.bind != 2,object)
        | some (strong,own) => if !object then (strong,own) else if own then (strong || s.bind != 2,true) else (s.bind != 2,true))
  let named := HashMap.ofList (late.map (·,()))
  for i in [:files.size+1+3*wraps.size] do
    let mut todo := late
    if i < files.size then
      let m := files[i]!
      if m.2 || m.1.symbols.any fun s => s.bind != 0 && s.place != 0 && p.has.getD s.name 0 == 0 && (waits[s.name]?).any (·.1) then
        p := p.add m.1
        waits := refer waits m.1
        todo := m.1.needs
      else
        for s in m.1.symbols do if s.bind != 0 && s.place != 0 then offers := offers.insertIfNew s.name i
        continue
    else if i > files.size then
      -- Three steps for each name, as in `fetchWrapped`.
      let (k,step) := ((i-files.size-1)/3,(i-files.size-1)%3)
      let f := wraps[k]!
      let real := ascii "__real_" ++ f
      let has := fun (n : Name) => p.known.contains n || offers.contains n
      if step == 0 then if has f then used := used ++ [f] else continue
      else if used.getLast? != some f then continue
      let strongest := p.has.getD f 0
      let weak := if strongest != 0 then strongest == 1 else !p.needs.contains f && !named.contains f && p.weak.contains f
      if step == 0 && weak || step == 1 && (weak || !has real) then continue
      todo := [if step == 0 then ascii "__wrap_" ++ f else if step == 1 then f else real]
    while true do
      let n :: ns := todo | break
      todo := ns
      if p.has.getD n 0 != 0 then continue
      let some j := offers[n]? | continue
      if taken.contains j then continue
      taken := taken.insert j ()
      p := p.add files[j]!.1
      waits := refer waits files[j]!.1
      todo := files[j]!.1.needs ++ ns
  return (p.x,used,p.has)

def inputs (files : Name → Option ByteArray) (words : List String) (opened : Object → Object := id) : Option (Inputs × Request) :=
  (Command.of files words).bind fun c =>
    let r := c.request
    let all := c.items.flatten.flatten
    let aliased := fun (x : Inputs) => if r.defined.isEmpty then x else
      let g := bind x
      let kind := fun (n : Name) => (g.globals[n]?).map fun (_,o,i) => x[o]!.symbols[i]!.kind
      let same := fun (s : Symbol) => if s.same.any (fun (n,plus) => plus == 0 && kind n == some 10) then {s with kind := 10} else s
      x.map fun o => {o with symbols := o.symbols.map same}
    if r.lld = some true then
      let mixed := (r.defined.flatMap fun d => d.1 :: d.2.1.toList).any fun n =>
        r.wrapped.any fun f => [f,ascii "__wrap_" ++ f,ascii "__real_" ++ f].contains n
      let library := fun (o : Object) => num o.bytes 16 2 == 3
      if mixed || !r.wrapped.isEmpty && all.any (library ·.1) then none else
      let late := (if r.shared && r.entry == ascii "_start" then [] else [r.entry]) ++ r.defined.filterMap (·.2.1)
      let (x,used,has) := pickAhead r.asked late r.wrapped (onceEach (all.map fun m => (if library m.1 then opened m.1 else m.1,m.2))).toArray
      if x.any fun o => library o && o.symbols.any fun s => s.place != 0 && s.kind == 1 && has.getD s.name 0 == 2 then none else
      some (aliased (r.own ++ if used.isEmpty then x else x.map (redirect used)),r)
    else
    let items := c.items.map (·.map (·.map fun m => (opened (r.wrap m.1),m.2)))
    let start : Picked := {needs := HashMap.ofList (r.names.map (·,()))}
    let picked := items.zipIdx.foldl (init := r.own.foldl Picked.add start) fun p (g,i) =>
      let asked := (c.asks.filter fun a => a.1 == i && !p.known.contains a.2).map (·.2)
      {p with needs := asked.foldl (·.insert · ()) p.needs}.settle g
    some (aliased picked.x,r)

/-- All files that a command can name: those on it, libraries in its directories, and the files that scripts name. -/
def gather (words : List String) : IO (Std.HashMap Name ByteArray) := do
  let directories := ((words.filter (·.startsWith "-L")).map (·.drop 2 |>.toString)) ++ ((words.zip (words.drop 1)).filter (·.1 == "-L")).map (·.2)
  let libraries := (words.filter (·.startsWith "-l")).flatMap fun w => directories.map fun d =>
    let n := (w.drop 2).toString
    if n.startsWith ":" then s!"{d}/{n.drop 1}" else s!"{d}/lib{n}."
  let libraries := libraries.flatMap fun p => if p.endsWith "." then [p ++ "so",p ++ "a"] else [p]
  let mut out := {}
  let mut todo := libraries ++ words.filter (!·.startsWith "-") ++ (words.filter fun w => w.startsWith "--" && w.contains '=').map fun w =>
    "=".intercalate ((w.splitOn "=").drop 1)
  while true do
    let path :: rest := todo | break
    todo := rest
    if out.contains (ascii path) || !(← System.FilePath.pathExists path) || (← System.FilePath.isDir path) then continue
    let b ← IO.FS.readBinFile path
    out := out.insert (ascii path) b
    if slice b 0 8 == ascii "!<thin>\n" then
      -- With this file system each file holds its own path.
      let directory := ((ascii path).reverse.dropWhile (· != 47)).reverse
      todo := (members (fun p => some ⟨(p.map Nat.toUInt8).toArray⟩) directory b).map (fun p => String.ofList (p.toList.map fun c => Char.ofNat c.toNat)) ++ todo
    else if b.size < 10000 && (pool (fun _ => none) false [] b).isNone then todo := (scriptWords b).flatMap (fun w =>
      if w.contains '/' then [w] else directories.map fun d => if w.startsWith "-l" then s!"{d}/lib{w.drop 2}.a" else s!"{d}/{w}") ++ todo
  return out

def Bound.refers (g : Bound) (o i : Nat) : Option (Target × Nat) :=
  let s := g.x[o]!.symbols[i]!
  if s.bind == 0 then if s.place == 0 then none else some (s.target o,s.kind)
  else match g.globals[s.name]? with
    | some (_,p,j) => let t := g.x[p]!.symbols[j]!; some (t.target p,t.kind)
    | none => some (.open_ s.name (s.bind == 2),0)

def Bound.size (g : Bound) (o i : Nat) : Nat :=
  let s := g.x[o]!.symbols[i]!
  if s.bind == 0 then s.size else (g.globals[s.name]?).elim 0 fun (_,p,j) =>
    let d := g.x[p]!.symbols[j]!
    if d.common then (commonSize g.x d.name).1 else d.size

/-- A program at one address, with tables for a quick look into its memory. -/
structure Ready where
  file : ByteArray
  bias : Nat
  /-- The headers have the addresses of this run. -/
  heads : List Header
  loads : Array Header
  /-- What the startup code or a loader puts into a byte, by its address in the file. Without a value nobody knows it. -/
  sites : HashMap Nat (Option Cell)
  behind : Int := 0
  lookup : Nat → Nat → Option Nat := fun _ _ => none
  described : Nat → Option Nat := fun _ => none

/-- `Image.moved` if the program can move, and `Image.fixed` otherwise. -/
def ready (moves : Bool) (b : ByteArray) (bias : Nat) (cs : List Choice) : Ready :=
  let bias := if moves then bias else 0
  let heads := (headers b).map fun h => {h with address := bias+h.address}
  let chosen := cs.foldl (fun t c => (List.range 8).foldl (fun t i => t.insert (c.site+i) (some (.chosen c.resolver i))) t) ({} : HashMap Nat (Option Cell))
  let sites := if !moves then chosen else (entries b).foldl (fun t e => (List.range 8).foldl (fun t i => t.insert (e.site+i)
    (some (if e.kind == 37 then .chosen (bias+e.addend) i else .byte ((bias+e.addend) / 256^i % 256)))) t) {}
  {file := b, bias, heads, loads := (heads.filter (·.kind == 1)).toArray, sites}

def Ready.memory (r : Ready) : Memory := fun a =>
  if a < r.bias then none else
  match r.sites[a-r.bias]? with
  | some c => c
  | none => (r.loads.find? (·.covers a)).map fun h =>
    .byte (if h.stored ≠ 0 ∧ (a < h.address+h.stored ∨ h.stored = h.size) then byte r.file (h.offset+a-h.address) else 0)

def Ready.access (r : Ready) (a : Nat) : Nat := ((r.loads.find? (·.covers a)).map (·.flags)).getD 0

/-! ## Finding the layout -/

structure State where
  /-- The start of a section, or of an entry of a mergeable one. -/
  places : HashMap (Nat × Nat × Nat) Nat := {}
  kept : HashMap (Nat × Nat) Unit := {}
  order : Array (Nat × Nat) := #[]
  /-- For each byte of a mergeable section, where its entry starts. -/
  entries : HashMap (Nat × Nat) (Array Nat) := {}
  commons : HashMap (List Nat) Nat := {}
  names : HashMap (List Nat) Nat := {}
  rows : HashMap (List Nat) (List (Nat × Nat)) := {}
  firsts : HashMap (List Nat) Nat := {}
  stubs : HashMap Nat Nat := {}
  changed : HashMap (Nat × Nat × Nat) Nat := {}
  gap : Nat := 0
  /-- The starts of sections as the symbol table of the file has them. -/
  expected : HashMap (Nat × Nat) Nat := {}
  /-- The bytes of the file's memory that sections have. -/
  used : HashMap Nat Unit := {}
  omitted : HashMap (Nat × Nat × Nat) Unit := {}
  /-- Where the padding of an unwind record starts that is left out. -/
  short : HashMap (Nat × Nat × Nat) Nat := {}
  todo : List (Nat × Nat × Nat) := []

abbrev Solve := StateT State (Except String)

def show_ (n : List Nat) : String := String.ofList (n.map fun c => if c < 32 then '?' else Char.ofNat c)

variable (g : Bound) (b : Ready) (m : Memory)

def describe (q : Nat × Nat) : String :=
  let known := (g.x[q.1]!.symbols.toList.find? fun s => s.bind != 0 && s.place != 0).elim "" fun s => s!" with {show_ s.name}"
  s!"file {q.1}{known} section {show_ (g.x.at_ q).name}"

def keep (o s : Nat) : Solve Unit := do
  if (← get).kept.contains (o,s) then return
  let t := g.x.at_ (o,s)
  unless t.loaded do throw s!"a reference to {describe g (o,s)}, which is not loaded"
  let mut entries := #[]
  if t.frames then
    let mut last := 0
    let mut rows := t.records g.x[o]!
    for i in [:t.size+1] do
      if let f :: rest := rows then if f.stop == i then
        last := i
        rows := rest
      entries := entries.push last
  else if t.merges then
    let mut last := 0
    for i in [:t.size+1] do
      if i != 0 && cut g.x[o]! t i then last := i
      entries := entries.push last
  let found := entries
  modify fun z => { z with
    kept := z.kept.insert (o,s) ()
    order := z.order.push (o,s)
    entries := if t.merges || t.frames then z.entries.insert (o,s) found else z.entries }

/-- Byte `i` of the section is at `a`. -/
def put (o s i a : Nat) : Solve Unit := do
  keep g o s
  let e := match (← get).entries[(o,s)]? with
    | some es => es[i]?.getD 0
    | none => 0
  if a < 4096 then throw s!"{describe g (o,s)}+{i} would be at {a}"
  -- A symbol can lie outside of its section, as in a loop that counts from before an array.
  let base := (a+2^64-(i-e)) % 2^64
  match (← get).places[(o,s,e)]? with
  | some old => if old != base then throw s!"{describe g (o,s)}+{e} is at both {old} and {base}"
  | none =>
    let t := g.x.at_ (o,s)
    modify fun z => { z with
      places := z.places.insert (o,s,e) base
      todo := (o,s,e) :: z.todo
      used := if t.merges || t.frames || t.threads && t.zeros then z.used else (List.range t.size).foldl (fun u i => u.insert (base+i) ()) z.used }

/-- The C library does not protect this. -/
def free_ (relro : List Header) (a n : Nat) : Bool := relro.all fun h =>
  let first := h.address/page*page
  let last := (h.address+h.size)/page*page
  last ≤ first || a+n ≤ first || last ≤ a

/-- For each byte of a section, whether a linker can change it. -/
def open_ (o s : Nat) : Array Bool := Id.run do
  let t := g.x.at_ (o,s)
  let mut out := Array.replicate t.size false
  for r in g.x[o]!.relocs[s]! do
    let (first,n) := if [9,19,20,22,34,35,41,42,44,45,50].contains r.kind then (r.offset-6,28) else (r.offset,(formula r.kind).elim 4 fun f => f.2.1)
    for i in [first:first+n] do out := out.setIfInBounds i true
  return out

def matches_ (o s a : Nat) : Bool :=
  let t := g.x.at_ (o,s)
  let free := open_ g o s
  (List.range t.size).all fun i => free[i]! ||
    m (a+i) == some (.byte (if t.zeros then 0 else byte g.x[o]!.bytes (t.offset+t.source i)))

/-- The addresses of names in the symbol table of a file, as a hint. Local names have to be unique. -/
def hints : HashMap (List Nat) Nat :=
  let t : HashMap (List Nat) (Nat × Bool) := (readSymbols b.file (readSections b.file)).foldl (fun t s =>
    if s.place == 0 || s.kind == 3 || s.kind == 4 then t else
      let a := b.bias+(if s.kind == 6 then s.value+(template (headers b.file)).elim 0 (·.address) else s.value)
      if s.bind != 0 then t.insert s.name (a,true) else t.insert s.name (a,!t.contains s.name)) {}
  t.fold (fun u n (a,once) => if once then u.insert n a else u) {}

/-- Where the names in the file say that sections start. A local name has to be unique in the inputs too. -/
def expect : HashMap (Nat × Nat) Nat := Id.run do
  let known := hints b
  let mut times : HashMap (List Nat) Nat := {}
  let own := fun (y : Symbol) => y.bind == 0 && y.place != 0 && y.kind != 3 && y.kind != 4
  for o in g.x do for y in o.symbols do
    if own y then times := times.insert y.name (times.getD y.name 0+1)
  let mut out := {}
  for o in [:g.x.size] do for i in [:g.x[o]!.symbols.size] do
    let y := g.x[o]!.symbols[i]!
    if y.extended || y.place == 0 || y.place ≥ 0xff00 || g.drops[o]![y.place]! then continue
    if if own y then times.getD y.name 0 == 1 && !g.globals.contains y.name else (g.globals[y.name]?).any (fun w => w.2 == (o,i)) then
      if let some a := known[y.name]? then out := out.insert (o,y.place) (a-y.value)
  return out

/-- The word that a jump goes through, with its place. -/
def through (a : Nat) : Option (Nat × Word) := do
  let a := if m.number a 4 == some 0xfa1e0ff3 then a+4 else a
  let a := if m.number a 1 == some 0xf2 then a+1 else a
  guard (m.number a 2 == some 0x25ff)
  let q ← m.names (a+2) 4 (-4)
  return (q,← m.word q)

/-- The indirect function behind a jump. -/
def follow (a : Nat) : Option Nat := do
  let (_,.chosen f) ← through m a | none
  return f

/-- The indirect function whose choice a word of data holds, or whose jump it points to. -/
def pointer (a : Nat) (addend : Int) : Option Nat := do
  match ← m.word a with
  | .chosen f => if addend = 0 then return f else none
  | .number v => follow m (((v : Int)-addend) % 2^64).toNat

/-- If the section is at `a`, its simple fields lead to the places that are known already, or to
contents that fit, as far as `depth` allows. -/
def agrees (zeros : Bool) (z : State) : (depth : Nat) → (o s a : Nat) → Bool
  | depth, o, s, a =>
  g.x[o]!.relocs[s]!.all fun r =>
    match g.refers o r.symbol, formula r.kind with
    | some (.inside p t i,kind), some (f,n,_) =>
      if kind == 10 && f == Formula.plain && n == 8 then (pointer m (a+r.offset) r.addend).any fun h => (z.places[(p,t,0)]? <|> z.expected[(p,t)]?).all (·+i == h) else
      if kind == 10 || (g.x.at_ (p,t)).merges || !([Formula.plain,.relative,.call].contains f) then true else
        match m.number (a+r.offset) n with
        | none => false
        | some v =>
          let far := if f == Formula.plain then (0 : Int) else a+r.offset
          match z.places[(p,t,0)]? <|> z.expected[(p,t)]? with
          | some q => v == (((q+i : Nat) + r.addend - far) % 256^n).toNat
          | none =>
            let to := (((if f != Formula.plain && v ≥ 256^n/2 then (v : Int)-256^n else v) - r.addend + far - i) % 2^64).toNat
            (g.x.at_ (p,t)).size == 0 || to % max 1 (g.x.at_ (p,t)).align == 0 && (m to).isSome &&
              match depth with
              | 0 => true
              | depth+1 => matches_ g m p t to && agrees zeros z depth p t to
    | some (t,kind), some (f,n,_) =>
      let known := match t with
        | .number v => some v
        | .common n => z.commons[n]?
        | .open_ n _ | .same n _ _ => if absent g.x t then some 0 else z.names[n]?
        | _ => none
      let holds := fun (v : Nat) => m.number (a+r.offset) n == some (((v : Int)+r.addend-(if f == Formula.plain then 0 else a+r.offset : Nat)) % 256^n).toNat
      -- With `zeros`, the address of an optional name of another file can also be zero.
      if kind == 10 && f == Formula.plain && n == 8 then (pointer m (a+r.offset) r.addend).any fun h => known.all (· == h) else
      kind == 10 || (f != Formula.plain && f != .relative) || known.all holds || zeros && (t matches .number _) && holds 0
    | _, _ => true

def members (name : List Nat) : List (Nat × Nat) :=
  ((List.range g.x.size).flatMap fun o => (List.range g.x[o]!.sections.size).filterMap fun s =>
    let t := g.x.at_ (o,s)
    if t.loaded && t.size != 0 && !g.drops[o]![s]! && (t.name == name || families.contains name && (name ++ [46]).isPrefixOf t.name ||
      (older name).any fun n => t.name == n || (n ++ [46]).isPrefixOf t.name)
    then some (o,s) else none).mergeSort fun p q => decide (priority name (g.x.at_ p).name ≤ priority name (g.x.at_ q).name)

/-- Place a row that starts at `a`. -/
def placeRow (name : List Nat) (a : Nat) : Solve Unit := do
  if (← get).rows.contains name then return
  let mut left := members g name
  let mut at_ := a
  let mut out := []
  while !left.isEmpty do
    let place := fun (q : Nat × Nat) => up (max 1 (g.x.at_ q).align) at_
    let z ← get
    let known := z.places
    let some q := (left.find? fun q => known[(q.1,q.2,0)]? == some (place q)) <|>
      (left.find? fun q => !known.contains (q.1,q.2,0) && matches_ g m q.1 q.2 (place q) && agrees g m true z 2 q.1 q.2 (place q)) | throw s!"no order for the row {show_ name}"
    put g q.1 q.2 0 (place q)
    at_ := place q+(g.x.at_ q).size
    out := q :: out
    left := left.erase q
  modify fun z => {z with rows := z.rows.insert name out.reverse, firsts := z.firsts.insert name a}

/-- A reference to this target gives this address. -/
def meet (t : Target) (kind : Nat) (w : Word) (call : Bool) : Solve Unit := do
  let a ← match w with
    | .chosen f => pure f
    | .number v =>
      if kind != 10 then pure v else
        match follow m v with
        | some f =>
          unless call do modify fun z => {z with stubs := z.stubs.insert f v}
          pure f
        | none => throw s!"no indirect function at {v}"
  match t with
  | .inside o s i => put g o s i a
  | .number _ => pure ()
  | .same n other plus =>
    modify fun z => {z with names := z.names.insert n a}
    -- Only one step: the other name is not one of the command.
    if let some (_,p,j) := g.globals[other]? then
      let y := g.x[p]!.symbols[j]!
      let a := (((a : Int)-plus) % 2^64).toNat
      match y.target p with
      | .inside o s i => put g o s i a
      | .common n => modify fun z => {z with commons := z.commons.insert n a}
      | _ => pure ()
  | .common n => modify fun z => {z with commons := z.commons.insert n a}
  | .open_ n weak =>
    match purpose g.x n with
    | none => unless weak do throw s!"no definition of {show_ n}"
    | some p =>
      -- A weak name without an address is zero wherever the program is.
      if weak && a == 0 && [.choices false,.choices true,.dynamic].contains p then return
      modify fun z => {z with names := z.names.insert n a}
      if let .row r false := p then placeRow g m r a

def distance (p : Nat) (v : Int) : Nat := ((v+p) % 2^64).toNat

/-- What `__tls_get_addr` returns for the two words at `q`. -/
def returns (q : Nat) : Option Nat := do
  let .number file ← m.word q | none
  let .number offset ← m.word (q+8) | none
  b.lookup file offset

/-- Code uses these bytes as a word of the GOT, so no data is there. -/
def reserve (q n : Nat) : Solve Unit := modify fun z => {z with used := (List.range n).foldl (fun u i => u.insert (q+i) ()) z.used}

/-- Read the field at `p` backwards. -/
def infer (gap : Nat) (t : Target) (kind r : Nat) (addend : Int) (p : Nat) : Solve Unit := do
  if absent g.x t && [4,17,18,21,22,23,44,47,50].contains r then return
  let some (f,n,range) := formula r | throw s!"unsupported relocation {r}"
  let raw := m.number p n
  let value : Int ← match raw with
    | some v => pure (match range with
      | .signed => if v < 256^n/2 then (v : Int) else (v : Int)-256^n
      | _ => v)
    | none => if f == .plain then pure 0 else throw s!"nothing at {p}"
  let word := fun (v : Int) => Word.number (v % 2^64).toNat
  let table := (← get).names[ascii "_GLOBAL_OFFSET_TABLE_"]?
  match f with
  | .plain => match m.word p with
    | some (.chosen f) => meet g m t kind (.chosen f) false
    | _ => meet g m t kind (word (value-addend)) false
  | .relative => meet g m t kind (word (value-addend+p)) false
  | .call => meet g m t kind (word (value-addend+p)) true
  | .slot =>
    reserve (distance p (value-addend)) 8
    match m.word (distance p (value-addend)) with
    | some w => meet g m t kind w false
    | none => throw s!"no slot for the field at {p}"
  | .tableSlot => if let some a := table then
      reserve (distance a (value-addend)) 8
      match m.word (distance a (value-addend)) with
      | some w => meet g m t kind w false
      | none => throw s!"no slot for the field at {p}"
  | .tableCall => if let some a := table then meet g m t kind (word (value-addend+a)) true
  | .fromTable => if let some a := table then meet g m t kind (word (value-addend+a)) false
  | .table => modify fun z => {z with names := z.names.insert (ascii "_GLOBAL_OFFSET_TABLE_") (distance p (value-addend))}
  | .block => meet g m t kind (word (value-addend+threadPointer b.heads-gap)) false
  | .thread => meet g m t kind (word (value-addend+threadPointer b.heads+b.behind)) false
  | .threadSlot =>
    reserve (distance p (value-addend)) 8
    match m.word (distance p (value-addend)) with
    | some (.number v) => meet g m t kind (word (v+threadPointer b.heads+b.behind)) false
    | _ => throw s!"no slot for the field at {p}"
  | .pair =>
    reserve (distance p (value-addend)) 16
    if let some a := returns b m (distance p (value-addend)) then meet g m t kind (.number a) false
  | .descriptor => if let some a := b.described (distance p (value-addend)) then meet g m t kind (.number a) false
  | .ownPair => if returns b m (distance p (value-addend)) != some (threadPointer b.heads-gap) then throw "offsets count from another place"
  | .size | .descriptorCall => pure ()

/-- Follow the references in one section or entry. -/
def visit (o s e : Nat) : Solve Unit := do
  let t := g.x.at_ (o,s)
  let some base := (← get).places[(o,s,e)]? | return
  for name in [".init",".fini"].map ascii do
    if t.name == name && !(← get).rows.contains name then
      if let q :: _ := members g name then if q == (o,s) then placeRow g m name base
  let old := g.x[o]!.byteAt s
  let mut gone := false
  for (r,n) in g.x[o]!.relocs[s]!.zipIdx do
    if let some es := (← get).entries[(o,s)]? then if es[r.offset]? != some e then continue
    if gone then gone := false; continue
    let some (t,kind) := g.refers o r.symbol | throw s!"undefined local symbol in {describe g (o,s)}"
    let p := base+(r.offset-e)
    let gap ← if (g.x.at_ (o,s)).code then pure (← get).gap else pure (threadSize b.heads)
    let cs := changes gap r.kind old r.offset
    let fits := fun (c : Change) => c.back ≤ r.offset && (List.range c.code.length).all fun i =>
      c.field.any (fun f => f.1 ≤ i && i < f.1+4) || m (p-c.back+i) == some (.byte c.code[i]!)
    let tell := fun (k : Nat) (p : Nat) (addend : Int) => do
      let u := spot g.x t kind addend
      try infer g b m gap u.1 kind k u.2 p
      catch e => throw s!"{describe g (o,s)}, relocation {n} at {p}: {e}"
    match cs.findIdx? fits with
    | some i =>
      let c := cs[i]!
      modify fun z => {z with changed := z.changed.insert (o,s,n) i}
      gone := c.call
      if let some f := c.field then tell f.2.1 (p-c.back+f.1) (r.addend+f.2.2)
    | none => tell r.kind p r.addend

def run : Nat → Solve Unit
  | 0 => throw "too many sections"
  | fuel+1 => do
    match (← get).todo with
    | [] => return
    | (o,s,e) :: rest =>
      modify fun z => {z with todo := rest}
      visit g b m o s e
      run fuel

/-- Entries of mergeable sections that nothing refers to are found by their contents. -/
def fill : Solve Unit := do
  let key := fun (a : Nat) => m.number a 4
  let ro := b.loads.toList.filter (·.flags &&& 2 == 0)
  let mut index : HashMap Nat (List Nat) := {}
  let mut built := false
  for q in (← get).order do
    if (g.x.at_ q).frames then continue
    if let some es := (← get).entries[q]? then
      let t := g.x.at_ q
      let mut e := 0
      while e < t.size do
        let mut stop := e+1
        while stop < t.size && es[stop]! == e do stop := stop+1
        if !(← get).places.contains (q.1,q.2,e) then
          let n := stop-e
          let old := fun i => byte g.x[q.1]!.bytes (t.offset+e+i)
          let step := if e % max 1 t.align == 0 then max 1 t.align else 1
          let fits := fun a => a % step == 0 && (List.range n).all fun i => m (a+i) == some (.byte (old i))
          let mut found := none
          if n < 4 then
            for h in ro do
              for a in [h.address:h.address+h.size] do
                if found.isNone && fits a then found := some a; break
          else
            if !built then
              built := true
              for h in ro do
                for a in [h.address:h.address+h.size] do
                  if let some k := key a then index := index.alter k fun l => some (a :: l.getD [])
            found := (index[old 0+256*(old 1+256*(old 2+256*old 3))]?.getD []).find? fits
          match found with
          | some a => put g q.1 q.2 e a
          | none => modify fun z => {z with omitted := z.omitted.insert (q.1,q.2,e) ()}
        e := stop

/-! ### Unwind records -/

/-- The addresses of the records from `a` on. -/
def stream : (fuel a : Nat) → List Nat
  | 0, _ => []
  | fuel+1, a => match m.number a 4 with
    | some 0 | none => []
    | some n => a :: stream fuel (a+4+n)

def signed32 (a d : Nat) : Nat := (a+d+if d < 2^31 then 0 else 2^64-2^32) % 2^64

/-- The records of the search table. -/
def tabled (a : Nat) : List Nat :=
  (List.range ((m.number (a+8) 4).getD 0)).map fun i => signed32 a ((m.number (a+16+8*i) 4).getD 0)

/-- Every list of records that an unwinder can get: those that the startup code registers, and the table. -/
def recordLists (index : Bool) : Solve (List (Nat × List Nat)) := do
  let z ← get
  let mut out := []
  for (o,s) in z.order do
    if (g.x.at_ (o,s)).frames then
      for ((p,t,i),a) in z.places do if (p,t) == (o,s) && i == 0 && (g.x.at_ (o,s)).records g.x[o]! == [] then out := (o,stream m 1000000 a) :: out
  if index then
    if let some h := b.heads.find? (·.kind == 0x6474e550) then out := (0,tabled m h.address) :: out
  return out

/-- The place of the code that a record of the inputs is for, with its section, and its size. -/
def coverage (o s : Nat) (f : Frame) : Option ((Nat × Nat × Nat) × Nat) := do
  guard f.shared.isSome
  let r ← g.x[o]!.relocs[s]!.find? (·.offset == f.start+8)
  let (_,n,_) ← formula r.kind
  match (← g.refers o r.symbol).1 with
  | .inside p t i => some ((p,t,i+r.addend.toNat),num g.x[o]!.bytes ((g.x.at_ (o,s)).offset+f.start+8+n) n)
  | _ => none

/-- Place the records of the functions in the program. Their handlers can bring more functions into it. -/
def frames (index : Bool) : (fuel : Nat) → Solve Unit
  | 0 => throw "too many unwind records"
  | fuel+1 => do
    let lists ← recordLists g b m index
    if lists.isEmpty then return
    let mut codes : HashMap Nat Nat := {}
    let first := (lists.map (·.1)).foldl min g.x.size
    for r in lists.flatMap (·.2) do
      if m.number (r+4) 4 != some 0 then if let some (c,_) := m.code r then codes := codes.insert c r
    let before := (← get).places.size
    for o in [first:g.x.size] do for s in [:g.x[o]!.sections.size] do
      let t := g.x.at_ (o,s)
      if !t.frames || g.drops[o]![s]! then continue
      for f in t.records g.x[o]! do
        let some ((p,u,i),size) := coverage g o s f | continue
        if size == 0 || (← get).places.contains (o,s,f.start) then continue
        let some a := (← get).places[(p,u,0)]? | continue
        let some r := codes[a+i]? | throw s!"no unwind record for {describe g (p,u)}+{i}"
        put g o s f.start r
        put g o s (f.shared.getD 0) (r+4-(m.number (r+4) 4).getD 0)
    run g b m 1000000
    if (← get).places.size != before then frames index fuel

/-- Records that have no place are left out, and so is padding that the file doesn't have. -/
def leaveFrames : Solve Unit := do
  for q in (← get).order do
    if (g.x.at_ q).frames then
      let es := ((← get).entries[q]?.getD #[]).toList.eraseDups
      for e in es do
        if e < (g.x.at_ q).size && !(← get).places.contains (q.1,q.2,e) then modify fun z => {z with omitted := z.omitted.insert (q.1,q.2,e) ()}
      for f in (g.x.at_ q).records g.x[q.1]! do
        if let some a := (← get).places[(q.1,q.2,f.start)]? then
          let stop := f.start+4+(m.number a 4).getD 0
          if stop < f.stop then modify fun z => {z with short := z.short.insert (q.1,q.2,f.start) stop}

/-! ### Sections that nothing refers to -/

/-- Place all other sections that have to be there, by a global symbol or by their contents. Those with most to
compare come first, since the references in them can lead to the others. Only the last step guesses the places of
exception tables, which look alike, but to which the unwind records lead. -/
def rest (c : Request) (guess tables : Bool) : Solve Unit := do
  let mut left := []
  for o in [:g.x.size] do for s in [:g.x[o]!.sections.size] do
    let t := g.x.at_ (o,s)
    if !t.loaded || t.size == 0 || g.drops[o]![s]! || t.replaced || t.frames || c.collect && !t.stays || (← get).kept.contains (o,s) then continue
    let named := (← get).expected[(o,s)]?
    -- The entries of a mergeable section are apart from each other.
    if t.merges then keep g o s
    else if let some a := named then put g o s 0 a
    else left := (if t.zeros then 0 else (open_ g o s).foldl (fun n f => if f then n else n+1) 1,o,s) :: left
  run g b m 1000000
  if left.isEmpty || !guess then return
  let mut index : HashMap Nat (List Nat) := {}
  for h in b.loads do for a in [h.address:h.address+h.size] do
    if let some k := m.number a 4 then if k != 0 then index := index.alter k fun l => some (a :: l.getD [])
  let access := b.access
  let relro := b.heads.filter (·.kind == 0x6474e552)
  -- Among those that look alike, the larger ones come first, and then those of earlier files.
  let size := fun (q : Nat × Nat × Nat) => (g.x.at_ q.2).size
  for (_,o,s) in left.reverse.mergeSort fun p q => p.1 > q.1 || p.1 == q.1 && size p ≥ size q do
    let z ← get
    let t := g.x.at_ (o,s)
    if z.kept.contains (o,s) || !tables && (ascii ".gcc_except_table").isPrefixOf t.name then continue
    let free := open_ g o s
    let bytes := g.x[o]!.bytes
    let fits := fun zeros a => a % max 1 t.align == 0 && (if t.writes then access a &&& 2 == 2 else access a &&& 2 == 0 || t.zeros || g.x.any fun o => o.sections.any fun u => u.loaded && u.writes && u.stem == t.stem) && (!t.code || access a &&& 1 == 1) &&
      (!t.writes || t.settled || free_ relro a t.size) &&
      (!t.threads || (template b.heads).any fun h => h.address ≤ a && a+t.size ≤ h.address+h.size) &&
      (List.range t.size).all (fun i => !z.used.contains (a+i)) && matches_ g m o s a && agrees g m zeros z 1 o s a
    let key := if t.zeros then none else (List.range (t.size-3)).find? fun i =>
      (List.range 4).all (fun k => !free[i+k]!) && num bytes (t.offset+i) 4 != 0
    let mut found := none
    for zeros in [false,true] do
      if found.isSome then continue
      if t.zeros && t.threads then
        if let some h := template b.heads then found := some (up (max 1 t.align) (h.address+h.stored))
      else match key with
      | some i => found := ((index[num bytes (t.offset+i) 4]?.getD []).filterMap fun a => if i ≤ a then some (a-i) else none).find? (fits zeros)
      | none =>
        for h in b.loads do
          for a in [h.address:h.address+h.size] do
            if found.isNone && fits zeros a then found := some a; break
    let some a := found | throw s!"nothing like {describe g (o,s)}"
    put g o s 0 a
    run g b m 1000000

/-- Where the entry with byte `i` starts. -/
def State.entry (z : State) (o s i : Nat) : Nat :=
  match z.entries[(o,s)]? with
  | some es => es[i]?.getD 0
  | none => 0

/-- `size` is that of the thread-local block. -/
def State.layout (z : State) (x : Inputs) (size : Nat) (choices : List Choice) : Layout where
  kept := z.order.toList
  place o s i :=
    let e := z.entry o s i
    (z.places[(o,s,e)]?.getD 0+(i-e)) % 2^64
  omits o s i :=
    let e := z.entry o s i
    z.omitted.contains (o,s,e) || (z.short[(o,s,e)]?).any (· ≤ i)
  commons := z.commons.toList.map (·.1)
  common n := z.commons[n]?.getD 0
  names n := z.names[n]?
  row n := z.rows[n]?.getD []
  first n := z.firsts[n]?.getD 0
  gap o s := if (x.at_ (o,s)).code then z.gap else size
  choices
  stub f := z.stubs[f]?
  changed o s n := z.changed[(o,s,n)]?

/-- `more` places other things that the program doesn't refer to. -/
def once (gap : Nat) (c : Request) (more : Solve Unit) : Except String State := do
  let m := b.memory
  let act : Solve Unit := do
    if !c.shared then
      let some (_,o,i) := g.globals[c.entry]? | throw "no entry point"
      let some (t,kind) := g.refers o i | throw "no entry point"
      meet g m t kind (.number (b.bias+num b.file 24 8)) false
    more
    run g b m 1000000
    for (guess,tables) in [(false,false),(true,false),(true,true)] do
      frames g b m c.index 100
      rest g b m c guess tables
    frames g b m c.index 100
    leaveFrames g m
    fill g b m
    run g b m 1000000
  return (← act.run {gap, expected := expect g b, names := {(ascii "_TLS_MODULE_BASE_",threadPointer b.heads-gap)}}).2

/-- The section headers only help to guess where the list of resolvers is. The check compares it with the names. -/
def lists (b : ByteArray) : List Choice :=
  (List.range (num b 60 2)).flatMap fun i =>
    let p := num b 40 8+64*i
    let a := num b (p+16) 8
    if num b (p+4) 4 == 4 && num b (p+8) 8 &&& 2 != 0 then
      (List.range (num b (p+32) 8/24)).map fun i => ⟨wordAt b (a+24*i),wordAt b (a+24*i+16)⟩ else []

/-- Where a program that can move is during the search. -/
def trial : Nat := 0x40000000

/-- The layout for a program that is loaded like this, with the addresses of the file. -/
def solveAt (g : Bound) (b : Ready) (c : Request) (choices : List Choice) (more : Solve Unit) : Except String Layout := do
  let first : Except String State := if c.shared then .error "" else once g b 0 c more
  let z ← match first with
    | .ok z => pure z
    | .error e => (once g b (threadSize b.heads) c more).mapError fun f => s!"{e}; or {f}"
  let l := z.layout g.x (threadSize b.heads) choices
  -- Back to the addresses in the file. A weak name that nothing defines has the address zero at any place.
  return { l with
    -- What is left out has no place. Any will do, if it goes on from byte to byte.
    place := fun o s i => let a := l.place o s i; if a < b.bias then a else a-b.bias
    common := fun n => l.common n-b.bias
    names := fun n => (l.names n).map (·-b.bias)
    first := fun n => l.first n-b.bias
    stub := fun f => (l.stub (b.bias+f)).map (·-b.bias) }

def solve (g : Bound) (file : ByteArray) (c : Request) : Except String Layout := do
  let choices := if c.moves then [] else lists file
  solveAt g (ready c.moves file trial choices) c choices (pure ())

/-! ## Testing the clauses -/

def test (ok : Bool) (what : String) : Except String Unit := if ok then .ok () else .error what

/-- Sort spans and compare neighbours. -/
def distinct (ds : List (Nat × Nat)) : Bool :=
  let ds := (ds.mergeSort fun a b => decide (a.1 < b.1 || a.1 == b.1 && a.2 ≤ b.2)).toArray
  (List.range (ds.size-1)).all fun i => ds[i]!.1+ds[i]!.2 ≤ ds[i+1]!.1

def holds (m : Memory) (a n : Nat) (r : Range) (v : Int) : Bool :=
  let u := (v % 2^64).toNat
  m.number a n == some (u % 256^n) && match r with
    | .signed => -(256^n/2) ≤ signed u && signed u < 256^n/2
    | .unsigned => u < 256^n
    | .either => u < 256^n || -(256^n/2) ≤ signed u && signed u < 0
    | .wrap => true

variable (l : Layout)

def quiet (data : Array (Nat × Nat)) (a : Nat) : Bool := Id.run do
  -- The spans are sorted, so only the last one that starts before the end can matter.
  let mut lo := 0
  let mut hi := data.size
  while lo < hi do
    let mid := (lo+hi)/2
    if data[mid]!.1 < a+8 then lo := mid+1 else hi := mid
  return lo == 0 || data[lo-1]!.1+data[lo-1]!.2 ≤ a

/-- `Layout.Jumps` -/
def jumps (data : Array (Nat × Nat)) (a : Nat) (to : Word) : Bool := (through m a).any fun (q,w) => w == to && quiet data q

def means (data : Array (Nat × Nat)) (tp gap : Nat) (t : Target) (symbolKind size kind : Nat) (addend : Int) (p : Nat) : Bool :=
  let a := l.address g.x t
  let table := (l.names (ascii "_GLOBAL_OFFSET_TABLE_")).getD 0
  let offset : Int := (a : Int) - tp
  match formula kind with
  | none => false
  | some (f,n,range) =>
    match f with
    | .plain => match l.word g.x t symbolKind with
      | .number v => holds m p n range (v+addend)
      | .chosen f => n == 8 && addend == 0 && m.word p == some (.chosen f)
    | .relative => match l.word g.x t symbolKind with
      | .number v => holds m p n range (v+addend-p)
      | .chosen _ => false
    | .call => absent g.x t || if symbolKind == 10 then (m.names p n addend).any fun q => jumps m data q (.chosen a)
        else holds m p n range (a+addend-p) || (m.names p n addend).any fun q => jumps m data q (.number a)
    | .slot => (m.names p n addend).any fun q => m.word q == some (l.word g.x t symbolKind) && quiet data q
    | .tableSlot => (m.number p n).any fun v =>
        let q := (((if v < 256^n/2 then (v : Int) else v - 256^n) + table - addend) % 2^64).toNat
        m.word q == some (l.word g.x t symbolKind) && quiet data q
    | .fromTable => match l.word g.x t symbolKind with
      | .number v => holds m p n range (v+addend-table)
      | .chosen _ => false
    | .tableCall => absent g.x t || if symbolKind == 10 then (m.number p n).any fun v => jumps m data (((v : Int)+table-addend) % 2^64).toNat (.chosen a)
        else holds m p n range (a+addend-table) || (m.number p n).any fun v => jumps m data (((v : Int)+table-addend) % 2^64).toNat (.number a)
    | .table => holds m p n range (table+addend-p)
    | .thread => absent g.x t || holds m p n range (offset-b.behind+addend)
    | .block => absent g.x t || holds m p n range (offset+gap+addend)
    | .threadSlot => absent g.x t || (m.names p n addend).any fun q => m.word q == some (.number ((offset-b.behind) % 2^64).toNat) && quiet data q
    | .size => holds m p n range (size+addend)
    | .pair => absent g.x t || (m.names p n addend).any fun q => returns b m q == some a && quiet data q && quiet data (q+8)
    | .ownPair => (m.names p n addend).any fun q => returns b m q == some (tp-gap) && quiet data q && quiet data (q+8)
    | .descriptor => absent g.x t || (m.names p n addend).any fun q => b.described q == some a
    | .descriptorCall => true

def runs (data : Array (Nat × Nat)) (t : Target) (symbolKind : Nat) (old : Nat → Nat) (kind offset : Nat) (addend : Int) (p : Nat) : Bool :=
  let a := l.address g.x t
  symbolKind == 10 && 2 ≤ offset && old (offset-2) == 0xff && [0x15,0x25].contains (old (offset-1)) && addend == -4 && match formula kind with
    | some (.slot,n,_) => (m.names p n addend).any fun q => quiet data q && match m.word q with
      | some (.chosen f) => f == a
      | some (.number b) => jumps m data b (.chosen a)
      | none => false
    | _ => false

def packed (runs : Bool) : Nat → List (Nat × Nat) → Option Nat
  | a, [] => some a
  | a, q :: qs =>
    let p := l.start q
    if (if runs then a ≤ p && p < a+4096 && ((List.range (p-a)).mapM fun i => match m (a+i) with
        | some (.byte c) => some c
        | _ => none).any (idle (p-a)) else p == up (max 1 (g.x.at_ q).align) a)
    then packed runs (p+(g.x.at_ q).size) qs else none

def before (name : List Nat) (p q : Nat × Nat) : Bool :=
  let i := priority name (g.x.at_ p).name
  let j := priority name (g.x.at_ q).name
  i < j || i == j && ((g.x.at_ p).name == (g.x.at_ q).name || i == 65536) && (p.1 < q.1 && !g.x[p.1]!.member && !g.x[q.1]!.member || p.1 == q.1 && p.2 < q.2)

/-- The end of a correct row. -/
def row (kept : HashMap (Nat × Nat) Unit) (name : List Nat) (runs : Bool) : Option Nat := do
  let row := l.row name
  let all := members g name
  guard (row.eraseDups.length == row.length && row.length == all.length && all.all row.contains && row.all kept.contains)
  let rs := row.toArray
  guard (!(families ++ [".init",".fini"].map ascii).contains name ||
    (List.range rs.size).all fun j => (List.range j).all fun i => !before g name rs[j]! rs[i]!)
  packed g m l runs (l.first name) row

def serves (kept : HashMap (Nat × Nat) Unit) (a : Option Nat) : Purpose → Bool
  | .header => a.any fun p => (List.range 64 ++ (List.range (56*num b.file 56 2)).map (num b.file 32 8+·)).all fun i => m (p+i) == some (.byte (byte b.file i))
  | .codeEnd => a.any fun p => l.kept.all fun q => !(g.x.at_ q).code || (g.x.at_ q).size == 0 || l.start q+(g.x.at_ q).size ≤ p
  | .dataEnd => a.any fun p => (l.kept.all fun q => let s := g.x.at_ q
      !s.writes || s.threads || s.size == 0 || if s.zeros then !s.cleared || p ≤ l.start q else s.large || l.start q+s.size ≤ p) &&
    l.commons.all fun n => p ≤ l.common n
  | .end_ => a.any fun p => (l.data g.x).all fun d => d.1+d.2.1 ≤ p
  | .table => true
  | .threads => a.isSome
  | .dynamic => a.getD 0 == ((b.heads.find? (·.kind == 2)).map (·.address)).getD 0
  | .choices last => match l.names (ascii "__rela_iplt_start"), l.names (ascii "__rela_iplt_end") with
    | some p, some q =>
      let word := wordAt b.file
      q == p+24*l.choices.length && a == some (if last then q else p) && l.choices.zipIdx.all fun (c,i) => let a := p+24*i
        word a == c.site && word (a+8) == 37 && word (a+16) == c.resolver && (List.range 8).all fun i => access b.file (c.site+i) &&& 2 == 2
    | none, none => l.choices.isEmpty && a.isNone
    | _, _ => false
  | .row name last => (row g m l kept name false).any fun stop => a == some (if last then stop else l.first name)

/-- Both directions of `Unwinds`, with the records sorted by their code. -/
def unwinds (kept : HashMap (Nat × Nat) Unit) (sorted : Bool) (first : Nat) (records : List Nat) : Bool := Id.run do
  let own := records.filter fun r => m.number (r+4) 4 != some 0
  let there : HashMap Nat Unit := HashMap.ofList (own.map (·,()))
  let mut spans := []
  for r in own do
    let some c := m.code r | return false
    if sorted || c.2 != 0 then spans := c :: spans
  if !distinct spans then return false
  for o in [first:g.x.size] do for s in [:g.x[o]!.sections.size] do
    let t := g.x.at_ (o,s)
    if !t.frames || g.drops[o]![s]! then continue
    for f in t.records g.x[o]! do
      let some ((p,u,i),size) := coverage g o s f | continue
      if size == 0 || !kept.contains (p,u) then continue
      let r := l.place o s f.start
      if !kept.contains (o,s) || l.omits o s f.start || !there.contains r || m.code r != some (l.place p u i,size) then return false
  return true

def indexed (a : Nat) : Bool :=
  let codes := (tabled m a).map fun r => (m.code r).map (·.1)
  m.number a 4 == some 0x3b031b01 && (codes.zip (codes.drop 1)).all (fun (c,d) => c.any fun c => d.any (c < ·)) &&
    (tabled m a).zipIdx.all fun (r,i) => (m.code r).any fun c => c.1 == signed32 a ((m.number (a+12+8*i) 4).getD 0)

def mappable (moves : Bool) (b : ByteArray) : Except String Unit := do
  let ls := loads b
  test (num b 0 6 == 0x0102464c457f && num b 16 2 == (if moves then 3 else 2) && num b 18 2 == 62 && num b 54 2 == 56) "file header"
  test (ls.all fun h => h.offset % page == h.address % page && h.stored ≤ h.size && (h.stored == 0 || h.offset+h.stored ≤ b.size) &&
    (moves || 0x10000 ≤ h.address) && h.address+h.size ≤ 2^46) "segments"
  test (distinct (ls.map fun h => (h.address/page*page,up page (h.address+h.size)-h.address/page*page))) "pages of segments"

def visible (b : ByteArray) : Bool := (loads b).any fun h => h.offset ≤ num b 32 8 && num b 32 8 + 56*num b 56 2 ≤ h.offset+h.stored

def loadable (moves : Bool) (b : ByteArray) : Except String Unit := do
  mappable moves b
  test ((headers b).all (·.kind != 3)) "interpreter"
  test (visible b) "program headers in memory"

/-- Every clause of `Program` for one image. -/
def checkAt (l : Layout) (c : Request) : Except String Unit := do
  let x := g.x
  let m := b.memory
  let access := b.access
  let mut served : HashMap (List Nat) Bool := {}
  let mut strong : HashMap (List Nat) Unit := {}
  for o in [:x.size] do for i in [:x[o]!.symbols.size] do
    let s := x[o]!.symbols[i]!
    if s.same.isNone && (s.bind == 1 || s.bind == 10) && s.place != 0 && !s.common &&
        !(!s.common && !s.absolute && g.drops[o]![s.place]!) then
      if strong.contains s.name then throw s!"two definitions of {show_ s.name}"
      strong := strong.insert s.name ()
  let kept : HashMap (Nat × Nat) Unit := HashMap.ofList (l.kept.map (·,()))
  let data := l.data x
  let writable := ((data.filter (·.2.2)).map fun d => (d.1,d.2.1)).mergeSort (fun a b => decide (a.1 ≤ b.1)) |>.toArray
  let tp := threadPointer b.heads
  let relro := b.heads.filter (·.kind == 0x6474e552)
  let free := fun a n => free_ relro a n
  test (kept.size == l.kept.length && l.kept.all fun q => q.1 < x.size && q.2 < x[q.1]!.sections.size &&
    (x.at_ q).loaded && !g.drops[q.1]![q.2]!) "sections"
  for q in l.kept do
    let (o,s) := q
    let t := x.at_ q
    let name := describe g q
    let align := max 1 t.align
    let mut relocated := Array.replicate t.size false
    let records := t.records x[o]!
    let mut cuts := records.map (·.stop)
    for f in records do
      for i in [:if f.shared.isSome then 8 else 4] do relocated := relocated.setIfInBounds (f.start+i) true
      if l.omits o s f.start then continue
      let p := l.place o s f.start
      let stop := f.start+4+(m.number p 4).getD 0
      test (f.start+8 ≤ stop && Nat.all (stop-f.stop) (fun i _ => m (p+(f.stop-f.start)+i) == some (.byte 0)) && (List.range (f.stop-f.start)).all fun i => let i := f.start+i
        l.omits o s i == decide (stop ≤ i) && (i < stop || byte x[o]!.bytes (t.offset+i) == 0)) s!"{name}: length of the record at {f.start}, {f.stop-f.start-4} became {stop-f.start-4}"
      test (f.shared.all fun c => !l.omits o s c && holds m (p+4) 4 .unsigned ((p+4 : Int)-l.place o s c)) s!"{name}: shared record"
    let mut gone := false
    for (r,n) in x[o]!.relocs[s]!.zipIdx do
      let where_ := s!"{name}, relocation {n}"
      let c : Option Change := l.change x o s n
      let (first,size) : Nat × Nat := match c with
        | some c => (r.offset-c.back,c.code.length)
        | none => (r.offset,(formula r.kind).elim 0 fun f => f.2.1)
      for i in [first:first+size] do relocated := relocated.setIfInBounds i true
      if gone then
        gone := false
        test (l.gone x o s n) s!"{where_}: not in the replaced code"
        continue
      if (t.merges || t.frames) && l.omits o s r.offset then continue
      gone := c.any (·.call)
      let some (t,kind) := g.refers o r.symbol | throw s!"{where_}: no symbol"
      if let .open_ n weak := t then
        if !served.contains n then
          served := served.insert n (match purpose x n with
            | some p => serves g b m l kept (l.names n) p
            | none => weak)
      test (match (spot x t kind r.addend).1 with
        | .inside o s i => kept.contains (o,s) && !l.omits o s i
        | .number _ => true
        | .common n => l.commons.contains n
        | .same n other plus => (g.globals[other]?).any fun (_,p,j) =>
          let y := x[p]!.symbols[j]!
          let u := y.target p
          l.names n == some (((l.address x u : Int)+plus) % 2^64).toNat && match u with
            | .inside o s i => kept.contains (o,s) && !l.omits o s i
            | .common n => l.commons.contains n
            | .number _ => true
            | _ => false
        | .open_ n weak => served[n]?.getD false && (weak || (l.names n).isSome)) s!"{where_}: missing target"
      let good := fun k p addend =>
        let u := spot x t kind addend
        means g b m l writable tp (l.gap o s) u.1 kind (if k == 32 || k == 33 then g.size o r.symbol else 0) k u.2 p
      test (match l.changed o s n, c with
        | none, _ => good r.kind (l.place o s r.offset) r.addend ||
          runs g m l writable (spot x t kind r.addend).1 kind (x[o]!.byteAt s) r.kind r.offset r.addend (l.place o s r.offset)
        | some _, none => false
        | some _, some c =>
          let a := l.place o s (r.offset-c.back)
          c.back ≤ r.offset &&
          (List.range c.code.length).all (fun i => c.field.any (fun f => f.1 ≤ i && i < f.1+4) || m (a+i) == some (.byte c.code[i]!)) &&
          c.field.all fun f => good f.2.1 (a+f.1) (r.addend+f.2.2)) s!"{where_}: wrong value, not {l.address x (spot x t kind r.addend).1}"
    let mut last := l.place o s 0
    test (t.size == 0 || t.frames || l.omits o s 0 || last % align == 0) s!"{name}: alignment"
    for i in [:t.size] do
      let p := last
      last := l.place o s (i+1)
      let new := if t.frames then cuts.head? == some (i+1) else cut x[o]! t (i+1)
      if new && t.frames then cuts := cuts.tail
      let lost := (t.merges || t.frames) && l.omits o s i
      unless new || last == p+1 && (!t.merges || l.omits o s (i+1) == lost) do throw s!"{name}: not in one piece"
      if new && !t.frames && i+1 < t.size && !l.omits o s (i+1) && (i+1) % align == 0 && last % align != 0 then throw s!"{name}: alignment of an entry"
      if lost || t.threads && t.zeros then continue
      unless relocated[i]! || m p == some (.byte (if t.zeros then 0 else byte x[o]!.bytes (t.offset+t.source i))) do
        throw s!"{name}: contents at byte {i}"
      let f := access p
      unless f &&& 4 == 4 && (if t.writes then f &&& 2 == 2 else f &&& 2 == 0 || t.zeros || x.any fun o => o.sections.any fun u => u.loaded && u.writes && u.stem == t.stem) && (!t.code || f &&& 1 == 1) && (!t.writes || f &&& 1 == 0) do
        throw s!"{name}: permissions {f}"
    test (t.merges || t.frames || !(List.range (t.size+1)).any (l.omits o s)) s!"{name}: missing part"
    let start := l.start q
    test (!t.writes || t.settled || free start t.size) s!"{name}: protected"
    if t.threads && t.size != 0 then
      test ((template b.heads).any fun h => h.address % max 1 h.align == 0 && h.align % align == 0 &&
        h.address+(if t.zeros then h.stored else 0) ≤ start && start+t.size ≤ h.address+(if t.zeros then h.size else h.stored))
        s!"{name}: thread-local template"
  for n in l.commons do
    let (size,align) := commonSize x n
    test (l.common n % max 1 align == 0 && free (l.common n) size && (List.range size).all fun i =>
      m (l.common n+i) == some (.byte 0) && access (l.common n+i) == 6) s!"storage of {show_ n}"
  test (distinct (data.map fun d => (d.1,d.2.1))) "overlapping sections"
  test (distinct ((l.kept.filter fun q => (x.at_ q).threads && (x.at_ q).size != 0).map fun q => (l.start q,(x.at_ q).size)))
    "overlapping thread-local sections"
  for name in [".init",".fini"].map ascii do
    if l.kept.any fun q => (x.at_ q).name == name then test (row g m l kept name true).isSome s!"routine {show_ name}"
  test ((b.heads.any fun h => h.kind == 0x6474e551 && h.flags % 2 == 0) ||
    x.any fun o => o.sections.all fun t => t.name != ascii ".note.GNU-stack" || t.code) "stack"
  let base := ascii "_TLS_MODULE_BASE_"
  test (l.kept.all fun q => (l.gap q.1 q.2 == threadSize b.heads || (x.at_ q).code && l.gap q.1 q.2 == 0) &&
    (l.names base == some (tp-l.gap q.1 q.2) || g.globals.contains base || x[q.1]!.relocs[q.2]!.all fun r =>
      let s := x[q.1]!.symbols[r.symbol]!
      s.bind == 0 || s.name != base)) "start of the block"
  test (l.choices.isEmpty || l.kept.any fun q => x[q.1]!.relocs[q.2]!.any fun r =>
    match g.refers q.1 r.symbol with
    | some (.open_ n _,_) => n == ascii "__rela_iplt_start"
    | _ => false) "unused resolvers"
  test (distinct (l.choices.map fun c => (c.site,8))) "places for resolvers"
  for o in [:x.size] do for s in [:x[o]!.sections.size] do
    let t := x.at_ (o,s)
    test (!t.loaded || t.size == 0 || g.drops[o]![s]! || t.replaced || t.frames || c.collect && !t.stays || kept.contains (o,s))
      s!"missing {describe g (o,s)}"
  for q in l.kept do
    if (x.at_ q).frames && ((x.at_ q).records x[q.1]!).isEmpty then
      test (unwinds g m l kept false q.1 (stream m 1000000 (l.start q))) "registered unwind records"
  if c.index && !unwinds g m l kept true 0 [] then
    let some h := b.heads.find? (·.kind == 0x6474e550) | throw "no table for unwinding"
    test (8*(m.number (h.address+8) 4).getD 0 ≤ b.file.size) "size of the table for unwinding"
    test (indexed m h.address) "table for unwinding"
    test (unwinds g m l kept true 0 (tabled m h.address)) "unwind records in the table"
  for q in l.kept do
    let rs := x[q.1]!.relocs[q.2]!.zipIdx
    let calls := rs.filter (·.1.kind == 35)
    unless calls.isEmpty do for r in rs do
      if r.1.kind == 34 || r.1.kind == 45 then
        test (calls.all fun s => r.1.symbol != s.1.symbol || (l.changed q.1 q.2 r.2).isNone == (l.changed q.1 q.2 s.2).isNone) "half of a descriptor's code"
  if c.shared then return
  let some (_,o,i) := g.globals[c.entry]? | throw "no entry point"
  let some (t,_) := g.refers o i | throw "no entry point"
  test (b.bias+num b.file 24 8 == l.address x t) "entry point"

/-- `Links`, except that a program which can move is tried at two addresses only. -/
def check (g : Bound) (b : ByteArray) (l : Layout) (c : Request) : Except String Unit := do
  loadable c.moves b
  if c.moves then
    test (distinct ((entries b).map fun e => (e.site,8)) && (entries b).all fun e => (e.kind == 8 || e.kind == 37) &&
      (List.range 8).all fun i => access b (e.site+i) &&& 2 == 2) "relocations for the loader"
    for bias in [0,0x555555400000] do checkAt g (ready true b bias []) (l.shift bias) c
  else checkAt g (ready false b 0 l.choices) l c

end Short.Check
