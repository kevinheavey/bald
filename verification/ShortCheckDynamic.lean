import ShortCheck
import ShortDynamic

/-! Checks the short description on programs with a loader and on shared libraries. `Dynamic.runs` speaks about every process. This tries a few
in which each name and version has an address of its own: a file finds its own definitions first, or others come before them, and
optional names are there or not. -/
namespace Short.Check
open Std

/-- `nameRow` for the first `count` rows. It reads the versions once, and takes each table to be in one piece. -/
def nameRows (b : ByteArray) (count : Nat) : Array NameRow :=
  let at_ := fun t => (tag b t).map (stored b)
  let strings := (at_ 5).getD 0
  let symbols := (at_ 6).getD 0
  let numbers := at_ 0x6ffffff0
  let named : HashMap Nat Version := (versions b).foldr (fun v t => t.insert v.number v.version) {}
  (Array.range count).map fun i =>
    let p := symbols+24*i
    let v := numbers.elim 1 fun t => num b (t+2*i) 2
    let n := v % 2^15
    ⟨text b (strings+num b p 4),byte b (p+4) / 16,byte b (p+4) % 16,byte b (p+5) % 4,num b (p+6) 2,num b (p+8) 8,num b (p+16) 8,n,2^15 ≤ v,
      if n < 2 then none else named[n]?⟩

def rowsOf (o : Object) : Array NameRow :=
  ((readSections o.bytes).toList.find? (·.kind == 11)).elim #[] fun t => nameRows o.bytes (t.size/24)

/-- `Object.opened`, with these rows. -/
def opened (o : Object) : Object := if !o.shared then o else { o with
  sections := (tag o.bytes 14).elim o.sections (fun i => #[{ (default : Section) with name := string o.bytes i }])
  symbols := (rowsOf o).flatMap fun r =>
    if r.defines then (r.names.map fun n => { (default : Symbol) with name := n, bind := if o.fills r then 1 else 2, kind := r.kind, place := 0xfff1, value := r.bind }).toArray
    else if r.place = 0 ∧ r.bind ≠ 0 then (r.names.map fun n => { (default : Symbol) with name := n, bind := r.bind, kind := r.kind }).toArray else #[] }

/-- What the inputs say about names, computed once. -/
structure Names where
  /-- The files of the command, with libraries. -/
  x : Inputs
  raw : Inputs
  c : Request
  own : Bound
  rules : List Rule
  listed : List Rule
  libraries : Array (Object × Array NameRow)
  /-- The library and the row of the definition that a linker finds. -/
  supplied : HashMap Name (Nat × NameRow) := {}
  /-- As `NameRow.names` has them. -/
  mentioned : HashMap Name Unit := {}
  /-- Those for a function and for data, as `mustShow` has them. -/
  functions : HashMap Name Unit := {}
  data : HashMap Name Unit := {}
  behind : Bool := false
  visibilities : HashMap Name Nat := {}
  /-- Whether some object needs the name. -/
  strong : HashMap Name Bool := {}

def names (x : Inputs) (c : Request) : Names := Id.run do
  let raw := x.filter (!·.shared)
  let libraries := (Short.libraries x).toArray.map fun o => (o,rowsOf o)
  let mut supplied := {}
  let mut mentioned := {}
  let mut functions := {}
  let mut data := {}
  for ((o,rows),i) in libraries.zipIdx do for r in rows do
    if r.bind != 0 then for n in r.names do
      mentioned := mentioned.insert n ()
      if r.suits 2 o then functions := functions.insert n ()
      if r.suits 1 o then data := data.insert n ()
    if r.defines then for n in r.names do supplied := supplied.insertIfNew n (i,r)
  let plain := bind (plainObjects x)
  let mut hidden : HashMap Name Unit := {}
  -- With LLD's rules also the other names of `keeping`, except those with small variables.
  let lld := c.lld == some true
  let rules := if lld then (readRules c.script.toList).getD [] else []
  let mut defined : HashMap Name Unit := {}
  for o in plain.x do
    if lld then for s in o.symbols do
      if s.bind == 0 || s.place == 0 then continue
      let first := !defined.contains s.name
      defined := defined.insert s.name ()
      if first && s.bind == 2 || s.common && (rules.any (·.pattern == s.name) || (ruleFor rules s.name).any (·.hides)) then
        hidden := hidden.insert s.name ()
    let table := (o.sections.toList.find? (·.kind == 2)).elim 0 (·.offset)
    for (s,i) in o.judged.zipIdx do
      let w := byte o.bytes (table+24*i+5) % 4
      if s.bind != 0 && (w == 1 || w == 2 || lld && w == 3) then hidden := hidden.insert s.name ()
  -- `replacer`, for each name.
  let mut replaced : HashMap Name Nat := {}
  let mut (storage,earlier) := (({} : HashMap Name Unit),({} : HashMap Name Unit))
  let mut (objects_,others) := (0,0)
  for o in x do
    if o.shared then
      let mut here : HashMap Name NameRow := {}
      for r in libraries[others]!.2 do if r.defines then for n in r.names do here := here.insertIfNew n r
      for (n,r) in here.toList do
        if o.fills r && (storage.contains n || !earlier.contains n) then replaced := replaced.insertIfNew n objects_
        earlier := earlier.insert n ()
      others := others+1
    else
      for s in o.symbols do if s.common then storage := storage.insert s.plain.name ()
      objects_ := objects_+1
  -- `yields`, for each name.
  let gives := fun (n : Name) => (plain.globals[n]?).any (·.1 == 2) && !hidden.contains n && replaced.contains n &&
    !(lld && (supplied[n]?).any fun (_,r) => r.size < (commonSize plain.x n).1)
  let settled := fun (k : Nat) (s : Symbol) => if s.bind != 0 && gives s.name && (s.common || (replaced[s.name]?).any (k < ·)) then {s with place := 0} else s
  let own := bind (plain.x.mapIdx fun k o => {o with symbols := o.symbols.map (settled k)})
  let mut visible := {}
  let mut strong := {}
  for o in own.x do
    let table := (o.sections.toList.find? (·.kind == 2)).elim 0 (·.offset)
    for (s,i) in o.judged.zipIdx do
      if s.bind == 0 then continue
      let w := byte o.bytes (table+24*i+5) % 4
      let v := visible.getD s.name 0
      visible := visible.insert s.name (if w == 0 then v else if v == 0 then w else min v w)
    for s in o.symbols do if s.bind != 0 then strong := strong.insert s.name (strong.getD s.name false || s.bind != 2)
  for o in own.x do for s in o.symbols do
    if let some (other,_) := if o.lld then none else s.same then
      let v := visible.getD s.name 0
      let w := visible.getD other 0
      visible := visible.insert s.name (if w == 0 then v else if v == 0 then w else min v w)
  return {x, raw, c, own, libraries, behind := behind x, supplied, mentioned, functions, data, visibilities := visible, strong,
          rules := (readRules c.script.toList).getD [], listed := (readRules c.lists).getD []}

variable (t : Names)

def Names.published (n : Name) : Option (Option Version × Bool) :=
  let tag := fun (v : Name) => if v = [] then none else some (sysvHash v,v)
  match splitName n with
  | (base,some (v,default)) => if (ruleFor (t.rules.filter (·.version == v)) base).any (·.hides) then none else some (tag v,!default)
  | (base,none) => (ruleFor t.rules base).elim (some (none,false)) fun r => if r.hides then none else some (tag r.version,false)

def Names.raw_ (n : Name) : Option Name := (t.own.globals[n]?).map fun (_,o,i) => t.raw[o]!.symbols[i]!.name

def Names.shown (n : Name) : Option (Option Version × Bool) := do
  let v := t.visibilities.getD n 0
  guard (v == 0 || v == 3)
  t.published (← t.raw_ n)

def Names.spoken (table : HashMap Name Unit) (n : Name) : Bool := (t.raw_ n).any fun raw => match splitName raw with
  | (base,none) => table.contains base
  | (base,some (v,default)) => table.contains (versioned base v) || default && table.contains base

/-- `mentioned` for a definition of the objects. -/
def Names.known (n : Name) : Bool := t.spoken t.mentioned n

def Names.asks (n : Name) : Bool := t.c.shared || t.c.exports || (ruleFor t.listed n).isSome || t.c.shown.any (fits · n)

def Names.wanted (n : Name) : Bool := t.asks n || t.known n

def Names.required (n : Name) : Bool := t.asks n ||
  t.spoken (match ((t.own.globals[n]?).map fun (_,o,i) => t.own.x[o]!.symbols[i]!.kind).getD 0 with | 0 => t.mentioned | 2 | 10 => t.functions | _ => t.data) n

def Names.asked (unasked : List Name) (n : Name) : Option (Name × Option Version) :=
  let (base,version) := splitName n
  if t.visibilities.getD n 0 != 0 then none
  else if let some (_,o,i) := t.own.globals[n]? then
    let kind := t.own.x[o]!.symbols[i]!.kind
    let mine := t.c.symbolic || !t.c.lists.isEmpty && (ruleFor t.listed n).isNone || t.c.symbolicFunctions && (kind == 2 || kind == 10)
    if t.c.shared && !(mine && (kind != 10 && kind != 6 || unasked.contains n)) then (t.shown n).map (base,·.1) else none
  else if unasked.contains n || (purpose t.own.x n).isSome then none
  else some (base,match t.supplied[n]? with
    | some (_,r) => r.version
    | none => version.map fun v => (sysvHash v.1,v.1))

/-! ## The file -/

/-- The file with its tables, read once. -/
structure Reading where
  b : ByteArray
  entries : List Fixup
  rows : Array NameRow
  /-- The rows that each hash table has for a name. -/
  tables : List (HashMap Name (List Nat))

/-- `tables`, where each table is in one piece. -/
def tablesOf (b : ByteArray) (rows : Array NameRow) : List (Name → List Nat) :=
  let name := fun i => if let some r := rows[i]? then r.name else (nameRow b i).name
  let gnu := (tag b 0x6ffffef5).map fun t => fun n => Id.run do
    let p := stored b t
    let word := fun i => num b (p+i) 4
    let h := gnuHash n
    let filter := num b (p+16+8*(h/64 &&& (word 8-1))) 8
    let buckets := 16+8*word 8
    let mut i := word (buckets+4*(h % word 0))
    if !(filter.testBit (h % 64) && filter.testBit ((h >>> word 12) % 64) && i != 0) then return []
    let mut out := []
    -- A bucket has no more rows than there are.
    for _ in [:rows.size+64] do
      let q := buckets+4*word 0+4*(i-word 4)
      let c := word q
      if c/2 == h/2 && name i == n then out := i :: out
      -- Behind the end of the file there are only zeros.
      if c % 2 == 1 || p+q ≥ b.size then break
      i := i+1
    return out.reverse
  gnu.toList ++ ((tag b 4).map (sysvRows b)).toList

/-- An entry can still name a row behind these. -/
def reading (b : ByteArray) (known : List Name) : Reading :=
  let es := entries b
  let strings := (tag b 5).getD 0
  -- The number of rows is only known from the sections. Without them the table of names comes behind.
  let sections := ((readSections b).toList.find? (·.kind == 11)).map (·.size/24)
  let count := min (b.size/24) (sections.getD ((strings-(tag b 6).getD strings)/24))
  let rows := nameRows b count
  let all := (HashMap.ofList ((known ++ rows.toList.map (·.name)).map (·,()))).toList.map (·.1)
  ⟨b,es,rows,(tablesOf b rows).map fun find => HashMap.ofList (all.map fun n => (n,find n))⟩

def Reading.row (r : Reading) (i : Nat) : NameRow := r.rows[i]?.getD (nameRow r.b i)

/-- `offering` for this file. -/
def Reading.offers (r : Reading) (n : Name) (version : Option Version) (need : Need) : Option NameRow :=
  let rows := (((r.tables.head?.bind (·[n]?)).getD []).map r.row).filter fun r =>
    [1,2,10].contains r.bind && [0,1,2,5,6,10].contains r.kind && (r.value != 0 || r.place == 0xfff1 || r.kind == 6) &&
      (r.place != 0 || need == .address && r.kind != 6)
  match version with
  | some v => rows.find? fun r => r.version == some v || r.version.isNone && !r.hidden
  | none => (rows.find? (·.number < 3)).or (match rows.filter (!·.hidden) with
    | [r] => some r
    | _ => none)

/-- One process to try. -/
structure World where
  bias : Nat
  /-- Other files define all names, and come first. An indirect function is an ordinary one there, as in another version of a library. -/
  taken : Bool
  /-- The names that nothing in the link has are there. -/
  extra : Bool
  /-- A program at a fixed address loads this library, and gives each function an address of its own. Calls still find the function itself. -/
  given : Bool := false
  /-- All functions of other files are indirect ones. -/
  indirect : Bool := false

/-- A file that has the name with this version at an address of its own. -/
def elsewhere (n : Name) (v : Option Version) (kind : Nat) : Definition :=
  let key := (hash (n,v)).toNat
  ({file := .empty, bias := 0x7e0000000000, number := 2+key % 2^20, below := 0x100000+key / 2^20 % 2^20 * 64},
    {name := n, bind := 1, kind, visibility := 0, place := 1, value := if kind == 6 then key % 4093 * 4 else 64*(1+key % 2^30), size := 8+key % 1021,
     number := 0, hidden := false, version := v})

/-- The name that a library of the command has for a request. -/
def Names.source (r : NameRow) : Option (Nat × NameRow) := t.supplied[r.version.elim r.name fun v => versioned r.name v.2]?

/-- `Idle`, for entry `e` with row `r`. -/
def Names.idle (b : ByteArray) (e : Fixup) (r : NameRow) : Bool := (!t.c.shared || t.c.settings.contains "defs") && e.kind == 7 && !eager b && r.version.isNone && r.value == 0 && (t.source r).isNone &&
  t.libraries.any fun (_,rows) => rows.any fun q => q.place == 0 && q.bind != 0 && q.bind != 2 && q.names.contains r.name

def World.find (w : World) (r : Reading) (m : Module) (need : Need) (n : Name) (v : Option Version) : Option Definition :=
  let own := if need == .copy then none else (r.offers n v need).map (m,·)
  let full := match v with
    | some v => versioned n v.2
    | none => n
  let given := fun (f : Definition) => if ![0,2].contains f.2.kind then f else
    if w.given && need == .address then (f.1,{f.2 with place := 0, value := f.2.value+16}) else if w.indirect && f.2.kind == 2 then (f.1,{f.2 with kind := 10}) else f
  let other := Option.map given <| match t.supplied[full]? with
    | some (_,s) => some (elsewhere n v (if w.taken && s.kind == 10 then 2 else s.kind))
    | none =>
      -- A program that loads this library, or a newer library, can have it.
      let kind := match t.own.globals[full]? <|> t.own.globals[n]? with
        | some (_,o,i) => t.own.x[o]!.symbols[i]!.kind
        | none => if t.own.x.any fun o => o.symbols.any fun s => s.name == n && s.kind == 6 then 6 else 0
      -- The loader finds what the file insists on, except for a late call that should be unused.
      if w.extra || t.strong.getD full false && !(r.entries.any fun e => let q := r.row e.symbol; q.name == n && v.isNone && t.idle r.b e q) then some (elsewhere n v kind) else none
  if w.taken && t.c.shared && !itselfFirst r.b then other.or own else own.or other

/-- What `Module.image` says, with tables for a quick look into the memory. -/
def World.load (w : World) (r : Reading) : Ready × Module :=
  let heads := (headers r.b).map fun h => {h with address := w.bias+h.address}
  let own := threadSize heads
  let m : Module := ⟨r.b,w.bias,1,if t.c.shared then own+0x7000 else own⟩
  let find := w.find t r m
  let late := if eager r.b || (tag r.b 23).isNone then [] else (tag r.b 3).toList.flatMap fun a => (List.range 16).map (a+8+·)
  let sites := r.entries.foldl (fun sites e =>
    let word := m.filled find e
    (List.range (e.width r.b)).foldl (fun s i => s.insert (e.site+i) (word.map (·.cell i))) sites) (HashMap.ofList (late.map (·,none)))
  let threads := HashMap.ofList <| (r.entries.filter (·.kind == 36)).filterMap fun e =>
    (m.target find e).map fun f => (w.bias+e.site,m.threadPlace f.1 (f.2.value+e.addend))
  let others := HashMap.ofList <| (1,m) :: (r.entries.filter (·.kind == 16)).filterMap fun e => (m.target find e).map fun f => (f.1.number,f.1)
  ({file := r.b, bias := w.bias, heads, loads := (heads.filter (·.kind == 1)).toArray, sites
    behind := (m.below : Int)-own, lookup := fun n offset => others[n]?.map (m.threadPlace · offset), described := (threads[·]?)},m)

/-- The objects as the program sees them in this process. -/
def World.objects (w : World) (r : Reading) (m : Module) (d : Decisions) : Inputs :=
  let ask := HashMap.ofList <| (t.strong.toList.map (·.1)).filterMap fun n => (t.asked d.unasked n).map (n,·)
  let answer := fun need thread n v => (w.find t r m (if thread then .call else need) n v).map fun f =>
    (if thread then m.threadPlace f.1 f.2.value else f.address,if f.2.place == 0 then 2 else f.2.kind,f.2.size)
  bound d (ask[·]?) answer t.own.x

/-! ## Testing the clauses -/

/-- A clause of the description by its name, with what goes wrong. -/
abbrev Clauses := List (String × Except String Unit)

def present (b : ByteArray) (a n : Nat) : Bool := n == 0 || (loads b).any fun h => h.address ≤ a && a+n ≤ h.address+h.stored

/-- `Searchable`, with a flag for each row from which a search ends. -/
def searchable (b : ByteArray) : Except String Unit := do
  for t in tag b 0x6ffffef5 do
    let word := fun a => numberAt b a 4
    let (n,start,blooms) := (word t,word (t+4),word (t+8))
    let buckets := t+16+8*blooms
    test (0 < n && 0 < blooms && present b t (16+8*blooms+4*n)) "the head of a hash table"
    let hash := fun i => buckets+4*n+4*(i-start)
    for k in [:n] do
      let first := word (buckets+4*k)
      if first != 0 then
        test (start ≤ first && present b (hash first) 4) "a bucket of a hash table"
        let last := Id.run do
          let mut i := first
          while present b (hash first) (4*(i-first+1)) && word (hash i) % 2 == 0 do i := i+1
          return i
        test (present b (hash first) (4*(last-first+1))) "a bucket without an end"
  for t in tag b 4 do
    let word := fun i => numberAt b (t+4*i) 4
    let (n,m) := (word 0,word 1)
    test (0 < n && present b t (4*(2+n+m)) && (List.range (n+m)).all fun i => word (2+i) < m) "the numbers in DT_HASH"
    let mut ends := (Array.replicate m false).modify 0 fun _ => true
    for k in [:n] do
      let mut i := word (2+k)
      let mut path := []
      while !ends[i]! && path.length ≤ m do
        path := i :: path
        i := word (2+n+i)
      test ends[i]! "a circle in DT_HASH"
      for j in path do ends := ends.set! j true

def inside (b : ByteArray) : Except String Unit :=
  test ([(7,8),(23,2),(36,35),(5,10)].all fun t => (tag b t.1).all fun a => (tag b t.2).any fun n =>
    present b a n) "a table outside of the file"

def orders (r : Reading) : Clauses :=
  let b := r.b
  let single := ((tags b).map (·.1)).filter (· != 1)
  [("orders.known",test (r.entries.all fun e => [8,37].contains e.kind && e.symbol == 0 || [16,17,18,36].contains e.kind ||
      [1,5,6,7,32,33].contains e.kind && e.symbol != 0) "a kind of entry"),
   ("orders.unnamed",test ((r.entries.all fun e => e.symbol != 0) || (nameRow b 0).bind == 0) "a first name"),
   ("orders.plain",test (r.entries.all fun e => ![6,7,16].contains e.kind || e.addend == 0) "an addend"),
   ("orders.apart",test (distinct (r.entries.map fun e => (e.site,e.width b))) "two entries for one place"),
   ("orders.writable",test (r.entries.all fun e => (List.range (e.width b)).all fun i => access b (e.site+i) &&& 2 == 2) "memory that can't be written"),
   ("orders.counted",test (((((tag b 7).elim [] fun a => records b a ((tag b 8).getD 0)).take ((tag b 0x6ffffff9).getD 0)).all (·.kind == 8))) "DT_RELACOUNT"),
   ("orders.sizes",test ([(9,24),(11,24),(20,7),(37,8)].all (fun t => (tag b t.1).all (· == t.2)) && ((tag b 23).isNone || (tag b 20).isSome)) "sizes"),
   ("orders.understood",test ((tags b).all fun t => knownTags.contains t.1) "a tag without a meaning here"),
   ("orders.headers",test ((headers b).all fun h => h.stored ≤ h.size && (h.kind != 4 && h.kind != 0x6474e553 || h.size == h.stored) && (h.stored == 0 || (loads b).any fun g => g.address ≤ h.address && h.address+h.stored ≤ g.address+g.stored &&
      h.offset+g.address == g.offset+h.address)) "a header for something that isn't in memory"),
   ("orders.directory",test (single.eraseDups.length == single.length) "the dynamic section")]

def Names.optional (n : Name) : Bool := !t.c.shared && !t.supplied.contains n && !t.own.globals.contains n && !t.strong.getD n false

def requests (r : Reading) (unasked : List Name) : Clauses :=
  let b := r.b
  let c := t.c
  let needed := neededNames b
  let all := t.libraries.toList.map (·.1.needed)
  let paths := if c.paths.isEmpty then none else some ([58].intercalate c.paths)
  -- The names on which an object or the command insists: without their versions, and as the loader has to look for them.
  let insisted := c.asked ++ (t.strong.toList.filter (·.2)).map (·.1)
  let firm : HashMap Name Unit := .ofList (insisted.map fun n => ((splitName n).1,()))
  let owed : HashMap (Name × Option Version) Unit := .ofList ((insisted.filterMap (t.asked [])).map (·,()))
  [("requests.loader",test (c.shared || ((headers b).find? (·.kind == 3)).any fun h => some (text b h.offset) == c.loader && h.stored == (text b h.offset).length+1) "the loader of the program"),
   ("requests.located",test (c.shared || (headers b).all (fun h => h.kind != 6 || stored b h.address == num b 32 8) &&
      (num b 16 2 != 3 || (headers b).any (·.kind == 6))) "PT_PHDR"),
   ("requests.needed",test (needed == all.eraseDups) s!"{needed.map show_} of {all.map show_}"),
   ("requests.named",test ((tag b 14).map (string b) == c.soname && (tag b 29).map (string b) == (if c.oldPaths then none else paths) &&
      (tag b 15).map (string b) == if c.oldPaths then paths else none) "DT_SONAME or the search path"),
   ("requests.names",do
      for e in r.entries do
        let y := r.row e.symbol
        if e.symbol == 0 || e.kind == 5 then continue
        test (if y.place != 0 then r.tables.any fun t => (t[y.name]?).any (·.contains e.symbol) else
          y.visibility == 0 && (y.bind == 2 && !owed.contains (y.name,y.version) || y.bind != 2 && firm.contains y.name && ((t.source y).isSome || c.shared && !c.settings.contains "defs" && y.version.isNone || t.idle b e y)))
          s!"no reason to ask for {show_ y.name}"),
   ("requests.versions",do
      for v in versions b do if let some lib := v.library then
        test (v.flags &&& 2 == 2 || t.libraries.any fun (o,_) => o.needed == lib && (versions o.bytes).any fun w => w.library.isNone && w.version == v.version)
          s!"no version {show_ v.version.2} in {show_ lib}"),
   ("requests.records",
      let last := fun (next : Nat) (ps : List Nat) => ps.getLast?.all fun p => numberAt b (p+next) 4 == 0
      let needs := versionTable b 0x6ffffffe 12
      let defined := versionTable b 0x6ffffffc 16
      test ((needs ++ defined).all (fun p => numberAt b p 2 == 1) && last 12 needs && last 16 defined && needs.all fun p => last 12 (neededBy b p)) "more versions than their number says"),
   ("requests.numbered",test (((versions b).map (·.number)).eraseDups.length == (versions b).length) "two versions with one number"),
   ("requests.numbered",test ((r.entries.map (·.symbol) ++ r.tables.flatMap fun u => u.toList.flatMap (·.2)).all fun i =>
      (r.row i).number < 2 || (r.row i).version.isSome) "a version without a name"),
   ("requests.packed",
      let libc := (versions b).filter (·.library == some (ascii "libc.so.6"))
      test ((tag b 36).isNone || libc.isEmpty || libc.any (·.version.2 == ascii "GLIBC_ABI_DT_RELR")) "packed relocations without a word to glibc"),
   ("requests.optional",test (unasked.all fun n => t.own.globals.contains n || t.optional n) "a name that isn't optional"),
   ("requests.settings",test (c.settings.all fun s => settings.contains s || s.startsWith "max-page-size=" || s.startsWith "common-page-size=") "a setting without a meaning here"),
   ("requests.symbolic",test (!itselfFirst b || c.symbolic) "DT_SYMBOLIC"),
   ("requests.unique",test ((tag b 0x6ffffdf4).getD 0 == if c.lld != some true && (c.settings.filter fun s => s == "unique" || s == "nounique").getLast? == some "unique" then 1 else 0) "DT_GNU_FLAGS_1"),
   ("requests.eager",test (eager b == ((c.settings.filter fun s => s == "now" || s == "lazy").getLast? == some "now")) "when functions are bound"),
   ("requests.flags",test (!c.shared || loaderFlags.all fun f => ((tag b 0x6ffffffb).getD 0 &&& f.2 != 0) == c.settings.contains f.1 && (tag b 0x6ffffffb).getD 0 &&& 0x08000000 == 0) "DT_FLAGS_1"),
   ("requests.threads",test (!c.shared || !r.entries.any (·.kind == 18) || (tag b 30).getD 0 &&& 16 == 16) "DF_STATIC_TLS"),
   ("requests.understood",test ((readRules c.script.toList).isSome && (readRules c.lists).isSome && !(c.shared && !(c.lists.isEmpty && c.shown.isEmpty) && c.symbolic)) "a list of names without a meaning here")]

variable (l : Layout)

/-- `Layout.Has` for the target of a definition. -/
def Names.has (kept : HashMap (Nat × Nat) Unit) : Target → Bool
  | .inside o s i => kept.contains (o,s) && !l.omits o s i
  | .number _ => true
  | .common n => l.commons.contains n
  | .same n other plus => (t.own.globals[other]?).any fun (_,p,j) =>
    let u := t.own.x[p]!.symbols[j]!.target p
    l.names n == some (((l.address t.own.x u : Int)+plus) % 2^64).toNat && match u with
      | .inside o s i => kept.contains (o,s) && !l.omits o s i
      | .common n => l.commons.contains n
      | .number _ => true
      | _ => false
  | .open_ .. => false

def presents (b : ByteArray) (kept : HashMap (Nat × Nat) Unit) (o i : Nat) (r : NameRow) : Bool :=
  let y := t.own.x
  let s := y[o]!.symbols[i]!
  let u := s.target o
  let a := l.address y u
  r.name == (splitName s.name).1 && some (r.version,r.hidden) == t.shown s.name && (r.bind == s.bind || t.c.lld == some true && t.c.wrapped.contains s.name) && r.visibility == t.visibilities.getD s.name 0 &&
  t.has l kept u && r.place != 0 && (num b 16 2 != 3 || r.kind == 6 || (r.place == 0xfff1) == (u matches .number _)) &&
  if s.kind == 6 || s.same.isSome && r.kind == 6 then r.kind == 6 && (s.same.isSome || r.size == s.size || s.size == 0) && a == (template (headers b)).elim 0 (·.address)+r.value
  else if s.kind == 10 then match l.stub a with
    | none => r.kind == 10 && r.value == a
    | some p => r.kind == 2 && r.value == p
  else r.value == a && (s.kind == 0 && r.kind ≤ 2 ||
    if s.common then r.kind == 1 && (commonSize y s.name).1 ≤ r.size &&
      (t.supplied[s.name]?).all (fun (i,q) => !(t.libraries[i]!.1.lld || q.bind == 1) || q.kind != 1 || q.size ≤ r.size) && (l.data y).all fun d => d.1 == a || d.1+d.2.1 ≤ a || a+r.size ≤ d.1
    else (r.kind == s.kind || s.bind == 2 && s.kind ≤ 2 && r.kind ≤ 2) && (r.size == s.size || s.size == 0))

def Names.unloaded (o i : Nat) : Bool := match t.own.x[o]!.symbols[i]!.target o with
  | .inside _ s _ => !(t.own.x.at_ (o,s)).loaded
  | _ => false

def exports_ (r : Reading) (fixed : Ready) (kept : HashMap (Nat × Nat) Unit) : Clauses :=
  let b := r.b
  let y := t.own.x
  let copies := r.entries.filter (·.kind == 5)
  -- The names of the inputs and of the file are all that anybody can look for with success.
  [("exports.alike",do
      test (!r.tables.isEmpty) "no hash table"
      for u in r.tables do for (n,js) in u do for j in js do
        let q := r.row j
        test (q.place == 0 && q.value == 0 || r.tables.all fun v => (v.getD n []).contains j) s!"{show_ n} is not in all hash tables"),
   ("exports.complete",do
      for (n,_,o,i) in t.own.globals do
        if (t.shown n).isNone || !t.required n then continue
        let base := (splitName n).1
        let there := r.tables.any fun u => (u.getD base []).any fun j => presents t l b kept o i (r.row j)
        test (there || t.unloaded o i || t.c.collect && !t.c.shared && !t.known n && !kept.contains (o,y[o]!.symbols[i]!.place))
          s!"others can't find {show_ n}"),
   ("exports.honest",do
      for u in r.tables do for (_,js) in u do for j in js do
        let q := r.row j
        if q.place == 0 then continue
        -- A definition can have its version in its name in the object file.
        let full := q.version.elim q.name fun v => versioned q.name v.2
        let mine := [q.name,full].any fun n => (t.own.globals[n]?).any fun (_,o,i) => presents t l b kept o i q && (t.wanted n || t.behind) || t.unloaded o i
        let shares := !t.c.shared && copies.any fun e => q.value == e.site && (t.source (r.row e.symbol)).any fun (o,d) =>
          t.libraries[o]!.2.any fun a => a.defines && a.value == d.value && q.name == a.name && (q.version == a.version || q.version.isNone) && q.kind == a.kind && q.size == a.size
        let linker := !t.own.globals.contains q.name && (purpose y q.name).any fun p =>
          serves t.own fixed fixed.memory l kept (some q.value) p || match p with
            -- The search only knows the rows that the program uses.
            | .row s last => (l.first s == 0) && (members t.own s).any fun (o,s) => kept.contains (o,s) &&
                l.start (o,s)+(if last then (y.at_ (o,s)).size else 0) == q.value
            | _ => false
        let version := q.place == 0xfff1 && (versions b).any (·.version.2 == q.name)
        test (mine || shares || linker || version) s!"the row of {show_ q.name}"),
  ("exports.hidden",do
    for u in r.tables do for (_,js) in u do for j in js do
      let q := r.row j
      test (q.place != 0 || q.value == 0 || !q.hidden || (t.source q).any (·.2.hidden)) s!"the version of {show_ q.name}")]

def starts (b : ByteArray) (fixed : Ready) (kept : HashMap (Nat × Nat) Unit) : Clauses := [("starts.functions",do
  for (code,n) in [(12,t.c.init),(13,t.c.fini)] do
    match t.own.globals[n]? with
    | some (_,o,i) =>
      let u := t.own.x[o]!.symbols[i]!.target o
      test (t.has l kept u && tag b code == some (l.address t.own.x u)) s!"the tag for {show_ n}"
    | none => test (tag b code).isNone s!"a tag without {show_ n}"),
  ("starts.rows",do
  for (name,first,size) in [(".preinit_array",32,33),(".init_array",25,27),(".fini_array",26,28)] do
    let some stop := row t.own fixed.memory l kept (ascii name) false | throw s!"the order of {name}"
    test ((tag b size).getD 0 == stop-l.first (ascii name) && (l.row (ascii name) == [] ||
      tag b first == some (l.first (ascii name)) && !(t.c.shared && name == ".preinit_array"))) s!"the tags of {name}")]

def unprotected (b : ByteArray) (a n : Nat) : Bool := free_ ((headers b).filter (·.kind == 0x6474e552)) a n

def copied (r : Reading) (e : Fixup) : Except String Unit := do
  let b := r.b
  let q := r.row e.symbol
  let what := s!"the copy of {show_ q.name}"
  let some (o,d) := t.source q | throw s!"{what}: no library has it"
  let (lib,rows) := t.libraries[o]!
  test (!t.c.shared && q.place != 0 && (q.visibility == 0 || q.visibility == 3) && q.bind != 0 && q.value == e.site && d.visibility == 0 && d.kind ≤ 1 && d.size == q.size) what
  test (e.site % Nat.gcd (alignmentAt lib.bytes d.value) d.value == 0) s!"{what}: alignment"
  test ((List.range q.size).all fun i => access b (e.site+i) % 8 == 6) s!"{what}: access"
  test (access lib.bytes d.value &&& 2 != 2 || !unprotected lib.bytes d.value q.size || unprotected b e.site q.size) s!"{what}: protected"
  for a in rows do
    if !(a.defines && a.value == d.value && a.kind ≤ 1) then continue
    test (a.size ≤ q.size) s!"{what}: too short for {show_ a.name}"
    for n in a.names do
      if t.own.globals.contains n || (t.supplied[n]?).any (fun s => s.1 != o || s.2 != a) || !(a.bind == 1 || t.strong.contains n) then continue
      test (r.tables.any fun u => (u.getD a.name []).any fun j => let s := r.row j
        s.place != 0 && s.value == e.site && (s.version == a.version || s.version.isNone) && (!s.hidden || a.hidden)) s!"{what}: {show_ a.name} is something else"

def late (r : Reading) (i : Nat) (e : Fixup) : Bool := (do
  let b := r.b
  let m : Memory := fun a => (mapped b a).map .byte
  let has := fun (a : Nat) (code : List Nat) => (List.range code.length).all fun i => m (a+i) == some (Cell.byte code[i]!) && access b (a+i) &&& 1 == 1
  let got ← tag b 3
  let p := wordAt b e.site
  let p := if has p [0xf3,0x0f,0x1e,0xfa] then p+4 else p
  guard (has p [0x68] && m.number (p+1) 4 == some i)
  let p := if has (p+5) [0xf2] then p+6 else p+5
  guard (has p [0xe9])
  let head ← m.names (p+1) 4 (-4)
  guard (has head [0xff,0x35] && m.names (head+2) 4 (-4) == some (got+8))
  let p := if has (head+6) [0xf2] then head+7 else head+6
  guard (has p [0xff,0x25] && m.names (p+2) 4 (-4) == some (got+16))
  return wordAt b (got+8) == 0 && wordAt b (got+16) == 0 && (List.range 16).all (fun i => access b (got+8+i) &&& 2 == 2) &&
    unprotected b e.site 8).getD false

/-! ## The search -/

/-- Optional names for which the file doesn't ask the loader, except for a call that then never runs. -/
def Names.unasked (r : Reading) : List Name :=
  let rows : HashMap Name Unit := HashMap.ofList ((r.entries.filter fun e => e.symbol != 0 && e.kind != 7).map fun e => ((r.row e.symbol).name,()))
  (t.strong.toList.filter fun (n,_) => !rows.contains n && if t.c.shared then t.own.globals.contains n else
    t.optional n).map (·.1)

/-- Place what others find in the file, and what the loader calls. -/
def Names.seeds (g : Bound) (b : Ready) (r : Reading) : Solve Unit := do
  let m := b.memory
  for (n,_,o,i) in t.own.globals do
    if (t.shown n).isNone || t.unloaded o i then continue
    let s := t.own.x[o]!.symbols[i]!
    let some js := (r.tables.head?.bind (·[(splitName n).1]?)) | continue
    let some j := js.find? fun j => let q := r.row j; q.place != 0 && some (q.version,q.hidden) == t.shown n | continue
    let q := r.row j
    let a := q.value+if q.kind == 6 then (template b.heads).elim 0 (·.address) else b.bias
    if s.kind == 10 && q.kind != 10 then meet g m (s.target o) 10 (.number a) false
    else if s.kind == 10 then meet g m (s.target o) 10 (.chosen a) true
    else meet g m (s.target o) s.kind (.number a) false
  for (code,n) in [(12,t.c.init),(13,t.c.fini)] do
    if let some a := tag r.b code then if let some (_,o,i) := t.own.globals[n]? then
      meet g m (t.own.x[o]!.symbols[i]!.target o) 2 (.number (b.bias+a)) true
  for (name,first) in [(".preinit_array",32),(".init_array",25),(".fini_array",26)] do
    if let some a := tag r.b first then placeRow g m (ascii name) (b.bias+a)

/-- Words for optional names that the loader doesn't fill in, although it looks for the name. -/
def Names.cleared (r : Reading) (l : Layout) : List Site :=
  let filled : HashMap Nat Unit := HashMap.ofList (r.entries.map (·.site,()))
  l.kept.flatMap fun (o,s) => (t.own.x[o]!.relocs[s]!.zipIdx).filterMap fun (e,n) =>
    let y := t.own.x[o]!.symbols[e.symbol]!
    if y.bind == 2 && t.optional y.name && !filled.contains (l.place o s e.offset) &&
      (formula e.kind).any (fun f => f.1 == .plain || f.1 == .relative) then some (o,s,n) else none

/-- Calls by way of a word that isn't only for calls. -/
def Names.direct (r : Reading) (l : Layout) : List Site :=
  let own : Memory := fun a => (mapped r.b a).map .byte
  let kinds : HashMap Nat Nat := HashMap.ofList (r.entries.map fun e => (e.site,e.kind))
  let table := (l.names (ascii "_GLOBAL_OFFSET_TABLE_")).getD 0
  l.kept.flatMap fun (o,s) => (t.own.x[o]!.relocs[s]!.zipIdx).filterMap fun (e,n) => do
    guard e.calls
    let p := l.place o s e.offset
    let a ← if e.kind == 4 then own.names p 4 e.addend else (own.number p 8).map fun v => (((v : Int)+table-e.addend) % 2^64).toNat
    let (q,_) ← through own a
    guard (kinds[q]? != some 7)
    return (o,s,n)

def Names.solve (r : Reading) : Except String Layout := do
  let w : World := ⟨if num r.b 16 2 == 2 then 0 else trial,false,true,false,false⟩
  let (b,m) := w.load t r
  let g := bind (w.objects t r m {unasked := t.unasked r})
  solveAt g b t.c [] (t.seeds g b r)

/-- Our file in one process. It doesn't run if something is missing, and then the description says nothing. -/
def World.check (w : World) (r : Reading) (l : Layout) (d : Decisions) : Clauses :=
  let (g,m) := w.load t r
  if w.given && !t.c.shared then [] else
  if r.entries.any fun e => e.kind != 36 && e.kind != 5 && (m.filled (w.find t r m) e).isNone && !t.idle r.b e (r.row e.symbol) then [] else
  let y := w.objects t r m d
  let l := l.shift w.bias
  let writable := (((l.data y).filter (·.2.2)).map fun d => (d.1,d.2.1)).mergeSort (fun a b => decide (a.1 ≤ b.1)) |>.toArray
  [("runs.program",checkAt (bind y) g l t.c),
   ("runs.addresses",do
      for u in r.tables do for (_,js) in u do for j in js do
        let q := r.row j
        if q.place == 0 && q.value != 0 then
          test (!t.c.shared && (w.find t r m .call q.name q.version).all fun f => jumps g.memory writable (w.bias+q.value) f.word) s!"the address for {show_ q.name}")]

/-- The names that the objects define. -/
def Names.base : List Name := t.own.globals.toList.map (splitName ·.1 |>.1)

/-- The file and the libraries of the command are a process by themselves, so `Dynamic.runs` says something. Only a library can need names
from the program that loads it. -/
def alone (r : Reading) : Except String Unit := do
  let block := threadSize (headers r.b)
  let p : Process := ⟨r.b,0,1,block⟩ :: t.libraries.toList.zipIdx.map fun ((o,_),i) => ⟨o.bytes,0x10000000*(i+1),i+2,block+0x1000*(i+1)⟩
  let mut seen : HashMap (Nat × Nat) Unit := {}
  for e in r.entries do
    if e.symbol == 0 || seen.contains (e.kind,e.symbol) then continue
    seen := seen.insert (e.kind,e.symbol) ()
    let q := r.row e.symbol
    let found := (p[0]!.target (p.find 0) e).isSome
    test (found || q.bind == 2 || t.c.shared && (t.source q).isNone || t.idle r.b e q) s!"no library of the command has {show_ q.name}"

/-- All of `DynamicLinks`, with the processes that this tries. -/
def Names.clauses (r : Reading) (l : Layout) : Clauses :=
  let b := r.b
  let d : Decisions := {unasked := t.unasked r, cleared := t.cleared r l, direct := t.direct r l}
  let fixed : Ready := {file := b, bias := 0, heads := headers b, loads := (loads b).toArray, sites := {}}
  let kept : HashMap (Nat × Nat) Unit := HashMap.ofList (l.kept.map (·,()))
  [("fits",mappable (t.c.moves || t.c.shared) b),("visible",test (t.c.shared || visible b) "program headers in memory")] ++
  orders r ++ requests t r d.unasked ++ starts t l b fixed kept ++ exports_ t l r fixed kept ++
  [("copied",do for e in r.entries do if e.kind == 5 then copied t r e),
   ("late",do
      if !eager b then for (e,i) in ((tag b 23).elim [] fun a => records b a ((tag b 2).getD 0)).zipIdx do
        test (e.kind == 7 && late r i e || e.kind == 36 || e.kind == 37) s!"the late call of {show_ (r.row e.symbol).name}")] ++
  [("alone",alone t r)] ++
  -- Not the loader, but the file fixes the place of a program that can't move.
  let there := num b 16 2 == 2
  ([⟨0,false,true,false,false⟩,⟨if there then 0 else 0x555555400000,true,true,false,false⟩,⟨if there then 0 else 0x555555400000,true,false,false,false⟩,⟨0x555555400000,true,true,true,false⟩,
    ⟨if there then 0 else 0x555555400000,true,true,t.c.shared,true⟩] : List World).flatMap fun w => w.check t r l d

/-- The clauses that fail, each with a reason. -/
def Names.failures (b : ByteArray) (l : Layout) : List (String × String) :=
  -- Tables without an end are too large to look at, and so is a copy that is larger than all libraries.
  if let .error e := inside b then [("orders.inside",e)] else
  if let .error e := searchable b then [("orders.searchable",e)] else
  let r := reading b t.base
  if r.entries.any fun e => e.width b > 8 && e.kind == 5 && t.libraries.all fun (o,_) => (loads o.bytes).all (·.size < e.width b) then [("copied","the size of a copy")] else
  ((t.clauses r l).filterMap fun (n,r) => match r with
    | .error e => some (n,e)
    | .ok _ => none).foldl (fun out f => if out.any (·.1 == f.1) then out else out ++ [f]) []

end Short.Check
