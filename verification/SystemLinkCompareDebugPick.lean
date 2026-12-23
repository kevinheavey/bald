import LinkEditSelect
import LinkReferenceStaticLink

/-! Which archive members GNU ld and LLD choose, and in what order. The order is visible in
the output of `-r`. Each linker searches while it reads its inputs, so two members that
could answer the same request are told apart by what is known at that moment. -/
namespace SystemLink.Debug.Pick
open LinkObjects Relr.Elf LinkEdit
open LinkReference.Sequence (Tree Item)

inductive Known where
  | wanted | weak | tentative | defined
  /-- Another file offers it. Only LLD remembers this. -/
  | offered (file : Nat)
  deriving BEq

structure File where
  bytes : ByteArray
  object : Object
  /-- The global names in the order of the table. -/
  names : List Symbol

def File.read (b : ByteArray) : ResultOf File := do
  let o ← LinkEdit.decode b
  return ⟨b,o,o.symbols.toList.filter fun s => !s.isLocal⟩

structure Search where
  files : Array File
  known : Std.HashMap Name Known := {}
  groups : Std.HashSet Name := {}
  taken : Std.HashSet Nat := {}
  order : Array Nat := #[]

def Search.state (s : Search) (n : Name) : Option Known := s.known[n]?

/-- The names that a file asks for and those that it defines, given the groups before it. -/
def Search.enter (s : Search) (n : Nat) (f : File) : Search × List Symbol × List Symbol := Id.run do
  let mut groups := s.groups
  let mut lost : Std.HashSet Nat := {}
  for x in f.object.sections do
    let some (word,sig,ms) := x.group | continue
    if word%2 == 0 then continue
    let name := signature f.object sig
    if groups.contains name then lost := lost.insertMany ms else groups := groups.insert name
  let (gives,asks) := f.names.partition fun x => x.sect != 0 && !lost.contains (x.sect-1)
  return ({s with groups, taken := s.taken.insert n, order := s.order.push n},gives,asks)

def isCommon (x : Symbol) : Bool := x.sect == 0x10000fff2 || x.kind == 5

def Search.define (s : Search) (x : Symbol) : Search :=
  match s.state x.name with
  | some .defined => s
  | some .tentative => if isCommon x then s else {s with known := s.known.insert x.name .defined}
  | _ => {s with known := s.known.insert x.name (if isCommon x then .tentative else .defined)}

def weak (x : Symbol) : Bool := x.binding == 2

/-! ## GNU ld -/

def Search.load (s : Search) (n : Nat) : Search := Id.run do
  let some f := s.files[n]? | return s
  let (s,gives,asks) := s.enter n f
  let s := gives.foldl Search.define s
  return asks.foldl (init := s) fun s x => match s.state x.name with
    | none => {s with known := s.known.insert x.name (if weak x then .weak else .wanted)}
    | some .weak => if weak x then s else {s with known := s.known.insert x.name .wanted}
    | _ => s

/-- Go through the index of one archive until a pass finds nothing. -/
def Search.scan (s : Search) (members : List Nat) : Search := Id.run do
  let mut s := s
  for _ in [:members.length+1] do
    let before := s.order.size
    for n in members do
      let some f := s.files[n]? | continue
      for x in f.names do
        if s.taken.contains n then break
        if x.sect == 0 then continue
        let take := match s.state x.name with
          | some .wanted => true
          | some .tentative => !isCommon x && !weak x && x.kind != 2
          | _ => false
        if take then s := s.load n
    if s.order.size == before then break
  return s

/-- Inputs as numbers of files. -/
inductive Part where
  | objects (ns : List Nat)
  | archive (ns : List Nat)

mutual
def gnuTree (fuel : Nat) (s : Search) : Tree Part → Search
  | .leaf (.objects ns) => ns.foldl (fun s n => if s.taken.contains n then s else s.load n) s
  | .leaf (.archive ns) => s.scan ns
  | .group ts => again fuel fuel s ts
def gnuTrees (fuel : Nat) (s : Search) : List (Tree Part) → Search
  | [] => s
  | t::ts => gnuTrees fuel (gnuTree fuel s t) ts
def again (fuel : Nat) : Nat → Search → List (Tree Part) → Search
  | 0, s, _ => s
  | n+1, s, ts =>
    let s' := gnuTrees fuel s ts
    if s'.order.size == s.order.size then s' else again fuel n s' ts
end

/-! ## LLD -/

/-- Read a file. A strong request for something that an earlier archive offers reads that
file at once. -/
def Search.parse : Nat → Search → Nat → Search
  | 0, s, _ => s
  | fuel+1, s, n => Id.run do
    if s.taken.contains n then return s
    let some f := s.files[n]? | return s
    let (s,gives,asks) := s.enter n f
    let s := gives.foldl Search.define s
    return asks.foldl (init := s) fun s x => match s.state x.name with
      | none => {s with known := s.known.insert x.name (if weak x then .weak else .wanted)}
      | some .weak => if weak x then s else {s with known := s.known.insert x.name .wanted}
      | some (.offered m) => if weak x then s else s.parse fuel m
      | _ => s

def Search.offer (fuel : Nat) (s : Search) (n : Nat) : Search := Id.run do
  let some f := s.files[n]? | return s
  let mut s := s
  for x in f.names do
    if s.taken.contains n then break
    if x.sect == 0 then continue
    match s.state x.name with
    | none | some .weak => s := {s with known := s.known.insert x.name (.offered n)}
    | some .wanted => s := s.parse fuel n
    | _ => pure ()
  return s

def lld (s : Search) (ts : List (Tree Part)) : Search :=
  let fuel := s.files.size+1
  (Tree.leavesAll ts).foldl (init := s) fun s t => match t with
    | .objects ns => ns.foldl (Search.parse fuel) s
    | .archive ns => ns.foldl (Search.offer fuel) s

/-! ## Inputs -/

mutual
private def number_ (files : Array File) : Tree Item → ResultOf (Array File × Tree Part)
  | .leaf (.required x) => do
    let more ← (← LinkReference.Whole.expand files.size [x] .runtime indexUnit).mapM File.read
    return (files ++ more,.leaf (.objects (List.range' files.size more.length)))
  | .leaf (.library a) => do
    let more ← (← a.lazyMembers files.size .runtime indexUnit).mapM File.read
    return (files ++ more,.leaf (.archive (List.range' files.size more.length)))
  | .group ts => do
    let (files,ts) ← numbers files ts
    return (files,.group ts)
private def numbers (files : Array File) : List (Tree Item) → ResultOf (Array File × List (Tree Part))
  | [] => return (files,[])
  | t::ts => do
    let (files,t) ← number_ files t
    let (files,ts) ← numbers files ts
    return (files,t::ts)
end

private def bytes (n : SymbolName) : Name := ⟨(n.bytes.map Nat.toUInt8).toArray⟩

/-- The chosen files in order. `start` is an entry point that the command names. -/
def pick (asLld : Bool) (start : Option SymbolName) (opt : LinkOptions) (items : List (Tree Item)) : ResultOf (List ByteArray) := do
  let (files,ts) ← numbers #[] items
  let ask := fun (s : Search) n => {s with known := s.known.insert (bytes n) .wanted}
  let s : Search := opt.forced.foldl ask {files}
  let s := if asLld then
      let s := lld s ts
      match start.bind fun n => s.state (bytes n) with
      | some (.offered n) => s.parse (files.size+1) n
      | _ => s
    else gnuTrees (files.size+1) (start.toList.foldl ask s) ts
  return s.order.toList.filterMap fun n => (files[n]?).map (·.bytes)

end SystemLink.Debug.Pick
