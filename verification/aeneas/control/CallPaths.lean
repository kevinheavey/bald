import Observe

/-!
The order in which a function calls others, and what it hands them, for functions that start threads or do I/O and so do not
translate. Calls are found by name, and an argument is followed back through copies and borrows to the value that it names.
Block and local numbers do not appear. `GcCalls` and `DispatchCalls` say which calls they expect.
-/
namespace CallPaths
open Aeneas.Control

def blocks (p : Program) : List (Nat × Block) := p.toList.zipIdx.filterMap fun (b,pc) => b.map (pc,·)
def has (text part : String) : Bool := (text.splitOn part).length > 1

/-- An invocation without its type arguments, as the path and the arguments. -/
def parse (text : String) : List String × List String := Id.run do
  let mut path := ""
  let mut depth := 0
  let mut args : List String := []
  let mut arg := ""
  let mut inside := false
  let mut old := ' '
  for c in text.toList do
    if inside then
      if "([{<".contains c then depth := depth + 1
      if ")]}>".contains c && !(c == '>' && old == '-') then
        if depth == 0 then
          if arg != "" then args := args ++ [arg]
          break
        depth := depth - 1
      if c == ',' && depth == 0 then
        args := args ++ [arg]
        arg := ""
      else if !(c == ' ' && arg == "") then arg := arg.push c
    else if "[{<".contains c then depth := depth + 1
    else if "]}>".contains c then depth := if c == '>' && old == '-' then depth else depth - 1
    else if depth == 0 then
      if c == '(' then inside := true else path := path.push c
    old := c
  return ((path.splitOn "::").filter (· != ""), args)

def callName (text : String) : String := ((parse text).1.getLast?).getD ""

/-- What is written to a place as a whole. -/
def writes (p : Program) (place : String) : List (Bool × String) := (blocks p).flatMap fun (_,b) => b.ops.filterMap fun
  | .assign q v => if q == place then some (false,v) else none
  | .call q v => if q == place then some (true,v) else none
  | _ => none

def wrappers : List String := ["noretag ","uniq ","move ","copy ","read ","&two-phase-mut ","&mut ","&"]
def bare (text : String) : String := Id.run do
  let mut t := (text.splitOn " with_metadata(").headD text
  for _ in [0:4] do
    for w in wrappers do
      if t.startsWith w then t := (t.drop w.length).toString
  return t

/-- The local in a place, and the fields that the place goes through. References are left out. -/
def split (place : String) : String × String :=
  let t := (place.toList.filter fun c => !"()*".contains c)
  let base := t.takeWhile fun c => c == '_' || c.isAlphanum
  (String.ofList base,String.ofList (t.drop base.length))

/-- A list inside brackets, cut at the commas that are not inside of further ones. -/
def commas (text : String) : List String := (parse ("f(" ++ text ++ ")")).2

/-- What a value holds, if it is written out: a structure, a closure or a tuple. -/
def parts (v : String) : Option (String × List (String × String)) :=
  if v.startsWith "(" && v.endsWith ")" && !v.startsWith "(*" then
    some ("",(commas ((v.drop 1).dropEnd 1).toString).zipIdx.map fun (x,i) => (toString i,x))
  else match v.splitOn " { " with
    | path :: rest@(_ :: _) =>
      let last := if path.endsWith "}" then "closure" else ((path.splitOn "::").getLast?).getD path
      some (last,(commas ((" { ".intercalate rest).dropEnd 2).toString).map fun x =>
        match x.splitOn ": " with
        | f :: more => (f,": ".intercalate more)
        | [] => ("",x))
    | _ => none

def operators : List String := ["panic.+","panic.-","panic.*","panic.<<",">=","<",">"]

/-- The value behind an operand: a parameter by the name in `params`, the result of a call, or a constant. If the function calls
something more than once, its results are numbered. `whole` shows also what a structure holds. -/
def origin (p : Program) (params : List (String × String)) (whole : Bool) : Nat → String → String
  | 0, t => t
  | k+1, t =>
    match operators.findSome? fun o => match t.splitOn s!" {o} " with | [a,b] => some (a,o,b) | _ => none with
    | some (a,o,b) => "(" ++ origin p params whole k a ++ s!" {(o.replace "panic." "")} " ++ origin p params whole k b ++ ")"
    | none =>
    let t := bare t
    if t.startsWith "cast<" || t.startsWith "unsize_cast<" then origin p params whole k ((parse t).2.headD "") else
    if t.startsWith "[" && t.endsWith "]" && has t ", " then
      "[" ++ ", ".intercalate ((commas ((t.drop 1).dropEnd 1).toString).map (origin p params whole k)) ++ "]" else
    if t.startsWith "~" then "!" ++ origin p params whole k ((t.drop 2).toString.dropEnd 1).toString
    else
    let (base,fields) := split t
    -- An index is an operand of its own.
    let fields := match fields.splitOn "[" with
      | first :: rest => first ++ String.join (rest.map fun part => match part.splitOn "]" with
        | i :: more => "[" ++ origin p params whole k i ++ "]" ++ "]".intercalate more
        | [] => part)
      | [] => fields
    if !base.startsWith "_" then (if t.endsWith "}" || has t "{promoted_const}" then
      (((t.splitOn "::{promoted_const}").headD t |>.splitOn " {").headD t |>.splitOn "::").getLast?.getD t else t) else
    let value (v : String) (fields : String) : String := match parts v with
      | none => origin p params whole k v ++ fields
      | some (kind,ps) =>
        let read := (fields.splitOn ".").drop 1
        match ps.lookup (read.headD "") with
        | some x => origin p params whole k x ++ String.join (read.tail.map ("." ++ ·))
        | none => kind ++ "{" ++ (if whole then ", ".intercalate (ps.map fun (f,x) =>
            (if kind == "" || f.startsWith "_" then "" else f ++ ": ") ++ origin p params whole k x) else "") ++ "}" ++ fields
    match writes p base with
    | [] => (params.lookup base).getD base ++ fields
    | [(false,v)] => value v fields
    | [(true,v)] =>
      let (path,args) := parse v
      let f := (path.getLast?).getD ""
      if ["deref","deref_mut","branch","as_ref"].contains f then origin p params whole k (args.headD "") ++ fields
      else if ["len","index","is_empty"].contains f then f ++ "(" ++ ", ".intercalate (args.map (origin p params whole k)) ++ ")" ++ fields
      else
        let same := (blocks p).flatMap fun (_,b) => b.ops.filterMap fun
          | .call q w => if callName w == f then some q else none
          | _ => none
        f ++ (if same.length > 1 then s!"#{same.idxOf base + 1}" else "") ++ fields
    | several =>
      -- If one of them is a tuple, a field of the variable is a field of each.
      if fields != "" && several.any fun (called,v) => !called && (parts v).any (·.1 == "") then
        "[" ++ " | ".intercalate (several.map fun
          | (true,v) => callName v ++ fields
          | (false,v) => value v fields).eraseDups ++ "]" else
      "[" ++ " | ".intercalate (several.map fun
        | (true,v) => callName v
        | (false,v) => origin p params false k v).eraseDups ++ "]" ++ fields

/-- `x?` is what a value holds if it is there, and `x.name` what the variant `Name` of it holds. -/
def shorten (t : String) : String := match t.splitOn " as variant " with
  | first :: rest => first ++ String.join (rest.map fun part =>
    let path := String.ofList (part.toList.takeWhile (· != '.'))
    let name := ((path.splitOn "::").getLast?).getD path
    let after := (part.drop path.length).toString
    (if name == "Some" || name == "Continue" then "?" else "." ++ name.decapitalize) ++
      if after.startsWith "._0" then (after.drop 3).toString else after)
  | [] => t

def shown (p : Program) (params : List (String × String)) (text : String) : String :=
  let (path,args) := parse text
  shorten (((path.getLast?).getD "") ++ "(" ++ ", ".intercalate (args.map (origin p params true 14)) ++ ")")

/-- A function of Bald, and what to see of it. -/
structure Item where
  called : String
  program : Program
  params : List (String × String) := []
  /-- The calls to see, by how they start. One that ends with `()` shows only the name. -/
  watch : List String := []
  /-- Assignments to places that end like this. -/
  sets : List String := []
  /-- A variable to follow, set in `check`: the argument of the call in `more`. -/
  more : Option (String × Nat) := none
  flag : Option String := none
  /-- Tests to see, by the value that they look at. -/
  tests : List String := []
  /-- Outcomes of tests to leave out. -/
  without : List (String × String) := []
  /-- Tests of one value, or of what another of them gave, and the outcomes that they can have together, in the order of the
  tests. Other paths cannot be taken and are left out. A path may end before the last of them. -/
  known : List String := []
  together : List (List String) := []
  /-- Start at the first call with this name, or like `name(x`, and end where control comes back to it. -/
  round : Option String := none
  /-- Stop after the first call with this name. -/
  upto : Option String := none
  /-- The words, each a list of calls in order. -/
  words : List (List String)

/-- All ways to take one word of each part, one after another. -/
def each : List (List (List String)) → List (List String)
  | [] => [[]]
  | part :: rest => part.flatMap fun w => (each rest).map (w ++ ·)

def Item.value (i : Item) (v : String) : String := match parts v with
  | none => shorten (origin i.program i.params true 14 v)
  | some (kind,ps) => kind ++ "{" ++ ", ".intercalate (ps.map fun (f,x) =>
      (if kind == "" || f.startsWith "_" then "" else f ++ ": ") ++ shorten (origin i.program i.params true 14 x)) ++ "}"

/-- The variable behind the operand of a call that `flag` names, by the start of the call and the number of the argument. -/
def Item.findFlag (i : Item) (call : String) (n : Nat) : Option String := do
  let args ← (blocks i.program).findSome? fun (_,b) => b.ops.findSome? fun
    | .call _ v => if callName v == call then some (parse v).2 else none
    | _ => none
  match writes i.program (split (bare (args.getD n ""))).1 with
  | [(false,v)] => some (split (bare v)).1
  | _ => none

def Item.events (i : Item) (b : Block) : List String := b.ops.filterMap fun
  | .call _ v =>
    let name := callName v
    if i.watch.contains (name ++ "()") then some name else
    if !i.watch.any (·.startsWith (name ++ "(")) then none else
    let line := shown i.program i.params v
    if i.watch.any (line.startsWith ·) then some line else none
  | .assign q v => if i.flag.any (q == ·) then some ("more := " ++ i.value v) else
    let q := if q.startsWith "(*" then origin i.program i.params false 14 q else q
    i.sets.findSome? fun s => if q == s || q.endsWith ("." ++ s) then
      some (s ++ " := " ++ i.value v) else none
  | _ => none

def Item.edge (i : Item) (pc : Nat) (c : Choice) : Option (List String) :=
  let label := Observe.label c
  match i.program[pc]?.join with
  | some ⟨_,.switch test _ _⟩ =>
    let what := shorten (origin i.program i.params true 14 (match test with | .value t | .variant t => t))
    if label == "Break" || i.without.contains (what,label) then none
    else some ((if i.known.contains what then ["?" ++ what ++ " = " ++ label] else []) ++
      if i.tests.contains what then [what ++ " = " ++ label] else [])
  | _ => some []

/-- The first call with a name, or with a name and the arguments that `f` starts with. -/
def Item.find (i : Item) (f : String) : Option Nat := (blocks i.program).findSome? fun (pc,b) =>
  let here : Op → Bool
    | .call _ v => callName v == f || (f.startsWith (callName v ++ "(") && (shown i.program i.params v).startsWith f)
    | _ => false
  if b.ops.any here then some pc else none

def Item.view (i : Item) (entry : Nat) (stop : Option Nat) (events : Array (List String))
    (edges : Array (List (Choice × Option (List String)))) : View String where
  entry := entry
  stop pc := stop == some pc
  iteration := i.round.isSome
  emit pc _ := events[pc]?.getD []
  onEdge pc c := match (edges[pc]?.getD []).find? (·.1 == c) with | some (_,e) => e | none => some []

/-- The blocks between the start of a view and its end. -/
def Item.reached (i : Item) (entry : Nat) (stop : Option Nat) : Array Bool := Id.run do
  let mut seen := i.program.map fun _ => false
  let mut todo := [entry]
  for _ in [0:4 * i.program.size + 4] do
    let pc :: rest := todo | break
    todo := rest
    if (seen[pc]?).getD true then continue
    seen := seen.set! pc true
    if stop == some pc then continue
    if let some (some b) := i.program[pc]? then
      todo := (b.exit.edges.filter fun (c,_) => (i.edge pc c).isSome).map (·.2) ++ todo
  return seen

/-- Every path through the function gives one of the words, and every word belongs to a path. -/
def Item.check (i : Item) : Except String Unit := do
  for f in [i.round,i.upto].filterMap id do
    if (i.find f).isNone then throw s!"{i.called}: no call of {f}"
  let i := { i with flag := i.more.bind fun (f,n) => i.findFlag f n }
  let (entry,stop) := ((i.round.bind i.find).getD 0,i.upto.bind i.find)
  let reached := i.reached entry stop
  let events := i.program.mapIdx fun pc b => if reached[pc]?.getD false then (b.map i.events).getD [] else []
  let edges := i.program.mapIdx fun pc b => if !(reached[pc]?.getD false) then [] else (b.map fun b => b.exit.edges.map fun (c,_) => (c,i.edge pc c)).getD []
  let some all := traces i.program (i.view entry stop events edges) 20000 | throw s!"{i.called}: the paths have no end"
  let taken (w : List String) : Bool := i.known.isEmpty ||
    i.together.any fun row => (w.filterMap fun e => if e.startsWith "?" then some (e.drop 1).toString else none).isPrefixOf row
  let actual := (all.filter taken).map (·.filter (!·.startsWith "?"))
  unless Observe.same actual i.words do
    throw (s!"{i.called}\n" ++ String.join ((actual.filter (!i.words.contains ·)).eraseDups.map fun w => s!"  found    {w}\n") ++
      String.join ((i.words.filter (!actual.contains ·)).map fun w => s!"  expected {w}\n"))
  for name in i.watch do
    let start := if name.endsWith "()" then (name.dropEnd 2).toString else name
    unless i.words.any (·.any (·.startsWith start)) do throw s!"{i.called}: no call of {name}"

def names (ps : List String) : List (String × String) := ps.zipIdx.map fun (p,i) => (s!"_{i+1}",p)
/-- The parameters of a closure. -/
def closure := names ["self","args"]

/-- The calls to functions whose path starts with one of `crates` that no view shows, without those named in `aside`. -/
def unseen (items : List Item) (crates aside : List String) : List String := (items.flatMap fun i =>
  let watched := (items.filter (·.program == i.program)).flatMap (·.watch)
  (blocks i.program).flatMap fun (_,b) => b.ops.filterMap fun
    | .call _ v =>
      let name := callName v
      if crates.any (((parse v).1.headD "").startsWith ·) && !aside.contains name && !watched.any fun w => (name ++ "(").startsWith w || w.startsWith (name ++ "(") then
        some name else none
    | _ => none).eraseDups

def Item.swapped (i : Item) (what : String) : IO Item := do
  let mut program := i.program
  for (pc,b) in blocks i.program do
    if let ⟨_,.switch test _ _⟩ := b then
      if shorten (origin i.program i.params true 14 (match test with | .value t | .variant t => t)) == what then
        program ← Observe.swapped program pc
  return { i with program }

/-- Check all views. `faults` are tests whose outcomes are exchanged, to see that the check of the view then fails. -/
def run (title : String) (items : List Item) (faults : List (String × String)) (crates aside : List String) : IO Unit := do
  let hidden := unseen items crates aside
  unless hidden.isEmpty do throw (IO.userError s!"calls that no view shows: {hidden}")
  let mut paths := 0
  let mut wrong : List String := []
  for i in items do
    match i.check with
    | .ok _ => paths := paths + i.words.length
    | .error e => wrong := wrong ++ [e]
  unless wrong.isEmpty do throw (IO.userError ("\n".intercalate wrong))
  for (called,what) in faults do
    let some i := items.find? (·.called == called) | throw (IO.userError s!"no function {called}")
    if let .ok _ := (← i.swapped what).check then throw (IO.userError s!"{called}: exchanging the outcomes of {what} was not seen")
  IO.println s!"{title}: {items.length} views with {paths} paths"

/-- How a model names what a view shows: the view, how a word of this table starts, what an event that starts so stands for, and
the paths that the model has. -/
abbrev Model (E : Type) := String × String × List (String × List E) × List (List E)

/-- The views and the tables of a model have the same paths, but for those that `early` leaves out. -/
def modelled {E : Type} [DecidableEq E] [Repr E] (items : List Item) (models : List (Model E)) (early : String → List E → Bool) :
    IO Unit := do
  for (called,only,events,table) in models do
    let some i := items.find? (·.called == called) | throw (IO.userError s!"no function {called}")
    let words := (i.words.filter fun w => (" ".intercalate w).startsWith only).map fun w =>
      w.flatMap fun e => ((events.find? fun (start,_) => e.startsWith start).map (·.2)).getD []
    unless Observe.same (words.filter (!early called ·)) (table.filter (!early called ·)) do
      throw (IO.userError s!"{called} {only}: the model has other paths than {repr words}")

end CallPaths
