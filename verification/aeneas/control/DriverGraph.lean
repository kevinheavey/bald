import Observe
import LinkRoutes

/-!
Read words of calls from the control flow of a Rust function. Sites are
found by the name of the called function and results by following the value
to the test that looks at it. Block and local numbers do not appear, so an
edit that only moves them needs no change here.
-/
namespace DriverGraph
open Aeneas.Control LinkRoutes LinkSchedule

variable {F : Type} [DecidableEq F] [Repr F]

inductive Label (F : Type) where
  | event (e : Event Call F)
  /-- The caller finds out whether this call has succeeded. -/
  | sees (x : Call ⊕ F) (ok : Bool)
  /-- A test that other functions repeat. -/
  | fact (key value : String)
  /-- The result of this call is the result of the function. -/
  | tail (x : Call ⊕ F)
  /-- The path leaves the links that the theorems are about. -/
  | leave (reason : String)
  /-- The function returns the result of a call that belongs to no stage. -/
  | unknown
  /-- A result that the function returns turned out to be an error. -/
  | failed
  | ok | err
  deriving DecidableEq, Repr

def Label.leaves : Label F → Bool | .leave _ => true | _ => false

/-- The functions that a call runs, in the order of its arguments. -/
def Label.runs : Label F → List F
  | .event (.enter f _) | .event (.loop f _) => [f]
  | .event (.fork f _ g _) => [f,g]
  | _ => []

/-- What to record at a call. -/
structure Site (F : Type) where
  callee : String
  labels : List (Label F) := []
  /-- Results to follow. The string selects a part of the returned tuple. -/
  results : List (String × (Call ⊕ F)) := []
  count : Nat := 1
  /-- Parts of a result that say only that the call has failed. -/
  partial_ : List String := []
  /-- What to record where the result is Some. -/
  onSome : List (Label F) := []
  /-- The site lies after this call, or cannot. -/
  follows : Option String := none
  avoids : Option String := none
  /-- The function returns the result directly, or does not. -/
  returned : Option Bool := none
  /-- The function that this call runs is a parameter, so it has no name here.
  The call that supplies it names it among its arguments. -/
  parameter : Bool := false
  supplies : List F := []
  /-- What the function says about the arguments. -/
  mentions : List String := []

/-- What a function returns. -/
inductive Kind where
  | result
  /-- Something that is never an error. -/
  | plain
  /-- The results of its calls, side by side. It counts as failed if one of
  them is an error. The flag says that another call in it can fail. -/
  | bundle (foreign : Bool)
  deriving DecidableEq

structure Spec (F : Type) where
  sites : List (Site F) := []
  /-- Switch arms with such a name, and values of such a variant. -/
  arms : List (String × Label F) := []
  assigns : List (String × Label F) := []
  /-- Before a result that is not an error. -/
  closing : List (Label F) := []
  /-- Switches on a boolean that is read from such a place. -/
  tests : List (String × String) := []
  /-- The test of a captured boolean that guards such a call. -/
  guards : List (String × String) := []
  kind : Kind := .result
  /-- The path of each function that a call has to name. -/
  paths : List (F × String) := []
  entry : Nat := 0
  stop : List Nat := []
  iteration : Bool := false

def has (text part : String) : Bool := (text.splitOn part).length > 1

/-- The text passes on this place and not only a part of it. -/
def moves (text place : String) : Bool :=
  ((text.splitOn ("move " ++ place)).drop 1).any fun rest => rest == "" || (match rest.toList.head? with
    | some c => c == ',' || c == ')' || c == ' '
    | none => true)

def blocks (p : Program) : List (Nat × Block) := p.toList.zipIdx.filterMap fun (b,pc) => b.map (pc,·)

def inOrder (text : String) : List String → Bool
  | [] => true
  | x :: xs => match text.splitOn x with
    | _ :: rest@(_ :: _) => inOrder (x.intercalate rest) xs
    | _ => false

/-- The function that a call names, without its arguments. -/
def callee (invocation : String) : String := (invocation.splitOn "(move ").headD invocation

/-- The calls of a function. A star in the name stands for any text. -/
def calls (p : Program) (part : String) : List (Nat × String × String) := (blocks p).flatMap fun (pc,b) => b.ops.filterMap fun
  | .call place invocation => if has (callee invocation) ((part.splitOn "*").headD "") &&
      inOrder (callee invocation) (part.splitOn "*") then some (pc,place,invocation) else none
  | _ => none

/-- The path of a program, for a closure that of its type. -/
def ident (path : String) : String :=
  let own := ((path.splitOn " for ").getLast?).getD path
  if has own "{closure" then
    let parts := own.splitOn "{closure"
    "{closure".intercalate (parts.dropLast ++ [((parts.getLast?.getD "").splitOn "}").headD "" ++ "}"])
  else (path.splitOn "<").headD path

/-- The text names these paths in this order, and not only something inside of them. -/
def ordered (text : String) : List String → Bool
  | [] => true
  | x :: xs =>
    let parts := (text.splitOn x).drop 1
    (List.range parts.length).any fun i =>
      !((parts.getD i "").startsWith "::") && ordered (x.intercalate (parts.drop i)) xs

def through : List String := ["::map_err","::with_kind","::with_context","::context","::map<","::and_then","::inspect_err","ErrorKind"]

/-- Follow a value to the switches on it, and to the blocks that return it. -/
def switches (p : Program) (place : String) : List Nat × List Nat := Id.run do
  let bs := blocks p
  let mut plain := [place]
  let mut tried : List String := []
  for _ in [0:6] do
    for (_,b) in bs do
      for op in b.ops do
        match op with
        | .assign y v =>
          if !plain.contains y && plain.any (fun x => v == "move " ++ x || v == "copy " ++ x || v == "noretag move " ++ x) then
            plain := y :: plain
        | .call y v =>
          if plain.any (moves v) then
            if has v "::branch" then
              if !tried.contains y then tried := y :: tried
            else if !plain.contains y && through.any (has v) then plain := y :: plain
        | _ => pure ()
  let ends := bs.filterMap fun (pc,b) => if b.ops.any (fun
    | .assign "_0" v => plain.any fun x => v == "move " ++ x || (v.startsWith "(" && moves v x)
    | .call "_0" v => plain.any (moves v) && !has v "::from_residual"
    | _ => false) then some pc else none
  return (·,ends) <| bs.filterMap fun (pc,b) => match b.exit with
    | .switch (.variant x) _ _ => if plain.contains x || tried.contains x then some pc else none
    | .switch (.value x) _ _ => if plain.any (fun y => x == "move " ++ y || x == "copy " ++ y) then some pc else none
    | _ => none

def good : List String := ["Continue","Ok"]
def bad : List String := ["Break","Err"]

/-- The blocks that can follow this one. -/
def later (p : Program) (pc : Nat) : List Nat := Id.run do
  let mut work := [pc]
  let mut seen : List Nat := []
  for _ in [0:8*p.size] do
    match work with
    | [] => return seen
    | x :: rest =>
      work := rest
      if let some (some b) := p[x]? then for (_,y) in b.exit.edges do
        if !seen.contains y then
          seen := y :: seen
          work := y :: work
  return seen

/-- The labels of a function: at its blocks and on its edges. -/
structure Marks (F : Type) where
  at_ : Array (List (Label F))
  edges : List (Nat × String × Label F)

def marks (name : String) (p : Program) (s : Spec F) : IO (Marks F) := do
  let mut at_ : Array (List (Label F)) := Array.replicate p.size []
  let mut edges := []
  let mut skip : List Nat := []
  for site in s.sites do
    let named := (if site.parameter then [] else site.labels.flatMap Label.runs ++ site.supplies).filterMap fun f => s.paths.lookup f
    let after (part : String) := (calls p part).flatMap fun (pc,_) => later p pc
    let found := (calls p site.callee).filter fun (pc,place,text) => ordered text named &&
      site.follows.all (fun x => (after x).contains pc) && site.avoids.all (fun x => !(after x).contains pc) &&
      site.returned.all (· == (place == "_0"))
    for part in site.mentions do
      unless (blocks p).any fun (_,b) => b.ops.any fun op => has (Observe.text op) part do
        throw (IO.userError s!"{name} does not mention {part}")
    unless found.length == site.count do
      throw (IO.userError s!"{name} calls {site.callee} with {named} {found.length} times, expected {site.count}")
    for (pc,place,_) in found do
      at_ := at_.modify pc (· ++ site.labels)
      unless site.onSome.isEmpty do
        for t in (switches p place).1 do edges := site.onSome.map (t,"Some",·) ++ edges
      if place == "_0" then
        skip := pc :: skip
        if site.results.isEmpty && s.kind == .result then at_ := at_.modify pc (· ++ [.unknown])
        for (_,x) in site.results do at_ := at_.modify pc (· ++ [.tail x])
      else for (part,x) in site.results do
        let (tests,ends) := switches p (place ++ part)
        if tests.isEmpty && ends.isEmpty then
          throw (IO.userError s!"{name} never looks at {repr x} from {site.callee}: {place ++ part}")
        for pc in ends do
          skip := pc :: skip
          at_ := at_.modify pc (· ++ [.tail x])
        for t in tests do
          let arms := match p[t]? with | some (some b) => b.exit.edges.map (fun (e : Choice × Nat) => Observe.label e.1) | _ => []
          -- A test for one case only.
          if arms.contains "*" && !site.partial_.contains part then
            edges := (t,"*",.sees x (arms.any bad.contains)) :: edges
          -- Where a function returns two results, both have to be good.
          edges := (if site.partial_.contains part then [] else good.map (t,·,.sees x true)) ++
            bad.map (t,·,.sees x false) ++ edges
  for (pc,b) in blocks p do
    unless skip.contains pc || s.kind != .result do
      for op in b.ops do
        match op with
        | .assign "_0" v =>
          if has v "Result::Ok" then at_ := at_.modify pc (· ++ s.closing ++ [.ok])
          else if has v "Result::Err" then at_ := at_.modify pc (· ++ [.err])
          else if s.closing.isEmpty then at_ := at_.modify pc (· ++ [.unknown])
          else throw (IO.userError s!"{name} returns {v}")
        | .call "_0" v =>
          if has v "::from_residual" then at_ := at_.modify pc (· ++ [.err])
          else
            -- An error that the function has just made, perhaps with another kind.
            let made := (blocks p).any fun (_,b) => b.ops.any fun
              | .assign y w => has w "Result::Err {" && moves v y
              | _ => false
            at_ := at_.modify pc (· ++ [if made then .err else .unknown])
        | _ => pure ()
    match b.exit with
    | .switch _ cases _ =>
      for (part,x) in s.arms do
        for (label,_) in cases do
          if label.endsWith part then edges := (pc,Observe.label (.arm label),x) :: edges
    | _ => pure ()
  for (source,key) in s.tests do
    let places := (blocks p).flatMap fun (_,b) => b.ops.filterMap fun
      | .assign y v => if has v source then some y else none
      | _ => none
    let found := (places.flatMap fun y => (switches p y).1).eraseDups
    if found.isEmpty then throw (IO.userError s!"{name} never tests {source}")
    for pc in found do edges := (pc,"true",.fact key "true") :: (pc,"false",.fact key "false") :: edges
  if s.kind != .result then
    for (_,place,_) in calls p "}::is_ok<" do
      for pc in (switches p place).1 do edges := (pc,"false",.failed) :: edges
  for (part,x) in s.assigns do
    let found := (blocks p).filter fun (_,b) => b.ops.any fun | .assign _ v => has v part | _ => false
    if found.isEmpty then throw (IO.userError s!"{name} never makes {part}")
    for (pc,_) in found do at_ := at_.modify pc (· ++ [x])
  for (part,key) in s.guards do
    for (pc,_) in calls p part do
      -- Walk back to the first test of a captured value.
      let mut work := [pc]
      let mut seen := [pc]
      let mut found := false
      for _ in [0:p.size] do
        match work with
        | [] => pure ()
        | x :: rest =>
          work := rest
          for (y,b) in blocks p do
            if b.exit.edges.any (·.2 == x) && !seen.contains y then
              seen := y :: seen
              let captured := match b.exit with
                | .switch (.value v) _ _ => b.ops.any fun
                  | .assign z w => w.startsWith "copy (*_1._" && v == "move " ++ z
                  | _ => false
                | _ => false
              if captured then
                found := true
                edges := (y,"true",.fact key "true") :: (y,"false",.fact key "false") :: edges
              else work := y :: work
      unless found do throw (IO.userError s!"{name}: no test guards {part}")
  return ⟨at_,edges⟩

/-! ## All paths

A label stands in a path as its number in a list, so that paths compare fast. -/

/-- The view of one route. Tests that the route has decided go one way, and a
path that leaves the covered links ends there. -/
def Marks.view (m : Marks F) (labels : Array (Label F)) (size : Nat) (s : Spec F) (route : List (String × String)) : View Nat :=
  let code (l : Label F) : Nat := (labels.idxOf? l).getD labels.size
  let at_ := m.at_.map (·.map code)
  let edges := m.edges.foldl (init := Array.replicate size []) fun a (pc,arm,x) => a.modify pc (· ++ [(arm,x,code x)])
  { entry := s.entry
    stop pc := s.stop.contains pc || (m.at_.getD pc []).any (·.leaves)
    iteration := s.iteration
    emit pc _ := at_.getD pc []
    onEdge pc c :=
      match edges.getD pc [] with
      | [] => some []
      | rows =>
        let key := Observe.label c
        let here := rows.filter (·.1 == key)
        if here.any fun | (_,.fact k v,_) => ((route.lookup k).getD v) != v | (_,x,_) => x.leaves then none
        else some (here.map (·.2.2)) }

def Marks.labels (m : Marks F) : Array (Label F) :=
  (m.at_.toList.flatten ++ m.edges.map (·.2.2)).eraseDups.toArray

section Paths
variable {E : Type} [DecidableEq E]

/-- The words that reach each block, and those with which the function returns. -/
structure Seen (E : Type) where
  at_ : Array (List (List E))
  done : List (List E)

def Seen.has (s : Seen E) : State E → Bool
  | (some pc,w) => (s.at_.getD pc []).contains w
  | (none,w) => s.done.contains w

def Seen.closed (s : Seen E) (p : Program) (v : View E) : Bool :=
  s.has (start v) && (List.range s.at_.size).all fun pc => (s.at_.getD pc []).all fun w =>
    (next p v (some pc,w)).all s.has

/-- A closed set has every path, however it was found. -/
theorem Seen.complete {s : Seen E} {p : Program} {v : View E} (h : s.closed p v = true) {w : List E}
    (run : Returns p v w) : w ∈ s.done := by
  simp only [Seen.closed,Bool.and_eq_true,List.all_eq_true,List.mem_range] at h
  have every : ∀ x, Reach p v x → s.has x = true := by
    intro x reach
    induction reach with
    | initial => exact h.1
    | @step x y _ edge ih =>
      obtain ⟨_ | pc,w⟩ := x
      · simp [next] at edge
      · have mem : w ∈ s.at_.getD pc [] := by simpa [Seen.has] using ih
        by_cases lt : pc < s.at_.size
        · exact h.2 pc lt w mem y edge
        · simp [Array.getD,lt] at mem
  simpa [Seen.has] using every _ run

partial def explore (p : Program) (v : View E) (s : Seen E) : List (State E) → Seen E
  | [] => s
  | x :: rest =>
    if s.has x then explore p v s rest else
    match x with
    | (some pc,w) => explore p v { s with at_ := s.at_.modify pc (w :: ·) } (next p v x ++ rest)
    | (none,w) => explore p v { s with done := w :: s.done } rest
end Paths

/-- All paths of a function on one route. -/
def Marks.paths (m : Marks F) (name : String) (p : Program) (s : Spec F) (route : List (String × String)) :
    IO (List (List (Label F))) := do
  let labels := m.labels
  let v := m.view labels p.size s route
  let seen := explore p v ⟨Array.replicate p.size [],[]⟩ [start v]
  unless seen.closed p v do throw (IO.userError s!"{name}: the search is not closed")
  return seen.done.map (·.filterMap (labels[·]?))

/-! ## From labels to words -/

def Event.sees (x : Call ⊕ F) (r : Bool) : Event Call F → Option (Event Call F)
  | .call c none => if x = .inl c then some (.call c (some r)) else none
  | .enter f none => if x = .inr f then some (.enter f (some r)) else none
  | .fork f a g b =>
    if x = .inr f ∧ a = none then some (.fork f (some r) g b)
    else if x = .inr g ∧ b = none then some (.fork f a g (some r)) else none
  | _ => none

/-- The result that an event has for this call. -/
def Event.result (x : Call ⊕ F) : Event Call F → Option (Option Bool)
  | .call c r => if x = .inl c then some r else none
  | .enter f r | .loop f r => if x = .inr f then some r else none
  | .fork f a g b => if x = .inr f then some a else if x = .inr g then some b else none
  | .foreign => none

/-- Record a result at the last event that it belongs to. The answer is none
if the path has already seen the opposite. -/
def attach (x : Call ⊕ F) (r : Bool) : List (Event Call F) → Option (List (Event Call F))
  | [] => some []
  | e :: es => match Event.result x e with
    | none => (attach x r es).map (e :: ·)
    | some none => some ((Event.sees x r e).getD e :: es)
    | some (some q) => if q == r then some (e :: es) else none

/-- Every way in which the calls that nobody looks at can end. -/
def Event.outcomes : Event Call F → List (Event Call F)
  | .call c none => [.call c (some true),.call c (some false)]
  | .enter f none => [.enter f (some true),.enter f (some false)]
  | .loop f none => [.loop f (some true),.loop f (some false)]
  | .fork f a g b =>
    let each : Option Bool → List (Option Bool) := fun | none => [some true,some false] | r => [r]
    (each a).flatMap fun a => (each b).map fun b => .fork f a g b
  | e => [e]

def outcomes : List (Event Call F) → List (List (Event Call F))
  | [] => [[]]
  | e :: es => (Event.outcomes e).flatMap fun e => (outcomes es).map (e :: ·)

/-- Read a path. The events are in reverse. -/
def read (kind : Kind) : List (Event Call F) → Option Bool → List (Label F) → List (Word Call F)
  | es, r, [] => match kind with
    | .plain => [⟨es.reverse,true⟩]
    | .bundle foreign => (outcomes es).flatMap fun es =>
      if es.all Event.good then (if r == some false then [] else [⟨es.reverse,true⟩]) ++ (if foreign then [⟨(Event.foreign :: es).reverse,false⟩] else [])
      else [⟨es.reverse,false⟩]
    | .result => match r with
      | none => []
      | some true => [⟨es.reverse,true⟩]
      | some false => if es.any Event.bad then [⟨es.reverse,false⟩] else [⟨(Event.foreign :: es).reverse,false⟩]
  | es, r, .event e :: ls => read kind (e :: es) r ls
  | es, r, .sees x v :: ls => match attach x v es with
    | some es => read kind es r ls
    | none => []
  | es, r, .fact _ _ :: ls | es, r, .leave _ :: ls => read kind es r ls
  | es, _, .tail x :: ls => [true,false].flatMap fun v => match attach x v es with
    | some es => read kind es (some v) ls
    | none => []
  | es, _, .unknown :: ls => read kind es (some true) ls ++ read kind (.foreign :: es) (some false) ls
  | es, _, .failed :: ls => read kind es (some false) ls
  | es, _, .ok :: ls => read kind es (some true) ls
  | es, _, .err :: ls => read kind es (some false) ls

/-- A path takes the same way at each test of one condition. -/
def consistent (w : List (Label F)) : Bool := w.all fun
  | .fact k v => w.all fun | .fact k' v' => k != k' || v == v' | _ => true
  | _ => true

def left (w : List (Label F)) : List String := w.filterMap fun | .leave s => some s | _ => none

def returns : Label F → Bool | .ok | .err | .unknown | .tail _ => true | _ => false

/-- The words of a function on one route, and the reasons to leave it. A path
without an error has to state the facts in the last list. -/
def words (name : String) (p : Program) (s : Spec F) (route : List (String × String) := [])
    (must : List (String × String × String) := []) : IO (List (Word Call F) × List String) := do
  let m ← marks name p s
  let all := (← m.paths name p s route).filter fun w => consistent (route.map (fun (k,v) => .fact k v) ++ w)
  let paths := all.filter fun w => (left w).isEmpty
  for w in paths do
    if s.kind == .result && s.stop.isEmpty && !s.iteration && !w.any returns then
      throw (IO.userError s!"{name}: a path without a result: {repr w}")
  let found := paths.flatMap fun w => (read s.kind [] none w).filter fun x =>
    !x.ok || must.all fun (k,v,_) => w.contains (.fact k v)
  -- Paths that never state a fact belong to no route.
  let lost := must.filterMap fun (k,_,reason) => if reason != "" && paths.any fun w =>
    !w.any (fun | .fact q _ => q == k | _ => false) && (read s.kind [] none w).any (·.ok) then some reason else none
  return (found.eraseDups,(all.flatMap left ++ left (m.edges.map (·.2.2)) ++ lost).eraseDups)

/-- The words of a function with one loop, which contains the call, and those of one round of it. -/
def looped (name : String) (p : Program) (s : Spec F) (head : String) :
    IO (List (List (Label F)) × List (List (Label F)) × List (List (Label F)) × List (List (Label F)) × List String) := do
  let m ← marks name p s
  let [(pc,_)] := calls p head | throw (IO.userError s!"{name} has no single {head}")
  unless (m.at_.getD pc []).isEmpty do throw (IO.userError s!"{name} has a label at {head}")
  let run (s : Spec F) : IO (List (List (Label F))) := return (← m.paths name p s []).filter consistent
  let first ← run { s with stop := [pc] }
  let round ← run { s with entry := pc, iteration := true }
  let leaves := ((first ++ round).flatMap left ++ left (m.edges.map (·.2.2))).eraseDups
  let first := first.filter fun w => (left w).isEmpty
  let round := round.filter fun w => (left w).isEmpty
  return (first.filter (!·.any returns),first.filter (·.any returns),round.filter (!·.any returns),round.filter (·.any returns),leaves)

/-- Put the parts of such a function together. The loop itself is one event. -/
def loopWords (s : Spec F) (body : F) (parts : List (List (Label F)) × List (List (Label F)) × List (List (Label F)) ×
    List (List (Label F)) × List String) : List (Word Call F) × List (Word Call F) :=
  let (before,early,round,exits,_) := parts
  let whole := early ++ before.flatMap fun a => exits.map fun b => a ++ .event (.loop body (some true)) :: b
  ((whole.flatMap (read s.kind [] none)).eraseDups,(round.flatMap (read .plain [] none)).eraseDups)

end DriverGraph
