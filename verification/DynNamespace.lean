import DynNamespaceLookup

/-! A serial history of loader operations and PLT demands. A failed
admission leaves the old namespace intact. Generations distinguish stale
requests even when the same SONAME returns at the same address. -/
namespace Relr.Dynamic.Namespace

structure Flags where
  publish : Bool := false
  now : Bool := false
  noLoad : Bool := false
  noDelete : Bool := false

inductive Op where
  | startup (key : NameBytes) (now : Bool)
  | load (key : NameBytes) (flags : Flags)
  | release (key : NameBytes) (generation : Nat)
  | invoke (key : NameBytes) (generation site : Nat)
  | lookup (query : Lookup.Query)

inductive Event where
  | started
  | opened
  | failed (reason : String)
  | closed
  | called (pending : Bool) (target : Option Nat)
  | looked (path : Names) (target : Option Symbol)
  deriving Repr, DecidableEq

variable {c : Catalog}

def promote (old more : Names) := old ++ more.filter (!old.contains ·)

def State.fresh (st : State c) (g : Group c) :=
  g.order.filter (!st.keys.contains ·)

/-- In a secondary namespace glibc adds the first live mapping's
search list when creating a link map. Later changes to the head do
not retroactively give old callers a new list. -/
def State.opening (st : State c) (g : Group c) :=
  if c.id = 0 then [g] else
  match st.frames with
  | [] => [g]
  | first::_ => [first.own,g]

/-- A failed load discards all tentative unique bindings. The
registration order follows dependency relocation, before constructors. -/
def State.newTargets (st : State c) (g : Group c) (now : Bool) :=
  let symbols := c.symbols (searchOrder st.globals (st.opening g))
  if !symbols.any (·.unique) then [] else
  (c.objects (st.fresh g)).reverse.flatMap (Unique.targets (c.config.policy now) symbols)

def State.register (st : State c) (g : Group c) (now : Bool) :=
  Unique.extend st.unique (st.newTargets g now)

def State.prepare (st : State c) (g : Group c) (now : Bool) (key : NameBytes) :
    Except String (Frame c) := do
  let ⟨home,_⟩ ← group c key
  Frame.start home g (st.serial+1) st.globals (st.opening g) now (st.register g now)

def State.reused (st : State c) (g : Group c) :=
  if st.frames.any (fun f => f.key == g.key && f.shares g.key) then st.frames
  else st.frames.map (·.attach g)

/-- A dependency can be permanent even when the handle that brought
it into the namespace is ordinary. -/
def fileRoots (added : List (Frame c)) :=
  (added.filter fun f => f.obj.dir.noDelete).map Frame.key

/-- Promotion of an existing direct handle publishes the list that
the handle already has, including one acquired on a previous close. -/
def State.exposed (st : State c) (g : Group c) :=
  {g with direct := (st.get g.key).any Frame.reduced}

def State.add (st : State c) (g : Group c) (flags : Flags) (boot : Bool)
    (added : List (Frame c)) : State c :=
  let unique := st.register g flags.now
  {serial := st.serial+1
   startup := if boot then some g.key else st.startup
   unique
   globals := if flags.publish then promote st.globals (st.exposed g).search else st.globals
   handles := if boot then st.handles else g.key::st.handles
   permanent := promote
     (if boot || flags.noDelete then promote st.permanent [g.key] else st.permanent)
     ((fileRoots added ++ unique.map Symbol.owner).eraseDups)
   frames := st.reused g ++ added}

/-- Check the role of each new mapping, before relocating any of
them. A PIE may be the startup root, including one with a SONAME. -/
def State.admits (st : State c) (g : Group c) (boot : Bool) :=
  (c.objects (st.fresh g)).all fun o =>
    !o.dir.pie || (boot && o.node.soname == g.key)

/-- NOOPEN is checked on first mapping via dlopen, even for indirect
dependencies. Startup and reuse of an existing mapping are allowed. -/
def State.openable (st : State c) (g : Group c) (boot : Bool) :=
  boot || (c.objects (st.fresh g)).all fun o => !o.dir.noOpen

def State.load (st : State c) (key : NameBytes) (flags : Flags) (boot := false) :
    Except String (State c) := do
  if flags.noLoad && !st.keys.contains key then throw "not resident"
  let ⟨g,_⟩ ← group c key
  if !st.admits g boot then throw "cannot dynamically load position-independent executable"
  if !st.openable g boot then throw "shared object cannot be dlopen()ed"
  let added ← (st.fresh g).mapM (st.prepare g flags.now)
  return st.add g flags boot added

def State.check (st : State c) (key : NameBytes) (generation : Nat) : Except String (Frame c) := do
  let some f := st.get key | throw "object is not resident"
  if f.generation != generation then throw "stale mapping generation"
  return f

def State.dropHandle (st : State c) (key : NameBytes) : State c :=
  {st with handles := st.handles.erase key}

def State.sweep (st : State c) (alive : Names) : State c :=
  {st with
    globals := st.globals.filter alive.contains
    frames := (st.frames.filter (fun f => alive.contains f.key)).map (·.trim alive)}

def State.release (st : State c) (key : NameBytes) (generation : Nat) : Except String (State c) := do
  let _ ← st.check key generation
  if !st.handles.contains key then throw "no direct handle"
  let rest := st.dropHandle key
  let alive ← discover rest.root rest.nodes
  return rest.sweep alive

def State.update (st : State c) (f : Frame c) : State c :=
  {st with frames := st.frames.map fun old => if old.key = f.key then f else old}

def State.invoke (st : State c) (key : NameBytes) (generation site : Nat) :
    Except String (Event × State c) := do
  let f ← st.check key generation
  let ⟨s,jump⟩ ← request f site
  return (.called (f.image.slots.pending site) (f.dispatch st.globals site s).1,
    st.update (f.invoke st.globals site s jump))

def bootFlags (now : Bool) : Flags := {publish := true,now := now}

def advance (st : State c) : Op → Except String (Event × State c)
  | .startup k now => do
    if st.serial != 0 then throw "already started"
    return (.started,← st.load k (bootFlags now) true)
  | .load k flags =>
    match st.load k flags with
    | .error e => .ok (.failed e,st)
    | .ok next => .ok (.opened,next)
  | .release k gen => do return (.closed,← st.release k gen)
  | .invoke k gen site => st.invoke k gen site
  | .lookup q => do
    let f ← st.check q.key q.generation
    if !Lookup.allowed st q then throw "invalid lookup name, version or direct handle"
    let target := Lookup.answer st f q
    return (.looked (Lookup.path st f q.mode) target,Lookup.commit st q target)

def step (st : State c) (op : Op) : Except String (Event × State c) := do
  let result ← advance st op
  let _ ← validate result.2
  return result

abbrev Log (c : Catalog) := List (Event × State c)

def run (st : State c) : List Op → Except String (Log c)
  | [] => .ok []
  | op::ops => do
    let r ← step st op
    return r::(← run r.2 ops)

end Relr.Dynamic.Namespace
