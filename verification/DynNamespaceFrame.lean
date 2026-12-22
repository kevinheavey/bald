import DynNamespaceUnique

/-! A frame lasts for one mapping generation. Opening another group can
append a local search list to a shared dependency. When a group vanishes,
a dependency that survives can acquire its own search list in its place.
Neither operation runs the object's relocations again. -/
namespace Relr.Dynamic.Namespace
open Elf Store

structure Frame (c : Catalog) where
  home : Group c
  origin : Group c
  generation : Nat
  locals : List (Group c)
  initial : Names
  now : Bool
  admitted : Lazy.acceptable (c.config.policy now) [] (c.objects initial) home.root
  unique : Unique.Table
  redirected : Unique.Agrees (c.config.policy now) unique (c.symbols initial) home.root
  image : Binding
  calls : List Call
  lookups : Names
  trace : Trace (c.config.policy now) c.config.bindNot home.root (Unique.scope unique (c.symbols initial)) calls image

variable {c : Catalog}

def Frame.symbols (f : Frame c) := Unique.scope f.unique (c.symbols f.initial)

def Frame.key (f : Frame c) := f.home.key
def Frame.obj (f : Frame c) := f.home.root
def Frame.policy (f : Frame c) := c.config.policy f.now
def Frame.node (f : Frame c) : Node := ⟨f.key,f.obj.node.needed ++ f.lookups ++ f.image.pins⟩

def Frame.scope (f : Frame c) (globals : Names) :=
  (globals ++ f.locals.flatMap Group.order).eraseDups

def Frame.shares (f : Frame c) (key : NameBytes) :=
  f.locals.any (·.key == key)

def Frame.attach (f : Frame c) (g : Group c) : Frame c :=
  if g.order.contains f.key && !f.shares g.key then {f with locals := f.locals ++ [g]}
  else f

def survivors (alive : Names) (gs : List (Group c)) :=
  gs.filter (fun g => alive.contains g.key)

/-- Replace the first departing list when a remaining object has
never been a direct root. Preserve the order of all surviving lists. -/
def replace (alive : Names) (own : Group c) : List (Group c) → List (Group c)
  | [] => []
  | g::gs =>
    if alive.contains g.key then g :: replace alive own gs
    else own :: survivors alive gs

def Frame.trim (f : Frame c) (alive : Names) : Frame c :=
  {f with locals := if f.shares f.key then survivors alive f.locals else replace alive f.home f.locals}

def Frame.start (home root : Group c) (generation : Nat) (globals : Names) (now : Bool)
    (unique : Unique.Table) :
    Except String (Frame c) := do
  let initial := (globals ++ root.order).eraseDups
  let p := c.config.policy now
  let os := c.objects initial
  if ok : Lazy.acceptable p [] os home.root then
    let syms := Unique.scope unique (scopeOf os)
    if checked : Unique.Agrees p unique (scopeOf os) home.root ∧ Lazy.ready p syms home.root then
      return ⟨home,root,generation,[root],initial,now,ok,unique,checked.1,launch p syms home.root,[],[],.start checked.2⟩
    throw "inconsistent GNU unique binding"
  if !needsMet p.strict [] os home.root then throw "missing provider version"
  if !Lazy.respectsRelro p home.root then throw "lazy slot overlaps GNU_RELRO"
  if !Lazy.resolverHeader p home.root then throw "invalid PLT header"
  throw "unresolved eager symbol or invalid relocation"

def Frame.demand (f : Frame c) (globals : Names) (a : Nat) (s : Symbol) : Call :=
  ⟨c.symbols (f.scope globals),a,s⟩

def Frame.dispatch (f : Frame c) (globals : Names) (a : Nat) (s : Symbol) :=
  Namespace.dispatch f.policy c.config.bindNot f.image (f.demand globals a s)

def Frame.invoke (f : Frame c) (globals : Names) (a : Nat) (s : Symbol)
    (jump : ⟨a,.jump s⟩ ∈ f.obj.rs) : Frame c :=
  {f with
    calls := f.calls ++ [f.demand globals a s]
    image := (f.dispatch globals a s).2, trace := .step f.trace _ jump}

def request (f : Frame c) (a : Nat) : Except String {s : Symbol // ⟨a,.jump s⟩ ∈ f.obj.rs} := do
  match found : (Lazy.jumpSlots f.obj).find? (fun x => x.1 == a) with
  | none => throw "unknown PLT slot"
  | some (site,s) =>
    return ⟨s,by
      have eq := List.find?_some found
      have same : site = a := eq_of_beq eq
      obtain ⟨⟨b,e⟩,member,h⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some found)
      cases e <;> try contradiction
      cases h
      exact same ▸ member⟩

theorem Frame.scope_exact (f : Frame c) (globals : Names) (k : NameBytes) :
    k ∈ f.scope globals ↔ k ∈ globals ∨ ∃ g ∈ f.locals, k ∈ g.order := by
  simp [Frame.scope]

theorem Frame.attached (f : Frame c) (g : Group c) :
    (f.attach g).image = f.image ∧ (f.attach g).generation = f.generation ∧
    (f.attach g).key = f.key ∧ (f.attach g).calls = f.calls ∧
    (f.attach g).locals = if f.key ∈ g.order ∧ f.shares g.key = false
      then f.locals ++ [g] else f.locals := by
  simp [attach]
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem replaced (alive : Names) (own g : Group c) (gs : List (Group c)) :
    g ∈ replace alive own gs ↔ (g ∈ gs ∧ g.key ∈ alive) ∨
      (g = own ∧ ∃ x ∈ gs, x.key ∉ alive) := by
  induction gs with
  | nil => simp [replace]
  | cons x xs ih =>
    by_cases keep : x.key ∈ alive
    · simp [replace,keep,ih]
      by_cases same : g = x
      · subst g; simp [keep]
      simp [same]
    · simp [replace,survivors,keep]
      by_cases same : g = x
      · subst g; simp [keep]
      simp [same,or_comm]

theorem Frame.trimmed (f : Frame c) (alive : Names) (g : Group c) :
    g ∈ (f.trim alive).locals ↔ (g ∈ f.locals ∧ g.key ∈ alive) ∨
      (g = f.home ∧ f.shares f.key = false ∧ ∃ x ∈ f.locals, x.key ∉ alive) := by
  cases h : f.shares f.key <;> simp [trim,h,replaced,survivors]

theorem Frame.protected (f : Frame c) {s : Mapping.Segment} (mem : s ∈ f.obj.dir.ss)
    (relro : s.kind = 0x6474e552) :
    let (a,n) := Lazy.protectedPages f.obj.src.bias s
    read f.image.slots.mem a n = read (launch f.policy f.symbols f.obj).slots.mem a n := by
  have ok := f.admitted
  simp only [Lazy.acceptable,Bool.and_eq_true] at ok
  have live := List.all_eq_true.mp ok.1.1.1.1 _ mem
  simp [relro] at live
  exact f.trace.range live

end Relr.Dynamic.Namespace
