import LinkStaticVersion

/-! Decide which spellings of a versioned symbol share one binding.
GNU ld follows the order of the definitions. LLD always joins `answer`
to `answer@@V` and keeps `answer@V` apart. -/
namespace LinkReference.StaticVersion
open LinkObjects Relr.Elf Relr.Elf.Objects

inductive Strength where
  | weak | strong | tentative
  deriving DecidableEq

/-- A definition in extraction order, with its physical input. -/
structure Row where
  file : Nat
  name : Name
  strength : Strength
  deriving DecidableEq

/-- An unversioned or explicitly versioned name before the link ends.
A joined name refers to the default definition. -/
inductive Slot where
  | vacant | joined
  | own (strong : Bool)
  deriving DecidableEq

def Slot.define (strong : Bool) : Slot → Slot
  | .vacant => .own strong
  | .joined => .joined
  | .own old => .own (old || strong)

/-- A strong default replaces a weak definition of its other names.
Two strong definitions also join, so that ordinary resolution reports
the duplicate. A weak default leaves an existing definition in place. -/
def Slot.default (strong : Bool) : Slot → Slot
  | .own old => if strong then .joined else .own old
  | _ => .joined

structure Names where
  base : Slot := .vacant
  exact : Slot := .vacant
  seen : Bool := false
  deriving DecidableEq

def Names.step (v : Default) (s : Names) (r : Row) : Names :=
  let strong := r.strength != .weak
  if r.name == v.full then
    -- The first default folds into an earlier strong definition of
    -- its explicit version, even when the default itself is weak.
    let exact := if !s.seen && s.exact == .own true then .joined else s.exact.default strong
    ⟨s.base.default strong,exact,true⟩
  else if r.name == v.base then {s with base := s.base.define strong}
  else if r.name == v.exact then {s with exact := s.exact.define strong}
  else s

def names (v : Default) (rs : List Row) : Names := rs.foldl (Names.step v) {}

def joined (v : Default) (s : Names) : List Alias :=
  (if s.base == .joined then [⟨v.base,v⟩] else []) ++
    if s.exact == .joined then [⟨v.exact,v⟩] else []

def gnuAliases (vs : List Default) (rs : List Row) := vs.flatMap fun v => joined v (names v rs)
def lldAliases (vs : List Default) : List Alias := vs.map fun v => ⟨v.base,v⟩

/-- Join every spelling, regardless of the input order. -/
def sharedAliases (vs : List Default) : List Alias := vs.flatMap fun v => [⟨v.base,v⟩,⟨v.exact,v⟩]

/-- The definition reached by a name under one set of aliases. Ordinary
resolution separately rejects a second strong definition. -/
def reached (as : List Alias) (rs : List Row) (n : Name) : Option Row :=
  let xs := rs.filter fun r => canonical as r.name == canonical as n
  xs.find? (·.strength == .strong) <|> xs.find? (·.strength == .tentative) <|> xs.head?

def Default.spells (v : Default) (n : Name) := n == v.base || n == v.exact || n == v.full

/-- Tentative definitions and several spellings in one input follow
further GNU rules. Reject them before relying on the ordered search. -/
def ordered (v : Default) (rs : List Row) : Bool :=
  let xs := rs.filter fun r => v.spells r.name
  (xs.map (·.file)).Nodup &&
    !(xs.any (·.strength == .tentative) && xs.any fun r => r.name == v.full && r.strength == .weak)

/-- LLD has no definition for an explicit version supplied only by a
default. Such a request must reach the same definition with every
spelling joined. Any other request must agree in both linkers. -/
def agrees (vs : List Default) (rs : List Row) (n : Name) : Bool :=
  let gnu := reached (gnuAliases vs rs) rs n
  let lld := reached (lldAliases vs) rs n
  !(vs.any fun v => v.spells n) ||
    gnu == if lld.isNone then reached (sharedAliases vs) rs n else lld

def bindings (flavor : Option Flavor) (vs : List Default) (rs : List Row) (requests : List Name) :
    ResultOf (List Alias) := do
  if flavor == some .lld then return lldAliases vs
  need (vs.all fun v => ordered v rs) "unsupported mixture of versioned definitions"
  need (flavor == some .gnu || requests.all (agrees vs rs))
    "ambiguous versioned symbol, GNU ld and LLD differ (use --flavor)"
  return gnuAliases vs rs

private def example_ : Default := ⟨[97],[86]⟩
private def row (file : Nat) (name : Name) (strength : Strength) : Row := ⟨file,name,strength⟩

/-- A strong plain definition and a weak default stay apart in one order
and share a binding in the other. -/
example : gnuAliases [example_] [row 0 example_.base .strong,row 1 example_.full .weak] =
    [⟨example_.exact,example_⟩] := by decide +kernel
example : gnuAliases [example_] [row 0 example_.full .weak,row 1 example_.base .strong] =
    [⟨example_.base,example_⟩,⟨example_.exact,example_⟩] := by decide +kernel

end LinkReference.StaticVersion
