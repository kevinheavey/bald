import LinkReferenceDynamicLayout

/-! Parse the type spelling shared by Itanium class descriptors and
their name objects. Preserve the encoded spelling as the lookup key.
Substitutions refer to earlier prefixes, template heads or types. -/
namespace LinkReference.Dynamic.Cxx

def errors := ["11logic_error","13runtime_error","12out_of_range","12length_error","12domain_error",
  "16invalid_argument","11range_error","15underflow_error","14overflow_error"]

/-- libstdc++ exports each fundamental type, its pointer and its
pointer to const at the same ABI version. The latter two contain
a qualifier word and a pointee pointer after the type_info header. -/
def builtins : List (Name × Name × Nat) :=
  let versions := [
    ("CXXABI_1.3","abcdefhijlmstvwxy".toList.map String.singleton),
    ("CXXABI_1.3.3",["Ds","Di"]),
    ("CXXABI_1.3.4",["Df","Dd","De"]),
    ("CXXABI_1.3.5",["Dn","n","o"]),
    ("CXXABI_1.3.12",["Du"]),
    ("CXXABI_FLOAT128",["g"])]
  versions.flatMap fun (version,codes) => codes.flatMap fun code =>
    ["","P","PK"].map fun ptr =>
      (ascii ("_ZTI" ++ ptr ++ code),ascii version,if ptr.isEmpty then 16 else 32)

def classes := (["9exception","9bad_alloc","13bad_exception","8bad_cast","10bad_typeid"] ++
  errors).map fun s => ascii ("_ZTISt" ++ s)

def typeNames := builtins.map Prod.fst ++ classes

def imported (name : Name) := typeNames.contains name

end LinkReference.Dynamic.Cxx

namespace LinkReference.Dynamic.RuntimeCompare

/-- COPY reserves the complete runtime object. In addition to the
fundamental types, std::exception has a header and the other supported
standard exceptions have one extra base pointer. -/
def typeSize (name : Name) :=
  ((Cxx.builtins.lookup name).map Prod.snd).getD (if name == ascii "_ZTISt9exception" then 16 else 24)

end LinkReference.Dynamic.RuntimeCompare

namespace LinkReference.Dynamic.Rtti
namespace Mangled

def digit (c : Nat) : Bool := 48 ≤ c && c ≤ 57

/-- Do not construct an unbounded natural from an input field. -/
def number (ds : Name) (base limit : Nat) : Option Nat := do
  guard (!ds.isEmpty && (ds.length == 1 || ds.head? != some 48))
  let mut n := 0
  for d in ds do
    let k := if digit d then d-48 else d-65+10
    guard ((digit d || (65 ≤ d && d ≤ 90)) && k < base)
    n := n*base+k
    guard (n ≤ limit)
  return n

def component (bs : Name) : Option (Name × Name) := do
  let ds := bs.takeWhile digit
  let rest := bs.drop ds.length
  let count ← number ds 10 rest.length
  guard (count != 0 && (rest.take count).all fun c =>
    digit c || (65 ≤ c && c ≤ 90) || c == 95 || (97 ≤ c && c ≤ 122))
  return (rest.take count,rest.drop count)

/-- Integer template arguments use L, a scalar type, an optional n,
the magnitude, and E. Restrict the value to the x86-64 type. -/
def literal (bs : Name) : Option (Name × Name) := do
  let kind::xs := bs | none
  let width ← [(1,"b"), (8,"cah"), (16,"st"), (32,"wij"), (64,"lmxy"), (128,"no")].findSome?
    fun (n,types) => if (ascii types).contains kind then some n else none
  let signed := (ascii "casiwlxn").contains kind
  let negative := xs.head? == some 110
  let digits := if negative then xs.tail else xs
  let ds := digits.takeWhile digit
  let 69::rest := digits.drop ds.length | none
  let limit := if signed then 2^(width-1) else 2^width
  let n ← number ds 10 (if negative then limit else limit-1)
  guard (!negative || (signed && n != 0))
  return (bs.take (bs.length-rest.length),rest)

inductive Kind where
  | prefixName | template | derived
  deriving BEq

/-- Children are indices. Reusing a type as several arguments never
requires copying or expanding its whole substitution tree. -/
inductive Term where
  | source (parent : Option Nat) (label : Name)
  | standard (code : Nat)
  | scalar (code : Nat)
  | integral (literal : Name)
  | qualified (code child : Nat)
  | specialization (head : Nat) (args : List Nat)
  deriving DecidableEq

structure Cursor where
  rest : Name
  seen : Array (Kind × Nat) := #[]
  terms : Array Term := #[]
  last : Nat := 0

/-- Keep the ABI's slot numbers separate from the table shared
between different encodings of the same type. -/
def Cursor.add (s : Cursor) (term : Term) (slot : Option Kind := none) : Cursor :=
  let i := s.terms.findIdx (fun x => decide (x = term))
  let terms := if i < s.terms.size then s.terms else s.terms.push term
  let seen := match slot with
    | some k => s.seen.push (k,i)
    | none => s.seen
  {s with terms,seen,last := i}

/-- S_ is slot zero. S0_ starts the subsequent base-36 slots. -/
def numbered (s : Cursor) (xs : Name) : Option (Kind × Cursor) := do
  let ds := xs.takeWhile (· != 95)
  let 95::rest := xs.drop ds.length | none
  let index ← if ds.isEmpty then pure 0 else (·+1) <$> number ds 36 s.seen.size
  let (kind,last) ← s.seen[index]?
  return (kind,{s with rest,last})

/-- Standard abbreviations do not allocate a new slot. -/
def substitution (s : Cursor) : Option (Kind × Cursor) := do
  let 83::xs := s.rest | none
  if let c::more := xs then
    let t := {s with rest := more}
    if (ascii "ab").contains c then return (.template,t.add (.standard c))
    if (ascii "siod").contains c then return (.prefixName,t.add (.standard c))
  numbered s xs

inductive Rule where
  | name
  | nested (parent : Option Nat)
  | part (parent : Option Nat)
  | arguments (head : Nat) (args : List Nat)
  | type

/-- The first argument and each nested component are mandatory.
Only a template head can introduce another argument list through
a substitution. Installing a completed type after its arguments
preserves the numbering used by GCC and Clang. -/
def parse : Nat → Rule → Cursor → Option Cursor
  | 0, _, _ => none
  | fuel+1, rule, s => do
    match rule with
    | .name =>
      match s.rest with
      | 78::83::116::xs => -- NSt
        let t := s.add (.standard 116)
        parse fuel (.nested (some t.last)) {t with rest := xs}
      | 78::83::xs => do
        let (kind,t) ← substitution {s with rest := 83::xs}
        match kind with
        | .derived => none
        | .prefixName => parse fuel (.nested (some t.last)) t
        | .template =>
          let 73::rest := t.rest | none
          let u ← parse fuel (.arguments t.last []) {t with rest}
          match u.rest with
          | 69::more => return {u with rest := more}
          | _ => parse fuel (.nested (some u.last)) u
      | 78::xs => parse fuel (.nested none) {s with rest := xs} -- N
      | 83::116::xs => -- St
        let t := s.add (.standard 116)
        parse fuel (.part (some t.last)) {t with rest := xs}
      | _ => parse fuel (.part none) s
    | .nested parent =>
      let t ← parse fuel (.part parent) s
      match t.rest with
      | 69::xs => return {t with rest := xs}
      | _ => parse fuel (.nested (some t.last)) t
    | .part parent =>
      let (label,rest) ← component s.rest
      let term := Term.source parent label
      match rest with
      | 73::xs => -- I
        let t := s.add term (some .template)
        parse fuel (.arguments t.last []) {t with rest := xs}
      | _ => return {s with rest}.add term (some .prefixName)
    | .arguments head args =>
      let t ← match s.rest with
        | 76::xs => do -- L
          let (word,rest) ← literal xs
          pure ({s with rest}.add (.integral word))
        | _ => parse fuel .type s
      let args := t.last::args
      match t.rest with
      | 69::xs => return {t with rest := xs}.add (.specialization head args.reverse) (some .prefixName)
      | _ => parse fuel (.arguments head args) t
    | .type =>
      let c::xs := s.rest | none
      if (ascii "vwbcahstijlmxynofdegz").contains c then
        return {s with rest := xs}.add (.scalar c)
      if (ascii "PROKVr").contains c then
        let t ← parse fuel .type {s with rest := xs}
        return t.add (.qualified c t.last) (some .derived)
      if c == 83 && xs.head? != some 116 then
        let (k,t) ← substitution s
        if k != .template then return t
        let 73::rest := t.rest | none
        parse fuel (.arguments t.last []) {t with rest}
      else parse fuel .name s

def full (r : Rule) (s : Cursor) : Option Cursor := do
  let t ← parse (4*s.rest.length+1) r s
  guard (t.rest.isEmpty && t.last < t.terms.size)
  return t

/-- In a construction vtable the base may reuse parts of the owner.
Parse the standalone descriptor with fresh slots, then require the
actual tail to pick exactly that node using the owner's slots. -/
def constructionBase (owner base tail : Name) : Bool :=
  let check : Option Bool := do
    let root ← full .name {rest := owner}
    let expected ← full .name {rest := base, terms := root.terms}
    let actual ← full .type {root with rest := tail, terms := expected.terms}
    return decide (actual.last = expected.last ∧ actual.terms = expected.terms)
  check == some true

end Mangled

def user (name : Name) : Bool :=
  let bs := name.drop 4
  (ascii "_ZTI").isPrefixOf name && bs.all (· != 0) &&
    (!Cxx.imported name && (Mangled.full .name {rest := bs}).isSome)

end LinkReference.Dynamic.Rtti
