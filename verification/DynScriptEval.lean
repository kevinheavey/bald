import DynScriptPatterns
import DynRegionMemory

namespace Relr.Dynamic.Script
open Place (bound)
open Place.Script

def digits (radix : Nat) (xs : List Char) : Option Nat := do
  guard (!xs.isEmpty)
  let mut n := 0
  for c in xs do
    let d := if c.isDigit then c.toNat-48 else
      if 'a' ≤ c.toLower && c.toLower ≤ 'f' then c.toLower.toNat-87 else 16
    guard (d < radix)
    n := n*radix+d
    guard (n < bound)
  return n

def literal (lld : Bool) (s : String) : Option Nat := do
  let raw := s.toList
  let (xs,m) := match raw.reverse with
    | c::cs =>
      if c.toLower == 'k' then (cs.reverse,1024)
      else if c.toLower == 'm' then (cs.reverse,1024*1024)
      else if c.toLower == 'g' && !lld then (cs.reverse,1024^3)
      else (raw,1)
    | [] => ([],1)
  let n ← match xs with
    | '0'::'x'::ds | '0'::'X'::ds => digits 16 ds
    | '$'::ds => if lld then none else digits 16 ds
    | '0'::_ => digits (if lld then 10 else 8) xs
    | _ => digits 10 xs
  return n*m%bound

structure Section where
  addr : Nat
  load : Nat
  size : Nat
  align : Nat
  deriving Repr, DecidableEq

inductive Base where
  | scalar
  | absolute
  | relative (name : String)
  | forced (name : String)
  deriving Repr, DecidableEq

structure Val where
  n : Nat
  base : Base
  deriving Repr, DecidableEq

/-- Definitions from a completed placement. Ordinary lookup can fall
back to them, but DEFINED still sees only names visible in source order. -/
structure Later where
  symbols : List (String × Nat × Option String) := []
  sections : List (String × Section) := []
  deriving Repr, DecidableEq

/-- The preceding placement in each VMA region supplies an LMA
translation or a named load cursor for following outputs. -/
structure LoadBase where
  addr : Nat
  load : Nat
  bank : Option String
  deriving Repr

structure LoadState where
  bases : List (String × LoadBase) := []
  stored : List (Nat × Nat) := []
  deriving Repr

structure Env where
  lld : Bool
  dot : Nat := 0
  body : Option String := none
  sections : List (String × Section) := []
  symbols : List (String × Nat × Option String) := []
  regions : List (String × Nat × Nat) := []
  headers : Nat := 0
  page : Nat := 4096
  common : Nat := 4096
  /-- Selected object symbols whose values may still depend on placement. -/
  declared : List String := []
  later : Option Later := none
  fieldOf : Option String := none
  banks : List Region.Memory := []
  loads : LoadState := {}
  deriving Repr

/-- Data directives evaluate in absolute coordinates. Retain the
identity of the open section for queries about its final extent. -/
def Env.forData (e : Env) := {e with body := none, fieldOf := e.body}

def Env.findSection (e : Env) (k : String) :=
  (e.sections.lookup k).orElse fun _ => e.later.bind fun l => l.sections.lookup k

def Env.vma (e : Env) (k : String) := ((e.findSection k).map Section.addr).getD 0

def number (e : Env) (x : Nat) : Val :=
  ⟨x,if e.lld || e.body.isNone then .absolute else .scalar⟩

def plain (e : Env) (x : Nat) : Val :=
  ⟨x,if e.lld then .absolute else .scalar⟩

def relative (e : Env) (k : String) (x : Nat) : Val :=
  ⟨if e.lld then x else (x+bound-e.vma k)%bound,.relative k⟩

def dotValue (e : Env) (x : Nat) : Val :=
  match e.body with
  | none => ⟨x,.absolute⟩
  | some k => relative e k x

def absolute (e : Env) (v : Val) : Nat :=
  if e.lld then v.n else match v.base with
  | .relative k => (v.n+e.vma k)%bound
  | _ => v.n

def owner (e : Env) : Base → Option String
  | .relative k => some k
  | .scalar => e.body
  | _ => none

def publish (e : Env) (v : Val) : Nat × Option String :=
  let k := owner e v.base
  (if e.lld then v.n else (v.n+(k.map e.vma).getD 0)%bound,k)

theorem restored (e : Env) (k : String) (x : Nat) (valid : e.vma k < bound)
    (fit : x < bound) : publish e (relative e k x) = (x,some k) := by
  simp [publish,relative,owner]
  cases h : e.lld <;> simp
  unfold bound at *
  omega

theorem body_number (e : Env) (k : String) (h : e.body = some k) (n : Nat) :
    publish e (number e n) =
      if e.lld then (n,none) else ((n+e.vma k)%bound,some k) := by
  cases m : e.lld <;> simp [publish,number,h,owner,m]

def unify (e : Env) (x y : Val) : Val × Val :=
  if x.base == y.base then (x,y)
  else if x.base != .scalar && y.base != .scalar then
    (⟨absolute e x,.absolute⟩,⟨absolute e y,.absolute⟩)
  else if y.base == .scalar then (⟨x.n,.scalar⟩,⟨y.n,x.base⟩)
  else (x,y)

def lldBase (op : Nat) (a b : Base) : Option Base :=
  if [0,7,8,9].contains op then
    match a,b with
    | .relative _,.relative _ => none
    | .relative _,_ => some a
    | _,.relative _ => some b
    | .forced _,_ => some a
    | _,.forced _ => some b
    | _,_ => some .absolute
  else if op == 1 then
    match a,b with
    | .forced _,.forced _ => some .absolute
    | .forced k,_ => some (.relative k)
    | _,.relative _ => some .absolute
    | _,_ => some a
  else some .absolute

def combine (e : Env) (op : Nat) (a b : Val) : Option Val := do
  let n ← Mir.binary e.lld a.n b.n op
  let base ← if e.lld then lldBase op a.base b.base else
    if op ≥ 10 then some .scalar
    else if a.base == b.base then some (number e 0).base else some b.base
  return ⟨n,base⟩

def binary (e : Env) (op : Nat) (left right : Val) : Option Val :=
  if e.lld then combine e op left right
  else let (a,b) := unify e left right; combine e op a b

theorem addition (e : Env) (k : String) (a b : Nat) :
    binary e 0 ⟨a,.relative k⟩ (number e b) =
      if e.lld || e.body.isSome then some ⟨(a+b)%bound,.relative k⟩
      else some ⟨((a+e.vma k)%bound+b)%bound,.absolute⟩ := by
  cases e with
  | mk l _ b _ _ _ _ _ _ _ _ _ _ _ => cases l <;> cases b <;> rfl

theorem subtract (e : Env) (k : String) (a b : Nat) :
    binary e 1 ⟨a,.relative k⟩ ⟨b,.relative k⟩ =
      some (number e ((a+bound-b)%bound)) := by
  cases h : e.lld
  · simp [binary,h,unify,combine,Mir.binary]; rfl
  · have hbase : lldBase 1 (.relative k) (.relative k) = some .absolute := rfl
    simp [binary,h,combine,Mir.binary,hbase,number]

theorem lld_reject (e : Env) (h : e.lld) (k j : String) (a b : Nat) :
    binary e 0 ⟨a,.relative k⟩ ⟨b,.relative j⟩ = none := by
  cases e with
  | mk l _ _ _ _ _ _ _ _ _ _ _ _ _ => cases l <;> first | contradiction | rfl

def atom (e : Env) (s : String) : Option Val := do
  if s == "." then return dotValue e e.dot
  if s == "SIZEOF_HEADERS" then return plain e e.headers
  if let some n := literal e.lld s then return number e n
  let (v,k) ← (e.symbols.lookup s).orElse fun _ => e.later.bind fun l => l.symbols.lookup s
  return match k with
    | some name => relative e name v
    | none => number e v

def read (e : Env) (fn k : String) : Option Val := do
  if fn == "DEFINED" then return plain e ((e.symbols.lookup k).isSome || e.declared.contains k).toNat
  if fn == "LENGTH" then return plain e (← e.regions.lookup k).2
  if fn == "ORIGIN" then return dotValue e (← e.regions.lookup k).1
  if fn == "CONSTANT" then
    match k with
    | "MAXPAGESIZE" => return plain e e.page
    | "COMMONPAGESIZE" => return plain e e.common
    | _ => none
  else
    -- While a body is open, its provisional size is zero. A lazy
    -- evaluator must wait for the final extent even for a self-query.
    if fn == "SIZEOF" && (e.body == some k || e.fieldOf == some k) && e.later.isSome then
      return plain e (← (← e.later).sections.lookup k).size
    let x ← e.findSection k
    match fn with
    | "ADDR" => return ⟨if e.lld then x.addr else 0,.relative k⟩
    | "LOADADDR" => return ⟨x.load,.absolute⟩
    | "SIZEOF" => return plain e x.size
    | "ALIGNOF" => return plain e x.align
    | _ => none

def force (e : Env) (x : Val) : Val :=
  ⟨absolute e x,if e.lld then match x.base with
    | .relative k | .forced k => .forced k
    | _ => .absolute
  else .absolute⟩

theorem forced (e : Env) (v : Val) (h : v.n < bound) :
    publish e (force e v) = (absolute e v,none) := by
  cases v with
  | mk n b =>
    cases l : e.lld <;> cases b <;> simp [publish,owner,force,absolute,l,Nat.mod_eq_of_lt h]

def pair (e : Env) (fn : String) (x y : Val) : Option Val := do
  let (a,b) := if e.lld then (x,y) else unify e x y
  match fn with
  | "ALIGN" =>
    guard (Mir.legal e.lld b.n)
    return ⟨Mir.align a.n b.n,if e.lld then a.base else b.base⟩
  | "MAX" | "MIN" =>
    return ⟨if fn == "MAX" then max a.n b.n else min a.n b.n,if e.lld then .absolute else b.base⟩
  | _ => none

def evaluate (e : Env) : Tree → Option Val
  | .atom s => atom e s
  | .unary op a => do
    let v ← evaluate e a
    if op == "+" then return v
    let n := match op with
      | "-" => (bound-v.n)%bound
      | "~" => bound-1-v.n
      | _ => (v.n == 0).toNat
    return ⟨n,if e.lld then .absolute else v.base⟩
  | .infixOp op a b => do
    let (i,_) ← operator op
    let x ← evaluate e a
    let y ← if e.lld && i == 10 && x.n == 0 then some (number e 0)
            else if e.lld && i == 11 && x.n != 0 then some (number e 1)
            else evaluate e b
    binary e i x y
  | .branch c a b => do
    if (← evaluate e c).n != 0 then evaluate e a else evaluate e b
  | .pair fn a b => do pair e fn (← evaluate e a) (← evaluate e b)
  | .call fn a => do
    if ["DEFINED","CONSTANT","ADDR","LOADADDR","SIZEOF","ALIGNOF","ORIGIN","LENGTH"].contains fn then
      let .atom k := a | none
      let k := unquote k
      if e.lld && fn == "SIZEOF" && (e.findSection k).isNone then return plain e 0
      read e fn k
    else
      let x ← evaluate e a
      match fn with
      | "" => return x
      | "ABSOLUTE" => return force e x
      | "ALIGN" | "BLOCK" =>
        guard ((!e.lld || fn == "ALIGN") && Mir.legal e.lld x.n)
        let v := Mir.align e.dot x.n
        return if e.lld then number e v else dotValue e v
      | "LOG2CEIL" => return plain e (if x.n ≤ 1 then 0 else (x.n-1).log2+1)
      | _ => none

theorem choose (e : Env) (c a b : Tree) (v : Val) (h : evaluate e c = some v) :
    evaluate e (.branch c a b) = evaluate e (if v.n == 0 then b else a) := by
  by_cases t : v.n = 0 <;> simp [evaluate,h,t]

def constant (lld : Bool) : Tree → Bool
  | .atom s => (literal lld s).isSome
  | .unary _ a => constant lld a
  | .infixOp _ a b => constant lld a && constant lld b
  | .call fn a => (fn == "" || fn == "LOG2CEIL") && constant lld a
  | .pair fn a b => (fn == "MIN" || fn == "MAX") && constant lld a && constant lld b
  | .branch c a b => constant lld c && constant lld a && constant lld b

def reduce (lld : Bool) (t : Tree) : Option Tree := do
  if !constant lld t then return t
  match evaluate {lld := lld} t with
  | some v => return .atom (toString v.n)
  | none => if lld then some t else none

def fold (lld : Bool) : Tree → Option Tree
  | .atom s => some (.atom s)
  | .unary op a => do reduce lld (.unary op (← fold lld a))
  | .infixOp op a b => do reduce lld (.infixOp op (← fold lld a) (← fold lld b))
  | .call fn a => do reduce lld (.call fn (← fold lld a))
  | .pair fn a b => do reduce lld (.pair fn (← fold lld a) (← fold lld b))
  | .branch c a b => do reduce lld (.branch (← fold lld c) (← fold lld a) (← fold lld b))

def eval (e : Env) (t : Tree) := (fold e.lld t).bind (evaluate e)

theorem arithmetic_error {t : Tree} (bad : ∀ b, constant b t ∧ evaluate {lld := b} t = none) :
    reduce false t = none ∧ reduce true t = some t := by
  simp [reduce,(bad false).1,(bad true).1,(bad false).2,(bad true).2]

def compute (e : Env) (src : String) : Option (Nat × Option String) := do
  return publish e (← eval e (← expression (← tokens src)))

theorem computed (e : Env) (src : String) (v : Nat × Option String)
    (ok : compute e src = some v) :
    ∃ t, tokens src = some (Tree.render t) ∧ expression t.render = some t ∧
      ∃ w, eval e t = some w ∧ publish e w = v := by
  simp only [compute,bind_ok,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨ts,h,tree,p,rest⟩ := ok
  refine ⟨tree,?_,?_,rest⟩ <;> rw [faithful _ p] <;> assumption

end Relr.Dynamic.Script
