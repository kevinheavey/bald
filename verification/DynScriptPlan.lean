import IndexedList
import DynScriptMemory
import DynScriptIndex

namespace Relr.Dynamic.Script
open Place (bound)

def splitOn (ts : Words) (key : String) : Option Slice := do
  let i := ts.findIdx (· == key)
  cut ts i

def closing (acc : Nat × Option Nat) (t : Nat × String) : Nat × Option Nat :=
  if acc.2.isSome then acc
  else if t.2 == ")" then (acc.1 - 1,if acc.1 == 0 then some t.1 else none)
  else if t.2 == "(" then (acc.1+1,none) else acc

def argument (ts : Words) : Option Slice := do
  let i ← (ts.indexed.foldl closing (0,none)).2
  cut ts i

def storeWidth : String → Option Nat
  | "BYTE" => some 1
  | "SHORT" => some 2
  | "LONG" => some 4
  | "QUAD" | "SQUAD" => some 8
  | _ => none

def patterns : Words → Option (List (String × Bool))
  | [] => some []
  | ","::ts => patterns ts
  | "*"::ts => do return ("",true)::(← patterns ts)
  | n::"*"::ts => do
    guard (n.toList.all ident)
    return (n,true)::(← patterns ts)
  | n::ts => do
    guard (n.toList.all ident)
    return (n,false)::(← patterns ts)

def selector : Nat → Words → Option Selector
  | 0,_ => none
  | k+1,fn::"("::ts => do
    let s ← selector k (← inner ts)
    let keys ← match fn with
      | "SORT" | "SORT_BY_NAME" => some [SortKey.name]
      | "SORT_BY_ALIGNMENT" => some [.alignment]
      | "SORT_BY_INIT_PRIORITY" => some [.priority]
      | "REVERSE" => some [.reverse]
      | "SORT_NONE" => some []
      | _ => none
    return {s with keys := keys ++ s.keys}
  | _+1,ts => do
    let ps ← patterns ts
    guard (!ps.isEmpty)
    return {patterns := ps}

def condition (ts : Words) : Option Tree := do
  let p ← cut ts (← (inspect ts).comma)
  guard (p.op == "," && p.right.head? == some "\"" && p.right.getLast? == some "\"" &&
    p.right.length ≥ 2)
  expression p.left

def items : Nat → Words → Option (List Action)
  | 0, _ => none
  | _+1, [] => some []
  | k+1, ";"::ts => items k ts
  | k+1, "*"::"("::ts => do
    let p ← argument ts
    return .select (← selector (p.left.length+1) p.left) :: (← items k p.right)
  | k+1, "KEEP"::"("::"*"::"("::ts => do
    let p ← argument ts
    let ")"::rest := p.right | none
    let s ← selector (p.left.length+1) p.left
    return .select {s with keep := true} :: (← items k rest)
  | k+1, "ASSERT"::"("::ts => do
    let p ← argument ts
    return .check (← condition p.left) :: (← items k p.right)
  | k+1, name::"="::ts => do
    let p ← splitOn ts ";"
    return .assign name (← expression p.left) :: (← items k p.right)
  | k+1, name::"("::ts => do
    let n ← storeWidth name
    let p ← argument ts
    return .bytes n (← expression p.left) :: (← items k p.right)
  | _,_ => none

def outputAddress (rev : Words) : Option (Bool × Option Tree) := do
  let (nobits,rev) := match rev with
    | ")"::"NOLOAD"::"("::rest => (true,rest)
    | _ => (false,rev)
  let addr ← if rev.isEmpty then some none else some <$> expression rev.reverse
  return (nobits,addr)

def commands : Nat → Words → Option (List Command)
  | 0, _ => none
  | _+1, ["}"] => some []
  | k+1, ";"::ts => commands k ts
  | k+1, "ASSERT"::"("::ts => do
    let p ← argument ts
    let x ← condition p.left
    return {name := "",assignment := some x} :: (← commands k p.right)
  | k+1, name::"="::ts => do
    let p ← splitOn ts ";"
    let x ← expression p.left
    return {name := name,assignment := some x} :: (← commands k p.right)
  | k+1, name::ts => do
    let p ← splitOn ts "{"
    let ":"::rev := p.left.reverse | none
    let (nobits,addr) ← outputAddress rev
    let q ← splitOn p.right "}"
    let body ← items (q.left.length+1) q.left
    guard (!nobits || !(body.any fun | .bytes .. => true | _ => false))
    let (bank,rest) := Region.suffixBank q.right
    return {name := name,address := addr,body,nobits,bank} :: (← commands k rest)
  | _,_ => none

def script (src : String) : Option (List Command) := do
  let (banks,ts) ← preamble (← tokens src)
  let cs ← commands (ts.length+1) ts
  guard (cs.all fun c => c.bank.all fun name => banks.any (·.name == name))
  return cs.map fun c => {c with banks}

def resolve (e : Env) (t : Tree) := (eval e t).map (publish e)

def assign (e : Env) (name : String) (t : Tree) : Option Env := do
  let v ← resolve e t
  if name == "." then
    guard (e.dot ≤ v.1 && v.1 < bound)
    return {e with dot := v.1}
  else return {e with symbols := (name,v)::e.symbols}

/-- A top-level ASSERT occupies an assignment position without
introducing a name. Input identifiers are always nonempty. -/
def top (e : Env) (name : String) (t : Tree) : Option Env := do
  if name.isEmpty then
    let v ← eval e t
    guard (v.n != 0)
    return e
  assign e name t

theorem top_assert (e : Env) (t : Tree) (f : Env) :
    top e "" t = some f ↔ e = f ∧ ∃ v, eval e t = some v ∧ v.n ≠ 0 := by
  cases hit : eval e t with
  | none => simp [top,hit]
  | some v => by_cases ok : v.n = 0 <;> simp [top,hit,ok,guard,and_comm,failure]

theorem binding {e f : Env} {n : String} (ne : n ≠ ".") {t : Tree}
    (ok : assign e n t = some f) :
    e.dot = f.dot ∧ ∃ v, eval e t = some v ∧ f.symbols.lookup n = some (publish e v) ∧
      ∀ m, m ≠ n → f.symbols.lookup m = e.symbols.lookup m := by
  unfold assign at ok
  obtain ⟨p,h,ok⟩ := bind_ok.mp ok
  rw [ite_eq_right (by simpa using ne)] at ok
  cases ok
  simp [resolve] at h
  obtain ⟨v,hit,rfl⟩ := h
  refine ⟨rfl,v,hit,by simp,?_⟩
  intro m hm
  rw [List.lookup_cons,show (m == n) = false by simp [hm]]

def material (objs : List ByteArray) (x : Merge.Input) : Option (List Nat) := do
  let obj ← objs[x.file]?
  if x.kind == 8 then return List.replicate x.size 0
  guard (x.off + x.size ≤ obj.size)
  return (obj.extract x.off (x.off+x.size)).data.toList.map UInt8.toNat

structure Work where
  env : Env
  left : List Merge.Input
  bytes : List Nat := []

def push (w : Work) (bs : List Nat) : Work :=
  {w with env := {w.env with dot := w.env.dot+bs.length},bytes := w.bytes ++ bs}

def consume (objs : List ByteArray) (w : Work) (x : Merge.Input) : Option Work := do
  let d := w.env.dot
  let start := Place.Script.Mir.align d x.align
  guard (d ≤ start && start + x.size < bound)
  return push w (List.replicate (start-d) 0 ++ (← material objs x))

def act (objs : List ByteArray) (w : Work) : Action → Option Work
  | .assign n t => do
    let e ← assign w.env n t
    let count := e.dot-w.env.dot
    guard (count ≤ 2^20)
    return {w with env := e,bytes := w.bytes ++ List.replicate count 0}
  | .bytes n t => do
    let val ← resolve w.env.forData t
    return push w (octets n val.1)
  | .check t => do
    let v ← eval w.env t
    guard (v.n != 0)
    return w
  | .select sel =>
    (takeInputs (.select sel) w.left).foldlM (consume objs) {w with left := skipInputs (.select sel) w.left}

theorem assertion (objs : List ByteArray) (w : Work) (t : Tree) :
    act objs w (.check t) = some w ↔ ∃ v, eval w.env t = some v ∧ v.n ≠ 0 := by
  rw [act]
  cases eval w.env t with
  | none => simp
  | some x => by_cases eq : x.n = 0 <;> simp [eq,guard] <;> intro h <;> cases h

structure Row where
  name : String
  v : Nat
  data : List Nat
  nobits : Bool
  deriving Repr

structure State where
  env : Env
  left : List Merge.Input
  rows : List Row := []

def position (e : Env) (c : Command) (al : Nat) : Option Nat :=
  match c.address with
  | some t => (resolve e t).map Prod.fst
  | none => suggested e c al

def execute (objs : List ByteArray) (s : State) (c : Command) : Option State := do
  match c.assignment with
  | some t => return {s with env := ← top s.env c.name t}
  | none =>
    let members := s.left.filter (claims c)
    let al := members.foldl (fun n x => max n x.align) 1
    let actual := describe s.left c
    let pos ← position s.env actual al
    guard (s.env.dot ≤ pos && pos < bound &&
      (pos % al == 0 && (!c.nobits || members.all (·.kind == 8))))
    let sec : Section := ⟨pos,pos,0,al⟩
    let env := {s.env with dot := pos,body := some c.name,sections := (c.name,sec)::s.env.sections}
    let w ← c.body.foldlM (act objs) (Work.mk env s.left [])
    guard (pos+w.bytes.length == w.env.dot && w.env.dot < bound)
    let banks ← spend s.env actual pos w.env.dot
    let sections := (c.name,{sec with size := w.bytes.length}) :: s.env.sections
    let row : Row := ⟨c.name,pos,w.bytes,c.nobits⟩
    return ⟨{w.env with body := none,sections,banks},w.left,s.rows ++ [row]⟩

def Ordered (before : Nat) (rows : List Row) (stop : Nat) : Prop :=
  before ≤ stop ∧ stop < bound ∧
    (∀ r ∈ rows, before ≤ r.v ∧ r.v+r.data.length ≤ stop) ∧
    rows.Pairwise (fun a b => a.v + a.data.length ≤ b.v)

theorem moved {e f : Env} {n : String} {t : Tree} (ok : assign e n t = some f)
    (fit : e.dot < bound) : e.dot ≤ f.dot ∧ f.dot < bound := by
  by_cases eq : n = "."
  · subst n
    unfold assign at ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    simp only [beq_self_eq_true,ite_true] at ok
    obtain ⟨_,check,ok⟩ := bind_ok.mp ok
    cases ok
    simpa using guard_ok check
  · rw [← (binding eq ok).1]
    exact ⟨Nat.le_refl _,fit⟩

theorem ordered_step {objs : List ByteArray} {s t : State} {c : Command} {b : Nat}
    (h : Ordered b s.rows s.env.dot) (ok : execute objs s c = some t) :
    Ordered b t.rows t.env.dot := by
  obtain ⟨lower,fit,ends,pairwise⟩ := h
  unfold execute at ok
  split at ok
  · obtain ⟨after,ha,ok⟩ := bind_ok.mp ok
    cases ok
    have step : s.env.dot ≤ after.dot ∧ after.dot < bound := by
      unfold top at ha
      split at ha
      · obtain ⟨_,_,ha⟩ := bind_ok.mp ha
        obtain ⟨_,_,ha⟩ := bind_ok.mp ha
        cases ha
        exact ⟨Nat.le_refl _,fit⟩
      exact moved ha fit
    obtain ⟨le,fit⟩ := step
    exact ⟨Nat.le_trans lower le,fit,
      fun x hx => ⟨(ends x hx).1,Nat.le_trans (ends x hx).2 le⟩,pairwise⟩
  · dsimp only at ok
    obtain ⟨pos,_,ok⟩ := bind_ok.mp ok
    obtain ⟨_,align,ok⟩ := bind_ok.mp ok
    obtain ⟨w,_,ok⟩ := bind_ok.mp ok
    obtain ⟨_,finish,ok⟩ := bind_ok.mp ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    cases ok
    have start := guard_ok align
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at start
    have last : pos + w.bytes.length = w.env.dot ∧ w.env.dot < bound := by
      simpa using guard_ok finish
    have le : s.env.dot ≤ w.env.dot := by omega
    refine ⟨Nat.le_trans lower le,last.2,?_,?_⟩
    · intro r hr
      rcases List.mem_append.mp hr with old | new
      · exact ⟨(ends r old).1,Nat.le_trans (ends r old).2 le⟩
      · obtain rfl := List.mem_singleton.mp new
        exact ⟨Nat.le_trans lower start.1.1,Nat.le_of_eq last.1⟩
    · apply List.pairwise_append.mpr
      refine ⟨pairwise,by simp,?_⟩
      intro x hx y hy
      obtain rfl := List.mem_singleton.mp hy
      exact Nat.le_trans (ends x hx).2 start.1.1

def walk (objs : List ByteArray) (s : State) : List Command → Option State
  | [] => some s
  | c::cs => do walk objs (← execute objs s c) cs

theorem ordered {objs : List ByteArray} {s t : State} {cs : List Command} {b : Nat}
    (h : Ordered b s.rows s.env.dot) (ok : walk objs s cs = some t) :
    Ordered b t.rows t.env.dot := by
  induction cs generalizing s with
  | nil => cases ok; exact h
  | cons c cs ih =>
    rw [walk] at ok
    obtain ⟨_,hx,ok⟩ := bind_ok.mp ok
    exact ih (ordered_step h hx) ok

def plan (lld : Bool) (objs : List ByteArray) (src : String) : Option State := do
  let cs ← script src
  let xs ← (Merge.inputs objs).toOption
  let t ← walk objs ⟨initial lld (configured cs),xs,[]⟩ (expand lld cs xs)
  guard t.left.isEmpty
  return t

end Relr.Dynamic.Script
