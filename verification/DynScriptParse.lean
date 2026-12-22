import IndexedList
import DynPlaceScript
import DynScriptTable

/-! Recognize script text directly. The lexer preserves a partition of the
characters, including whitespace and comments. Parsing uses the rightmost
weakest binary operator at depth zero. -/
namespace Relr.Dynamic.Script

def ident (c : Char) := c.isAlphanum || ['_', '.', '$'].contains c

private def closeComment : List Char → Option Nat
  | '*'::'/'::_ => some 2
  | _::xs => (closeComment xs).map Nat.succ
  | [] => none

private def closeQuote : List Char → Option Nat
  | '"'::_ => some 1
  | '\\'::_::xs => (closeQuote xs).map (·+2)
  | _::xs => (closeQuote xs).map Nat.succ
  | [] => none

def assignmentToken (s : String) :=
  ["=","+=","-=","*=","/=","&=","|=","^=","<<=",">>="].contains s

def width (c : Char) (xs : List Char) : Option (Bool × Nat) := do
  if c == '"' then return (true,← closeQuote xs)
  if c.isWhitespace then return (false,(xs.takeWhile Char.isWhitespace).length)
  if c == '#' then return (false,(xs.takeWhile (· != '\n')).length)
  if c == '/' && xs.head? == some '*' then return (false,1+(← closeComment xs.tail))
  if ident c then return (true,(xs.takeWhile ident).length)
  if c == '<' || c == '>' then
    if xs.take 2 == [c,'='] then return (true,2)
  if let x::_ := xs then
    let duo := String.ofList [c,x]
    if (operator duo).isSome || assignmentToken duo then
      return (true,1)
  return (true,0)

abbrev Piece := Bool × List Char

def lex : Nat → List Char → Option (List Piece)
  | _, [] => some []
  | 0, _::_ => none
  | k+1,c::cs => do
    let (keep,n) ← width c cs
    return (keep,c::cs.take n)::(← lex k (cs.drop n))
theorem bind_ok {x : Option α} {f : α → Option β} {z : β} :
    (x >>= f) = some z ↔ ∃ y, x = some y ∧ f y = some z := by
  cases x <;> simp


theorem partition (k : Nat) (cs : List Char) (ps : List Piece)
    (ok : lex k cs = some ps) : ps.flatMap Prod.snd = cs ∧ ∀ p ∈ ps, p.2 ≠ [] := by
  induction k generalizing cs ps with
  | zero => cases cs <;> simp [lex] at ok <;> subst ps <;> simp
  | succ k ih =>
    cases cs with
    | nil => simp [lex] at ok; subst ps; simp
    | cons c cs =>
      simp only [lex,bind_ok,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨⟨b,n⟩,_,rs,hr,rfl⟩ := ok
      obtain ⟨eq,ne⟩ := ih _ _ hr
      simp [eq]
      exact ⟨fun z h => ne (false,z) h,fun z h => ne (true,z) h⟩

def tokens (src : String) : Option (List String) := do
  let ps ← lex src.length src.toList
  return (ps.filter Prod.fst).map fun p => String.ofList p.2

theorem source (src : String) (ts : List String) (ok : tokens src = some ts) :
    ∃ ps : List Piece, ps.flatMap Prod.snd = src.toList ∧
      (∀ p ∈ ps, p.2 ≠ []) ∧ ts = (ps.filter Prod.fst).map (fun p => String.ofList p.2) := by
  simp only [tokens,bind_ok,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨ps,h,eq⟩ := ok
  exact ⟨ps,(partition _ _ _ h).1,(partition _ _ _ h).2,eq.symm⟩

abbrev Words := List String
structure Slice where
  left : Words
  op : String
  right : Words
  deriving Repr

def cut (ts : Words) (i : Nat) : Option Slice :=
  ts[i]?.map fun t => ⟨ts.take i,t,ts.drop (i+1)⟩

theorem cut_join {ts : Words} {i : Nat} {s : Slice} (h : cut ts i = some s) :
    s.left ++ s.op::s.right = ts := by
  unfold cut at h
  cases e : ts[i]? with
  | none => simp [e] at h
  | some t =>
    simp [e] at h
    subst s
    have eq := List.take_append_drop (i+1) ts
    rw [List.take_add_one,e] at eq
    simpa using eq

structure Scan where
  depth : Nat := 0
  operand : Bool := false
  ternary : Nat := 0
  q : Option Nat := none
  colon : Option Nat := none
  comma : Option Nat := none
  weakest : Option (Nat × Nat) := none
  deriving Repr, DecidableEq

def update (old : Option (Nat × Nat)) (i rank : Nat) :=
  if old.any (fun o => o.2 < rank) then old else some (i,rank)

theorem rightmost (i j p q : Nat) :
    update (some (i,p)) j q = if p < q then some (i,p) else some (j,q) := by
  simp [update,Option.any]

def scan (s : Scan) (w : Nat × String) : Scan :=
  let (i,t) := w
  if t == "(" then {s with depth := s.depth+1,operand := false}
  else if t == ")" then {s with depth := s.depth-1,operand := true}
  else if s.depth != 0 then s
  else if t == "?" then {s with q := s.q.orElse (fun _ => some i),ternary := s.ternary+1}
  else if t == ":" && s.ternary > 0 then
    {s with ternary := s.ternary-1,colon := if s.ternary == 1 then s.colon.orElse (fun _ => some i) else s.colon}
  else if t == "," && s.ternary == 0 then {s with comma := some i}
  else match operator t with
    | some (_,p) => {s with operand := false, weakest := if s.operand then update s.weakest i p else s.weakest}
    | none => {s with operand := !["~","!"].contains t}

def inspect (ts : Words) := ts.indexed.foldl scan {}

inductive Tree where
  | atom (s : String)
  | unary (op : String) (a : Tree)
  | infixOp (op : String) (a b : Tree)
  | call (fn : String) (a : Tree)
  | pair (fn : String) (a b : Tree)
  | branch (c a b : Tree)
  deriving Repr

def Tree.render : Tree → Words
  | .atom t => [t]
  | .unary op a => op :: a.render
  | .infixOp op a b => a.render ++ op :: b.render
  | .call fn a => (if fn == "" then [] else [fn]) ++ "(" :: (a.render ++ [")"])
  | .pair fn a b => fn :: "(" :: (a.render ++ "," :: (b.render ++ [")"]))
  | .branch c a b => c.render ++ "?" :: (a.render ++ ":" :: b.render)

def inner (ts : Words) : Option Words :=
  match ts.reverse with
  | ")"::rev => some rev.reverse
  | _ => none

theorem closed {ts xs : Words} (h : inner ts = some xs) : xs ++ [")"] = ts := by
  unfold inner at h
  split at h
  · rename_i rev e
    cases h
    simpa using (congrArg List.reverse e).symm
  · contradiction

def step (run : Words → Option Tree) (ts : Words) : Option Tree := do
    let st := inspect ts
    guard (st.depth == 0 && st.ternary == 0)
    match st.q, st.weakest with
    | some i,_ =>
      let q ← cut ts i
      let j ← st.colon
      let c ← cut q.right (j-i-1)
      guard (q.op == "?" && c.op == ":")
      return .branch (← run q.left) (← run c.left) (← run c.right)
    | none,some (i,_) =>
      let t ← cut ts i
      return .infixOp t.op (← run t.left) (← run t.right)
    | none,none =>
      match ts with
      | [x] => do
        guard (!x.isEmpty && (x.toList.all ident || (x.startsWith "\"" && x.endsWith "\"")))
        return .atom x
      | "("::tail => return .call "" (← run (← inner tail))
      | op::rest =>
        if ["-","+","~","!"].contains op then return .unary op (← run rest)
        else
          guard (!op.isEmpty && op.toList.all ident)
          match rest with
          | "("::tail =>
            let body ← inner tail
            match (inspect body).comma with
            | some i =>
              let t ← cut body i
              guard (t.op == ",")
              return .pair op (← run t.left) (← run t.right)
            | none => return .call op (← run body)
          | _ => none
      | [] => none

def parse : Nat → Words → Option Tree
  | 0 => fun _ => none
  | k+1 => step (parse k)

def expression (ts : Words) := parse (ts.length+1) ts

theorem guard_ok {b : Bool} {x : Unit} (h : (guard b : Option Unit) = some x) : b := by
  cases b <;> first | contradiction | rfl

private theorem nonempty {op : String} (h : (!op.isEmpty) = true) : op ≠ "" := by
  intro eq
  subst op
  contradiction

theorem faithful (k : Nat) {ts : Words} {e : Tree} (h : parse k ts = some e) :
    e.render = ts := by
  induction k generalizing ts e with
  | zero => contradiction
  | succ k ih =>
    change step (parse k) ts = _ at h
    unfold step at h
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    split at h
    · simp only [bind_ok,Option.pure_def,Option.some.injEq] at h
      obtain ⟨q,hq,_,_,c,hc,_,ok,_,a,_,b,_,d,rfl⟩ := h
      have guard := guard_ok ok
      simp only [Bool.and_eq_true,beq_iff_eq] at guard
      rw [Tree.render,ih a,ih b,ih d,← guard.2,cut_join hc,← guard.1,cut_join hq]
    · simp only [bind_ok,Option.pure_def,Option.some.injEq] at h
      obtain ⟨t,ht,_,a,_,b,rfl⟩ := h
      rw [Tree.render,ih a,ih b,cut_join ht]
    · split at h
      · obtain ⟨_,_,h⟩ := bind_ok.mp h
        cases h
        rfl
      · simp only [bind_ok,Option.pure_def,Option.some.injEq] at h
        obtain ⟨_,ht,_,a,rfl⟩ := h
        simp [Tree.render,ih a,closed ht]
      · split at h
        · simp only [bind_ok,Option.pure_def,Option.some.injEq] at h
          obtain ⟨_,a,rfl⟩ := h
          rw [Tree.render,ih a]
        · obtain ⟨_,ok,h⟩ := bind_ok.mp h
          have tag := guard_ok ok
          simp only [Bool.and_eq_true] at tag
          split at h
          · obtain ⟨_,hc,h⟩ := bind_ok.mp h
            split at h
            · simp only [bind_ok,Option.pure_def,Option.some.injEq] at h
              obtain ⟨t,ht,_,p,_,a,_,b,rfl⟩ := h
              have comma := guard_ok p
              simp only [beq_iff_eq] at comma
              rw [Tree.render,ih a,ih b,← comma,← closed hc,← cut_join ht]
              simp
            · simp only [bind_ok,Option.pure_def,Option.some.injEq] at h
              obtain ⟨_,a,rfl⟩ := h
              have ne := nonempty tag.1
              simp [Tree.render,ne,ih a,closed hc]
          · contradiction
      · contradiction

end Relr.Dynamic.Script
