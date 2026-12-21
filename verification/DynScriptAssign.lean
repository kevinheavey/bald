import DynScriptEval

/-! Compound assignments operate on the value in scope at the command.
Parse the right operand before attaching the operation, so its precedence
and its section-relative value are preserved. -/
namespace Relr.Dynamic.Script

def assignmentValue (name op : String) (rhs : Tree) :=
  if op == "=" then rhs else Tree.infixOp (op.dropEnd 1).toString (.atom name) rhs

theorem compound {e : Env} {name op : String} {rhs : Tree} {i prec : Nat} {x y : Val}
    (symbol : literal e.lld name = none) (change : op ≠ "=")
    (code : operator (op.dropEnd 1).toString = some (i,prec)) (arith : i < 10)
    (old : atom e name = some x) (value : eval e rhs = some y) :
    eval e (assignmentValue name op rhs) = binary e i x y := by
  obtain ⟨t,folded,hit⟩ := bind_ok.mp value
  have a : i ≠ 10 := by omega
  have b : i ≠ 11 := by omega
  simp at code
  simp [assignmentValue,change,eval,fold,folded,reduce,constant,symbol,evaluate,code,old,a,b,hit]

/-- Older bindings do not appear in the ELF symbol table. -/
def without (name : String) (xs : List (String × Nat × Option String)) :=
  xs.filter fun x => x.1 != name

theorem lookup_without (xs : List (String × Nat × Option String)) {m n : String}
    (other : m ≠ n) : (without n xs).lookup m = xs.lookup m := by
  unfold without
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k,v⟩ := x
    by_cases h : k = n
    · simp [h,List.lookup_cons,show (m == n) = false by simp [other],ih]
    · simp [h,List.lookup_cons,ih]

theorem shadow (xs : List (String × Nat × Option String)) (n : String) (v : Nat × Option String) :
    (((n,v)::without n xs).filter fun x => x.1 == n) = [(n,v)] := by
  simp [without,List.filter_filter]

end Relr.Dynamic.Script
