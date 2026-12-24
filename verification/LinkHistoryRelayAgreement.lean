import LinkHistoryRelayRun

/-! A nested-call comparison has to exercise at least one wrapper.
Show the two paths from the PIE to the executed leaf, including the
addresses and loads on each side for arbitrary lazy-binding histories. -/
namespace LinkHistoryDynamic.Relay
open LinkReference.Dynamic LinkReference.Dynamic.Compare Relr.Dynamic

variable {src dst : Relr.Dynamic.Source} {files others : List Relr.Dynamic.Source} [c : Code.Caller src files] [d : Code.Caller dst others]
  {g : Loaded src files} {left : Loaded src files} {right : Loaded dst others}
  {status : Nat} {trace : List Route} {r : Route}

def Nested (trace : List Route) := ∃ t ∈ trace, t.via ≠ []

instance (trace) : Decidable (Nested trace) := by
  unfold Nested
  infer_instance

structure Agreement (left : Loaded src files) (right : Loaded dst others) (n : Nat) where
  trace : List Route
  used : Nested trace
  first : Exits left trace n
  second : Exits right trace n

def compare (left : Loaded src files) (right : Loaded dst others) (n : Nat) : Except String (Agreement left right n) := do
  match l : execute left 1024, h : execute right 1024 with
  | .error e,_ | _,.error e => throw e
  | .ok (xs,p),.ok (ys,q) =>
    if ok : xs = ys ∧ p = n ∧ q = n then
      if used : Nested xs then
        return ⟨xs,used,exits (ok.2.1 ▸ l),exits (by rw [h,ok.1,ok.2.2])⟩
      throw "expected an executed intermediate call"
    throw "different nested call trace or exit status"

omit c in
theorem Path.reaches {f} (h : Path g f r) :
    ∃ leaf, Present g leaf ∧ leaf.fn = r.leaf := by
  induction h with
  | done h => exact ⟨_,h,rfl⟩
  | through _ _ _ ih => exact ih

omit c in
theorem Path.wrappers {f k} (h : Path g f r) (m : k ∈ r.via) :
    ∃ outer inner form, Present g outer ∧ Present g inner ∧
      Scope.key outer.sym = k ∧ Step g outer inner form := by
  induction h with
  | done => contradiction
  | through h step rest ih =>
    rcases List.mem_cons.mp m with eq | inside
    · have inner := show ∀ {t x}, Path g t x → Present g t from by
        intro t x p
        cases p <;> assumption
      exact ⟨_,_,_,h,inner rest,eq.symm,step⟩
    · exact ih inside

theorem Run.entered {base text pc regs} (exec : Run g base text pc regs trace status)
    (m : r ∈ trace) : ∃ op, Entered g base op r := by
  induction exec with
  | halt => contradiction
  | next _ _ ih => exact ih m
  | call _ _ bound _ _ ih =>
    rcases List.mem_cons.mp m with rfl | inside
    · exact ⟨_,bound⟩
    · exact ih inside

def Reached (g : Loaded src files) (r : Route) :=
  ∃ base op e f, Bound g g.main e f ∧ Path g f r ∧ ∀ calls,
    c.decode g.main (fetch g.main (g.after g.main calls).mem) base op = .ok e

theorem reached (exec : Exits g trace status) (m : r ∈ trace) : Reached g r := by
  obtain ⟨_,_,_,base,_,_,_,_,run⟩ := exec
  obtain ⟨op,seen⟩ := run.entered m
  exact ⟨base,op,seen⟩

theorem Agreement.samePath (ok : Agreement left right status)
    (mem : r ∈ ok.trace) : Reached left r ∧ Reached right r :=
  ⟨reached ok.first mem,reached ok.second mem⟩

def calls (g : Loaded src files) : Except String (List Route) := do
  let base ← c.locate g.main (fetch g.main g.main.mem)
  observe g base

structure Routes (left : Loaded src files) (right : Loaded dst others) where
  all : List Route
  used : Nested all
  first : calls left = .ok all
  second : calls right = .ok all

def compareRoutes (left : Loaded src files) (right : Loaded dst others) : Except String (Routes left right) := do
  match l : calls left, h : calls right with
  | .error e,_ | _,.error e => throw e
  | .ok xs,.ok ys =>
    if ok : xs = ys then
      if used : Nested xs then return ⟨xs,used,l,ok.symm ▸ h⟩
      throw "expected a relay operand"
    throw "different intermediate calls"

def At (g : Loaded src files) (op : c.Op) (r : Route) :=
  ∃ base, Entered g base op r ∧ ∀ hist,
    c.locate g.main (fetch g.main (g.after g.main hist).mem) = .ok base

private theorem reads {xs op} {i : Nat} (ok : calls g = .ok xs)
    (row : c.operands[i]? = some op) : ∃ t, xs[i]? = some t ∧ At g op t := by
  obtain ⟨base,start,mapped⟩ := Dir.bound ok
  obtain ⟨t,hit,_⟩ := (Dir.mapped mapped).2 _ _ row
  refine ⟨t,hit,base,entered mapped row hit,?_⟩
  intro hist
  rw [fetchObjectAfter g (rootInScope g)]
  exact start

/-- The same operand of the inputs, `op` and `other` as each file has it, leads both programs through the same functions. -/
theorem Routes.atOperand (ok : Routes left right)
    {i : Nat} {op} {other} (row : c.operands[i]? = some op) (match_ : d.operands[i]? = some other) :
    ∃ t, ok.all[i]? = some t ∧ At left op t ∧ At right other t := by
  obtain ⟨t,first,l⟩ := reads ok.first row
  obtain ⟨u,second,h⟩ := reads ok.second match_
  rw [first] at second
  cases second
  exact ⟨t,first,l,h⟩

end LinkHistoryDynamic.Relay
