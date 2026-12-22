import LinkHistoryRelayRun

/-! A nested-call comparison has to exercise at least one wrapper.
Show the two paths from the PIE to the executed leaf, including the
addresses and loads on each side for arbitrary lazy-binding histories. -/
namespace LinkHistoryDynamic.Relay
open LinkReference.Dynamic LinkReference.Dynamic.Compare Relr.Dynamic

variable {j : Job} {b : ByteArray} {libs : List InputFile} {g : Group j b}
  {status : Nat} {trace : List Route} {r : Route}

def Nested (trace : List Route) := ∃ t ∈ trace, t.via ≠ []

instance (trace) : Decidable (Nested trace) := by
  unfold Nested
  infer_instance

structure Agreement (a : Scope.Agreement j b libs) (n : Nat) where
  trace : List Route
  used : Nested trace
  left : Exits a.left trace n
  right : Exits a.right trace n

def compare (a : Scope.Agreement j b libs) (n : Nat) : Except String (Agreement a n) := do
  match l : execute a.left 1024, h : execute a.right 1024 with
  | .error e,_ | _,.error e => throw e
  | .ok (xs,p),.ok (ys,q) =>
    if ok : xs = ys ∧ p = n ∧ q = n then
      if used : Nested xs then
        return ⟨xs,used,exits (ok.2.1 ▸ l),exits (by rw [h,ok.1,ok.2.2])⟩
      throw "expected an executed intermediate call"
    throw "different nested call trace or exit status"

theorem Path.reaches {f} (h : Path g f r) :
    ∃ leaf, Loaded g leaf ∧ leaf.fn = r.leaf := by
  induction h with
  | done h => exact ⟨_,h,rfl⟩
  | through _ _ _ ih => exact ih

theorem Path.wrappers {f k} (h : Path g f r) (m : k ∈ r.via) :
    ∃ outer inner form, Loaded g outer ∧ Loaded g inner ∧
      Scope.key outer.sym = k ∧ Step g outer inner form := by
  induction h with
  | done => contradiction
  | through h step rest ih =>
    rcases List.mem_cons.mp m with eq | inside
    · have inner := show ∀ {t x}, Path g t x → Loaded g t from by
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

def Reached (g : Group j b) (r : Route) :=
  ∃ base op e f, Bound g g.main e f ∧ Path g f r ∧ ∀ calls,
    decode j g.main (fetch g.main (g.after g.main calls).mem) base op = .ok e

theorem reached (exec : Exits g trace status) (m : r ∈ trace) : Reached g r := by
  obtain ⟨_,_,_,_,base,_,_,_,_,_,run⟩ := exec
  obtain ⟨op,seen⟩ := run.entered m
  exact ⟨base,op,seen⟩

theorem Agreement.samePath {a : Scope.Agreement j b libs} (ok : Agreement a status)
    (mem : r ∈ ok.trace) : Reached a.left r ∧ Reached a.right r :=
  ⟨reached ok.left mem,reached ok.right mem⟩

def calls (g : Group j b) : Except String (List Route) := do
  let base ← callerAt j g.main (fetch g.main g.main.mem) (Code.fields j)
  observe g base

structure Routes (a : Scope.Agreement j b libs) where
  all : List Route
  used : Nested all
  left : calls a.left = .ok all
  right : calls a.right = .ok all

def compareRoutes (a : Scope.Agreement j b libs) : Except String (Routes a) := do
  match l : calls a.left, h : calls a.right with
  | .error e,_ | _,.error e => throw e
  | .ok xs,.ok ys =>
    if ok : xs = ys then
      if used : Nested xs then return ⟨xs,used,l,ok.symm ▸ h⟩
      throw "expected a relay operand"
    throw "different intermediate calls"

def At (g : Group j b) (op : Operand) (r : Route) :=
  ∃ base, Entered g base op r ∧ ∀ hist,
    callerAt j g.main (fetch g.main (g.after g.main hist).mem) (Code.fields j) = .ok base

private theorem reads {xs op} {i : Nat} (ok : calls g = .ok xs)
    (row : (operands j)[i]? = some op) : ∃ t, xs[i]? = some t ∧ At g op t := by
  obtain ⟨base,start,mapped⟩ := Dir.bound ok
  obtain ⟨t,hit,_⟩ := (Dir.mapped mapped).2 _ _ row
  refine ⟨t,hit,base,entered mapped row hit,?_⟩
  intro hist
  rw [fetchAfter]
  exact start

theorem Routes.atOperand {a : Scope.Agreement j b libs} (ok : Routes a)
    {i : Nat} {op} (row : (operands j)[i]? = some op) :
    ∃ t, ok.all[i]? = some t ∧ At a.left op t ∧ At a.right op t := by
  obtain ⟨t,first,l⟩ := reads ok.left row
  obtain ⟨u,second,h⟩ := reads ok.right row
  rw [first] at second
  cases second
  exact ⟨t,first,l,h⟩

end LinkHistoryDynamic.Relay
