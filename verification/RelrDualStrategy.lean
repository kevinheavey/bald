import RelrDualInPlace

/-!
One history may use either full or sparse RELA publication, including
switches back and forth after the row order has already changed.
-/

namespace Relr.Dual.Strategy

open Store History FileHistory Rebuild InPlace

structure Related (p q : Plan) : Prop where
  packed : p.relr = q.relr
  rows : p.rela.Perm q.rela

variable {p q : Plan} {d : Layouts} {e : Edit} {f : File} {idx : Option Nat}

theorem Related.actions (h : Related p q) : p.actions.Perm q.actions := by
  unfold Plan.actions
  rw [h.packed]
  exact (h.rows.map _).append_left _

private theorem all_perm {α : Type} {xs ys : List α} (h : xs.Perm ys) (test : α → Bool) :
    xs.all test = ys.all test := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, h.mem_iff]

private theorem screen_perm {xs ys : Rows} (h : xs.Perm ys) (sites : List Nat) :
    screen d e sites xs = screen d e sites ys := by
  have ordered := (h.map Prod.fst).append_left sites
  unfold screen
  rw [h.length_eq, all_perm h, all_perm ordered]
  simp [ordered.nodup_iff]

theorem predict_perm (h : Related p q) (d : Layouts) (e : Edit) :
    Related (predict d p e).1 (predict d q e).1 ∧ (predict d p e).2 = (predict d q e).2 := by
  have state : Related (candidate d p e).1 (candidate d q e).1 := by
    constructor
    · simp only [candidate, h.packed]
    · change (e.next p.rela).Perm (e.next q.rela)
      unfold Edit.next
      split
      · exact ((h.rows.filter _).append_right _).append_right _
      · exact .refl _
  have decision : (candidate d p e).2 = (candidate d q e).2 := by
    simp only [candidate, h.packed]
  have same : assess d e (candidate d p e) = assess d e (candidate d q e) := by
    rw [assess, assess, decision, state.packed]
    cases (candidate d q e).2 <;> try rfl
    rw [verdict, verdict, state.rows.length_eq, screen_perm state.rows]
  simp only [predict, same, and_true]
  split
  · exact state
  · exact h

theorem forecast_perm (h : Related p q) (d : Layouts) (es : List Edit) :
    Related (forecast d p es).1 (forecast d q es).1 ∧
    (forecast d p es).2 = (forecast d q es).2 := by
  induction es generalizing p q with
  | nil => exact ⟨h,rfl⟩
  | cons e es ih =>
    obtain ⟨next, eq⟩ := predict_perm h d e
    obtain ⟨rel, log⟩ := ih next
    simp only [forecast, eq, log, and_true]
    exact rel

/-- The optional optimization reads the count slot and confirms that
the old table occupies the same area. The check on live bytes is
deliberately stronger than the Rust reuse guard. -/
def use (d : Layouts) (e : Edit) (f : File) (rows : Rows) (trySparse : Bool)
    (report : Report) : Option Nat :=
  if trySparse && report.ok &&
      read f d.right.addrTag 8 == (word 8 false d.right.addrTag e.address).bytes &&
      read f (d.right.offset e.address) (24 * rows.length) == encodeRela rows &&
      decide (24 * rows.length ≤ e.capacity) then
    d.region.locate f countKey
  else none

private theorem reusable {rows : Rows} {flag : Bool} {report : Report} {o : Nat}
    (pick : use d e f rows flag report = some o) :
    d.region.locate f countKey = some o ∧ report.ok ∧ Anchored d e f rows := by
  unfold use at pick
  split at pick
  · rename_i ok
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    exact ⟨pick, ok.1.1.1.2, ok.1.1.2, by rw [Compact.holds, raw_eq]; exact ok.1.2, ok.2⟩
  · cases pick

def choose (d : Layouts) (e : Edit) (f : File) (rows : Rows) (flag : Bool)
    (report : Report) (full : List Write) :=
  match use d e f rows flag report with
  | none => full
  | some o => sparseBatch d f e o rows

def attempt (d : Layouts) (flag : Bool) (schedule : Scheduler)
    (i : Nat) (f : File) (e : Edit) : Option (File × Report) := do
  let s ← scan d f
  let (full, report) := stage d f e s
  let ws := choose d e f s.rows flag report full
  let (out, ok) := dispatch s.left f (schedule i ws)
  if ok then some (out,report) else none

theorem single (static : Static d) (ok : Allowed d e) (r : Ready d p f)
    (cnt : Counter d f idx p.rela) (flag : Bool) (schedule : Scheduler) (i : Nat) :
    let predicted := predict d p e
    ∃ q g, attempt d flag schedule i f e = some (g,predicted.2) ∧
      Ready d q g ∧ Counter d g idx q.rela ∧ Related q predicted.1 := by
  rw [attempt, scan_exact r]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [stage_exact r cnt]
  dsimp only
  unfold choose
  cases pick : use d e f p.rela flag (predict d p e).2 with
  | none =>
    let ws := records d idx p e
    let s := schedule i ws
    obtain ⟨bound, ready, count⟩ := advances static ok r cnt
    have fit : ∀ a ∈ ws, stop a ≤ d.left.size := fun a ha => (bound a ha).1
    have eq : dispatch d.left f s = (queue f ws,true) := by
      rw [dispatch, store_scheduled _ _ _ _ s.perm s.sorted _ _ s.parallel fit, commit_ok _ fit]
    refine ⟨_,_,?_,ready,count,rfl,.refl _⟩
    dsimp only [s,ws] at eq ⊢
    rw [eq]; rfl
  | some o =>
    obtain ⟨slot, pass, old⟩ := reusable pick
    have eq := cnt.1.symm.trans slot
    subst idx
    obtain ⟨run, res, count, _, _⟩ := sparse_commit static ok r cnt old pass (schedule i _)
    refine ⟨_,_,?_,res.ready,count,?_⟩
    · dsimp only; rw [run]; rfl
    · change (assess d e (candidate d p e)).ok at pass
      simp only [predict, pass, ite_true]
      exact ⟨rfl, order_perm _ _⟩

def run (d : Layouts) (strategy : Nat → File → Bool) (schedule : Scheduler) :
    Nat → File → List Edit → Option (File × List Report)
  | _, f, [] => some (f,[])
  | i, f, e :: es => do
    let (g, report) ← attempt d (strategy i f) schedule i f e
    let (last, reports) ← run d strategy schedule (i+1) g es
    return (last, report :: reports)

private theorem simulation (static : Static d) (r : Ready d p f) (cnt : Counter d f idx p.rela)
    (es : List Edit) (allowed : ∀ e ∈ es, Allowed d e) (strategy : Nat → File → Bool)
    (schedule : Scheduler) (i : Nat) :
    let predicted := forecast d p es
    ∃ q g, run d strategy schedule i f es = some (g,predicted.2) ∧
      Ready d q g ∧ Counter d g idx q.rela ∧ Related q predicted.1 := by
  induction es generalizing p f i with
  | nil => exact ⟨p,f,rfl,r,cnt,rfl,.refl _⟩
  | cons e es ih =>
    rw [List.forall_mem_cons] at allowed
    obtain ⟨q,g,first,ready,count,matchStep⟩ := single static allowed.1 r cnt (strategy i f) schedule i
    obtain ⟨u,h,rest,last,number,matchRest⟩ := ih ready count allowed.2 (i+1)
    obtain ⟨final,reports⟩ := forecast_perm matchStep d es
    refine ⟨u,h,?_,last,number,matchRest.packed.trans final.packed,
      matchRest.rows.trans final.rows⟩
    rw [run, first]
    simp only [Option.bind_eq_bind, Option.bind_some, rest, reports, forecast]
    rfl

theorem Related.loaded (rel : Related q p) {bias : Nat} {ops : List Mixed.Action}
    (actual : Loaded d f q bias ops) : Loaded d f p bias ops := by
  have sites : q.sites.Perm p.sites := by
    unfold Plan.sites
    rw [rel.packed]
    exact (rel.rows.map _).append_left _
  constructor
  · intro a; simp only [actual.visits, sites.mem_iff]
  · intro a ha
    have bytes := actual.exactBytes a (rel.actions.mem_iff.mpr ha)
    simpa only [intended, rel.packed] using bytes
  · intro a ha
    have val := actual.words a (rel.actions.mem_iff.mpr ha)
    simpa only [intended, rel.packed] using val
  · exact fun a h => actual.frame a (fun x hx => h x (sites.mem_iff.mp hx))

/-- At every step, a policy can inspect all current bytes and ask
to reuse the table. Falling back to a rebuild, later compacting an
already permuted table, or making a different choice of workers never
changes a decision, addend, site, visit count or relocated word.
The different files can still contain different table row orders. -/
theorem publication (static : Static d) (r : Ready d p f) (cnt : Counter d f idx p.rela)
    (es : List Edit) (allowed : ∀ e ∈ es, Allowed d e) (strategy : Nat → File → Bool)
    (schedule : Scheduler) :
    let predicted := forecast d p es
    ∃ q g, run d strategy schedule 0 f es = some (g,predicted.2) ∧
      Result d q g ∧ Counter d g idx q.rela ∧ Related q predicted.1 ∧
      ∀ bias ops, ops.Perm q.actions →
        Loaded d g predicted.1 bias ops ∧ applied d g bias ops = applied d g bias predicted.1.actions := by
  obtain ⟨q,g,execution,ready,number,relation⟩ := simulation static r cnt es allowed strategy schedule 0
  refine ⟨q,g,execution,result static ready,number,relation,?_⟩
  intro bias ops perm
  have actual := loaded static ready bias perm
  exact ⟨relation.loaded actual, independent actual (loaded static ready bias relation.actions.symm)⟩

end Relr.Dual.Strategy
