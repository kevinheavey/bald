import LinkArchiveInput

/-! Replay promotions in the dense state array at the zero-based
slot of each successful probe. Regular definitions absent from the
archive have no cell. Padding slots never acquire another name. -/
open Aeneas Aeneas.Std Result ArchiveProbe LinkResolve
open bald_resolve_lazy_table LinkReference.Selection
namespace LinkReference.Archive
set_option maxHeartbeats 4000000

abbrev State := List Definition

def states (t : Catalog) : State := List.replicate t.capacity .None

def update (f : Hashes) (table : LazyTable) (s : State) (x : Defn) : Result State := do
  let key ← probeKey f table x.key
  match key with
  | none => ok s
  | some n =>
    if n.val = 0 then fail .panic
    else
      match s[n.val-1]? with
      | none => fail .arrayOutOfBounds
      | some old =>
        let v ← publish old (strength x)
        ok (s.set (n.val-1) v)

def record (f : Hashes) (table : LazyTable) (s : State) : List Defn → Result State
  | [] => ok s
  | x :: xs => do
    let next ← update f table s x
    record f table next xs

structure Mirrors (i : Input) (f : Hashes) (t : Catalog) (s : State) (m : Table) : Prop where
  size : s.length = t.capacity
  cell : ∀ k, uses i k → ∀ n, t.id f k = some n → s[n.val-1]? = some (m k)

variable {i : Input} {f : Hashes} {t : Catalog} {table : LazyTable} {s : State}
    {m m' : Table} {x : Defn} {xs : List Defn}

theorem start (i : Input) (f : Hashes) (fit : t.Fits) :
    Mirrors i f t (states t) Selection.empty where
  size := List.length_replicate
  cell := by
    intro k _ n hit
    obtain ⟨lo,hi⟩ := fit.slot hit
    have inside : n.val-1 < t.capacity := by omega
    simp [states,Selection.empty,inside]

theorem Mirrors.updateAt (rep : Mirrors i f t s m) (clear : Unambiguous i f)
    (fit : t.Fits) (built : t.Built table) (mem : uses i x.key)
    {v : Definition} (step : publish (m x.key) (strength x) = ok v) :
    ∃ out, update f table s x = ok out ∧
      Mirrors i f t out (fun k => if k = x.key then v else m k) := by
  rw [update,fit.probe built,bind_ok]
  cases find : t.id f x.key with
  | none =>
    refine ⟨s,rfl,rep.size,?_⟩
    intro k used n hit
    have ne : k ≠ x.key := fun eq => by subst k; rw [find] at hit; contradiction
    rw [ite_eq_right ne]
    exact rep.cell k used n hit
  | some n =>
    obtain ⟨lo,hi⟩ := fit.slot find
    have inside : n.val-1 < s.length := by rw [rep.size]; omega
    refine ⟨s.set (n.val-1) v,?_,by rw [List.length_set,rep.size],?_⟩
    · simp only [ite_eq_right lo.ne',rep.cell _ mem _ find,step,bind_ok]
    intro k used p hit
    by_cases same : k = x.key
    · subst k
      rw [find] at hit
      cases hit
      rw [ite_eq_left rfl,List.getElem?_set_self inside]
    · have different : n.val-1 ≠ p.val-1 := by
        intro eq
        have lower := (fit.slot hit).1
        have id : p = n := UScalar.eq_of_val_eq (by omega)
        subst p
        exact same (clear.same fit used mem hit find)
      rw [ite_eq_right same,List.getElem?_set_ne different]
      exact rep.cell k used p hit

theorem Mirrors.recorded (rep : Mirrors i f t s m) (clear : Unambiguous i f)
    (fit : t.Fits) (built : t.Built table) (source : ∀ x ∈ xs, uses i x.key)
    (run : Selection.insert m xs = ok m') :
    ∃ out, record f table s xs = ok out ∧ Mirrors i f t out m' := by
  induction xs generalizing s m with
  | nil =>
    rw [Selection.insert,Result.ok.injEq] at run
    exact ⟨s,rfl,run ▸ rep⟩
  | cons x xs ih =>
    obtain ⟨v,call,_⟩ := published (m x.key) (strength x)
    obtain ⟨mid,put,next⟩ := rep.updateAt clear fit built (source x (by simp)) call
    rw [Selection.insert,call,bind_ok] at run
    obtain ⟨out,tail,endState⟩ := ih next (fun y h => source y (List.mem_cons_of_mem _ h)) run
    exact ⟨out,by rw [record,put,bind_ok,tail],endState⟩

end LinkReference.Archive
