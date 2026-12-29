import DriverRepeatShard

namespace LinkReference.Equivalence.DriverRepeatShard.Controls

private def jobs : Join Nat Nat Nat Nat :=
  ⟨List.range 16,List.range 16,List.range 16,fun i t => i + t.1.1 + t.1.2 + t.2⟩

private def rows (f : Nat) := if f = 0 then [0,17,16] else [0,17]

/-- The two copies use different absolute positions, but the same
relative offset in their respective numbering slices. -/
private def worker : View Nat where
  files := 2
  span f := (1-f,1-f+1)
  occ f a := if a = 1-f then some 1 else some 2
  lookup k := if k = 17 then some 0 else none
  got p := if p.2 = 0 then some 0 else none
  symbol _ := 1
  nameAt _ := 0

private theorem laws : Laws worker rows (· != 0) id id 1 := by
  constructor
  · intro f _
    by_cases h : f = 0 <;> simp [worker,positions,rows,h,List.range'_succ]
  · intro f _ i hi j x occ atX
    simp [worker] at hi occ
    subst i
    cases occ
    have hx : x = 17 := by
      by_cases h : f = 0 <;> simp [rows,h] at atX <;> exact atX.symm
    subst x
    exact ⟨0,rfl,rfl⟩
  · intro f _ a mem
    simp [positions,worker] at mem
    have : a = 1-f := by omega
    subst a
    simp [worker]

theorem both :
    ∃ q : Site jobs 1, jobs.rows[1]? = some (q.shard jobs) ∧
      ∃ id, worker.lookup 17 = some id ∧ Member worker id 0 1 ∧ Member worker id 1 1 :=
  repeated (syms := rows) (global := (· != 0)) (hash := id) (key := id)
    (x := 17) (y := 17) jobs (fun _ _ => worker) rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun _ => laws) (fun _ => by decide)

/-- An unrelated worker is free to use the same local zero. -/
theorem wrongShard (v : View Nat) (h : Laws v rows (· != 0) id id 0) :
    ¬ Member v 0 0 1 := by
  intro bad
  have route := (bad.only h (x := 17) rfl).1
  cases route

theorem truncated :
    jobs.rows[1]? = some 4 ∧ {jobs with sections := [0]}.rows[1]? = none := by decide

/-- Changing only the second local ID contradicts readback. -/
theorem stale :
    ¬ Laws {worker with nameAt := fun p => p.1} rows (· != 0) id id 1 := by
  intro h
  have bad := (h.readback 1 (by decide) 0 (by decide)).2
  cases bad

theorem omitted :
    ¬ Laws {worker with span := fun _ => (3,3)} rows (· != 0) id id 1 := by
  intro h
  have bad := h.scatter 1 (by decide)
  cases bad

#print axioms both
#print axioms wrongShard
#print axioms truncated
#print axioms stale
#print axioms omitted
end LinkReference.Equivalence.DriverRepeatShard.Controls
