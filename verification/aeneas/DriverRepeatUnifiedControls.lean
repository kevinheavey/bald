import DriverRepeatUnified

namespace LinkReference.Equivalence.DriverRepeatUnified.Controls
open DriverRepeatShard
open DriverRepeatCollected (Field)
open DriverDrainExtract

/-- Two indistinguishable reporters. A message search would also find
the first shard, which is the wrong source for the suffix. -/
private def report : Field := ⟨[⟨"f",.Other⟩,⟨"f",.Duplicate⟩]⟩
private def jobs : Join Nat Nat Nat Field :=
  ⟨[2,3],[4,5],[6,7],fun _ _ => report⟩
private def second : Site jobs 1 := ⟨3,5,7,rfl,rfl,rfl⟩
private def policy : DriverRepeatInstall.Drain :=
  ⟨false,4,fun l i k => if (l,i,k) = (4,1,1) then " b.o" else " a.o"⟩
private def drained := (resolve_mid_exclusions (none : Option Unit) policy.empty
  policy.limit policy.text jobs.rows).1.shard_out

theorem selected :
    jobs.rows[1]? = some report ∧
    drained[1]? = some ⟨[⟨"f a.o",.Other⟩,⟨"f b.o",.Duplicate⟩]⟩ :=
  paired second policy rfl rfl

theorem reject :
    jobs.rows[0]? = jobs.rows[1]? ∧ drained[0]? ≠ drained[1]? ∧
    drained[1]? ≠ some ⟨[⟨"f a.o",.Duplicate⟩,⟨"f b.o",.Other⟩]⟩ ∧
    ({jobs with sections := [6]}).rows[1]? = none := by
  refine ⟨rfl,?_,?_,rfl⟩
  · intro eq
    have bad := congrArg (fun x : Field => x.errors.map (·.message)) (Option.some.inj
      (show some (enrich false 4 policy.text 0 report) = some (enrich false 4 policy.text 1 report)
        from eq))
    exact absurd bad (by decide +kernel)
  · rw [selected.2]
    intro eq
    cases eq

private def view : View Nat where
  files := 2
  span i := (i+2,i+3)
  occ _ _ := some 1
  lookup _ := some 9
  got _ := some 9
  symbol _ := 1
  nameAt _ := 9

theorem occurrences :
    Member view 9 0 1 ∧ Member view 9 1 1 ∧
    ¬ Member {view with files := 1} 9 1 1 ∧
    ¬ Member {view with symbol := fun p => p.1 + 1} 9 1 1 := by
  change (∃ p ∈ [(0,2),(1,3)], p.1 = 0 ∧ 9 = 9 ∧ 1 = 1) ∧
    (∃ p ∈ [(0,2),(1,3)], p.1 = 1 ∧ 9 = 9 ∧ 1 = 1) ∧
    (¬ ∃ p ∈ [(0,2)], p.1 = 1 ∧ 9 = 9 ∧ 1 = 1) ∧
    (¬ ∃ p ∈ [(0,2),(1,3)], p.1 = 1 ∧ 9 = 9 ∧ p.1 + 1 = 1)
  simp

#print axioms selected
#print axioms reject
#print axioms occurrences
end LinkReference.Equivalence.DriverRepeatUnified.Controls
