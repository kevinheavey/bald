import DriverAppliedJobs
import DriverWriters
import DriverWritersPieces

/-! The content arm has two distinct orders. Validation uses file order
(ContentRanges.Apart.pairs). Publication uses job zero's FIFO history.
Keep the copy and all its edits together, but allow a permutation of jobs.
The other arms can interleave at individual store boundaries. -/
namespace DriverPcPreserve
open LinkRoutes DriverJobJoin DriverWriters

variable {J : Type} (start len : J → Nat) (payload : J → Stores)
  {checked issued : List J} {target : J} {one : Content}
  {frames tables headers : Stores} {plan : Plan} {ts : List (Option Nat)}
  {es : List Event} {b : ByteArray}

/-- The job index is permanent, even when the dynamic writer is empty.
Cancel the return and the notes from the *same* successful execution. -/
theorem inputs
    (exec : DriverAppliedJobs.applyJobs [one.inputs ++ one.notes,[],frames,tables,headers]
      (zeros plan.size) ts = some (es,b))
    (fifo : history 0 es = (issued.flatMap payload ++ one.notes).map some ++ [none]) :
    one.inputs = issued.flatMap payload := by
  have done := DriverAppliedJobs.returns exec (i := 0) (w := one.inputs ++ one.notes) rfl
  have eq := congrArg (List.filterMap id) (List.append_cancel_right (done.symm.trans fifo))
  apply List.append_cancel_right (bs := one.notes)
  simpa [List.filterMap_map,Function.comp_def] using eq

/-- Validation compares positions, not job identities. A duplicate
positive-length job cannot be dispatched twice, even with identical bytes. -/
theorem separate
    (pairs : checked.Pairwise fun a b => start a + len a ≤ start b)
    (order : checked.Perm issued)
    (locality : ∀ j ∈ checked, ∀ x ∈ payload j, start j ≤ x.1 ∧ x.1 < start j + len j)
    (member : target ∈ checked) :
    ∃ before later, issued.flatMap payload = before ++ payload target ++ later ∧
      ∀ x ∈ before ++ later, x.1 < start target ∨ start target + len target ≤ x.1 := by
  let disjoint := fun a b => start a + len a ≤ start b ∨ start b + len b ≤ start a
  have all : issued.Pairwise disjoint :=
    (pairs.imp (S := disjoint) fun h => Or.inl h).perm order fun h => Or.symm h
  obtain ⟨l,r,rfl⟩ := List.append_of_mem (order.mem_iff.mp member)
  obtain ⟨_,right,left⟩ := List.pairwise_append.mp all
  refine ⟨l.flatMap payload,r.flatMap payload,by simp,?_⟩
  intro x mx
  rw [← List.flatMap_append] at mx
  obtain ⟨j,mj,hit⟩ := List.mem_flatMap.mp mx
  have mem : j ∈ checked := order.mem_iff.mpr (by simp at mj ⊢; exact mj.imp_right Or.inr)
  obtain ⟨lo,hi⟩ := locality j mem x hit
  have d : disjoint j target := by
    rcases List.mem_append.mp mj with m | m
    · exact left j m target List.mem_cons_self
    · exact Or.symm ((List.pairwise_cons.mp right).1 j m)
  exact d.imp (Nat.lt_of_lt_of_le hi) (fun h => Nat.le_trans h lo)

private theorem copied {p i : Nat} {src : List UInt8}
    (lo : p ≤ i) (hi : i < p + src.length) : ∃ v, (i,v) ∈ emit p src := by
  induction src generalizing p with
  | nil => simp at hi; omega
  | cons a src ih =>
    by_cases eq : p = i
    · exact ⟨a,eq ▸ List.mem_cons_self⟩
    rw [List.length_cons] at hi
    obtain ⟨v,m⟩ := ih (p := p+1) (by omega) (by omega)
    exact ⟨v,List.mem_cons_of_mem _ m⟩

/-- Take the initial emit and the shifted edits of
DriverProductionPublish.contribution as a single job. The first three
results are the trace, fits and away arguments of DriverCommittedField.committed.
The last excludes even interleaved stores from the remaining groups. -/
theorem scheduled
    (facts : plan.Facts (groups one [] frames tables headers))
    (pairs : checked.Pairwise fun a b => start a + len a ≤ start b)
    (order : checked.Perm issued)
    (locality : ∀ j ∈ checked, ∀ x ∈ payload j, start j ≤ x.1 ∧ x.1 < start j + len j)
    (member : target ∈ checked)
    {src : List UInt8} {edits : Stores}
    (width : src.length = 8) (size : len target = 8)
    (job : payload target = emit (start target) src ++ edits)
    (exec : DriverAppliedJobs.applyJobs [one.inputs ++ one.notes,[],frames,tables,headers]
      (zeros plan.size) ts = some (es,b))
    (fifo : history 0 es = (issued.flatMap payload ++ one.notes).map some ++ [none]) :
    ∃ before later,
      one.inputs = before ++ (emit (start target) src ++ edits) ++ later ∧
      start target + 8 ≤ plan.size ∧
      (∀ z ∈ later, z.1 < start target ∨ start target + 8 ≤ z.1) ∧
      ∀ g, g ≠ Group.inputs → ∀ z ∈ groups one [] frames tables headers g,
        z.1 < start target ∨ start target + 8 ≤ z.1 := by
  obtain ⟨before,later,trace,away⟩ := separate start len payload pairs order locality member
  rw [job] at trace
  rw [size] at away
  have actual := (inputs payload (plan := plan) (one := one) exec fifo).trans trace
  have covers : ∀ i, start target ≤ i → i < start target + 8 → ∃ v, (i,v) ∈ one.inputs := by
    intro i lo hi
    obtain ⟨v,m⟩ := copied (src := src) lo (by rwa [width])
    exact ⟨v,by rw [actual]; simp [m]⟩
  refine ⟨before,later,actual,?_,fun z m => away z (List.mem_append_right _ m),?_⟩
  · obtain ⟨v,m⟩ := covers (start target + 7) (by omega) (by omega)
    exact facts.fits .inputs (_,v) m
  intro g ne z mz
  by_cases lo : z.1 < start target
  · exact .inl lo
  right
  apply Nat.le_of_not_gt
  intro hi
  obtain ⟨v,m⟩ := covers z.1 (by omega) hi
  exact ne (Plan.owner facts.checked (facts.owns g z mz) (facts.owns .inputs (z.1,v) m))

#print axioms separate
#print axioms scheduled
end DriverPcPreserve
