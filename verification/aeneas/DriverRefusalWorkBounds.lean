import DriverRefusalWorkOne

/-! Why the previous all-appended-rows handoff cannot be used with
the GNU cursor. The very same settled vector contains a new _end. -/
open Aeneas Aeneas.Std Result BindFinish DriverResolvedStrong
namespace LinkReference.Equivalence.DriverRefusalWork
open DriverProductionRefusal DriverDiagClosed DriverRefusalWeak
open bald_resolve_walk (places)
open bald_undefined_diagnose
open bald_resolve_assign (Three)
open private occurrence from BindVisits
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {α δ ρ σ : Type} [SharedTypes.Foreign α] [Foreign δ]
  [bald_resolve_walk.Foreign ρ] [bald_resolve_assign.Foreign σ]
  {p : BaldStage.Program α} {j : Job δ} {b : Batch ρ p}

/-- Every old name came from a real input row. _end can only be new. -/
theorem newEnd (x : Pair b) (t : DriverRefusalWeak.Tables σ b j)
    (routed : ∀ sh n h, b.shown sh n = some h → sh < 16) :
    ∃ i, t.look t.final (LinkReserved.ascii "_end") = some i ∧
      t.before.length ≤ i ∧ i < j.res.globals.val.length := by
  obtain ⟨_,found,_,_⟩ := t.done.own rfl (LinkReserved.ascii "_end") (by unfold Three; decide)
  obtain ⟨i,num,slot⟩ := Option.bind_eq_some_iff.mp found
  refine ⟨i,num,?_,by rw [t.same.size,t.carried.size]; exact (List.getElem?_eq_some_iff.mp slot).1⟩
  by_contra! old
  have atA := List.getElem?_eq_getElem old
  have prev := (t.tabled _ _).mpr ⟨_,atA,rfl⟩
  obtain ⟨_,r1,n1⟩ := (t.done.tabled _ _).mp (t.done.numbers _ _ prev)
  obtain ⟨_,r2,n2⟩ := (t.done.tabled _ _).mp num
  cases Option.some.inj (r1.symm.trans r2)
  have named := n1.symm.trans n2
  obtain ⟨sh,k,h,eq,hg⟩ := t.joined.all _ _ atA
  have lt := routed _ _ _ hg
  obtain ⟨_,slot',_,_,sp,_⟩ := t.joined.placed _ _ _ hg
  rw [← eq] at slot'
  cases Option.some.inj (slot'.symm.trans atA)
  obtain ⟨q,place,_,bytes⟩ := (b.job _ lt).reached.called _ _ hg
  obtain ⟨f,mem,spot⟩ := List.mem_flatMap.mp place
  have ltF := List.mem_range.mp mem
  obtain ⟨_,z,src,glob,_,text⟩ := occurrence (b.occurs _ lt) ltF spot
  have outside : z.name ≠ LinkReserved.ascii "_end" := by
    rcases x.all _ _ z ⟨ltF,src,glob⟩ with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> decide
  exact outside (text.symm.trans (bytes.symm.trans (sp.symm.trans named)))

theorem excludesExpanded {β : Type} [bald_resolve_shard_state.Foreign β]
    {tables : List (DriverProductionEligibility.ShardTable β)} {out lists}
    (x : Pair b) (t : DriverRefusalWeak.Tables σ b j)
    (routed : ∀ sh n h, b.shown sh n = some h → sh < 16)
    (ids : Rest j t.before.length tables out lists) :
    ¬ Gathered j t.before.length tables out lists := by
  intro old
  have len := congrArg List.length (ids.indices.symm.trans old.indices)
  simp only [List.length_append,List.length_range'] at len
  obtain ⟨_,_,lower,upper⟩ := newEnd x t routed
  omega

#print axioms newEnd
#print axioms excludesExpanded
end LinkReference.Equivalence.DriverRefusalWork
