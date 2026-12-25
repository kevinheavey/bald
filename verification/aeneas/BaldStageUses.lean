import BaldStageSited
import LiveSources
import BaldJoinLayout

/-! Names that a program uses. The reference takes a name without a definition as zero only
if a linker would not define it itself. A definition outside of all sections has its own value
as its address. -/
namespace BaldStage
open LinkObjects LinkPlan LinkReference LinkResolve

/-- A live field that uses a name without a definition uses it weakly, and the name is not one that
linkers define. -/
theorem Scanned.ordinary {t : Target} (scanned : Scanned t) (sited : Sited t) {n : List Nat} (small : ∀ c ∈ n, c < 256)
    (uses : t.Uses n) (missing : oracle t.job.source.input (key n) = none) : LinkReserved.ordinary n = true := by
  obtain ⟨p,mp,x,mx,named⟩ := uses
  have mem : x ∈ sites t.all.source (oracle t.job.source.input) := by
    rw [all_sites sited]
    exact List.mem_flatMap.mpr ⟨p,mp,mx⟩
  have covered := scanned.covered
  unfold covers at covered
  have here := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp covered).2 x mem
  simp only [named,missing,Bool.and_eq_true] at here
  obtain ⟨n',same,ordinary,bytes⟩ := sited.weakly p mp x mx here.2.2.1
  rw [named] at same
  exact key_unique small bytes (Option.some.inj same) ▸ ordinary

/-- The definition of a name that a live field uses has a place in the layout. -/
theorem Scanned.placed {t : Target} (scanned : Scanned t) (sited : Sited t) {n : List Nat} (uses : t.Uses n) {c : Defn}
    (found : oracle t.job.source.input (key n) = some c) :
    (∃ p ∈ t.job.parts ++ t.tls, p.block.id = c.sectionId) ∨ c.sectionId ∈ t.job.absoluteIds := by
  obtain ⟨p,mp,x,mx,named⟩ := uses
  have mem : x ∈ sites t.all.source (oracle t.job.source.input) := by
    rw [all_sites sited]
    exact List.mem_flatMap.mpr ⟨p,mp,mx⟩
  have covered := scanned.covered
  unfold covers at covered
  have here := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp covered).2 x mem
  simp only [named,found,Bool.and_eq_true,List.contains_iff_mem] at here
  have ids := here.2.2
  rw [blank_id] at ids
  rcases List.mem_append.mp ids with part | absolute
  · obtain ⟨q,mq,own⟩ := List.mem_map.mp part
    exact .inl ⟨q,mq,own⟩
  · exact .inr absolute

/-- The definition has a place in the program, or it is a constant. -/
def Target.Has (t : Target) (c : Defn) : Prop := (∃ p ∈ t.job.parts ++ t.tls, p.block.id = c.sectionId) ∨ c.sectionId ∈ t.job.absoluteIds

/-- A definition with a place is in no section that the program cannot have. -/
theorem has_place {d : Demand} {t : Target} (h : Selects d t) {opt i ps} (decoded : Decoded d opt i ps)
    (input : t.job.source.input = i) (inside : ∀ p ∈ t.job.parts ++ t.tls, p ∈ ps) {k : Nat} {c : Defn} (has_ : t.Has c)
    (win : oracle i k = some c) : ¬Unplaced i ps c := by
  intro bad
  obtain ⟨arc,gc,opt',j,members,ok,kept,_,same⟩ := of_command h
  obtain ⟨⟨i',ps',xs⟩,read,pick⟩ := bind_read ok
  have pick := Targets.chosen pick
  obtain ⟨arc',xs',members',read'⟩ := decoded
  cases members.symm.trans members'
  have made := Targets.read (reading_static d) read'
  obtain rfl : i' = i := pick.input.symm.trans (same.symm.trans input)
  rcases has_ with ⟨p,mp,own⟩ | constant
  · rcases bad with lost | ⟨_,_,away⟩
    · -- A lost section would lead to one that the reference refuses.
      have none_ {id} (lost : Lost i' ps id) : ∀ p ∈ j.parts, p.block.id ≠ id := by
        induction lost with
        | group mem => exact fun p mp eq => pick.survives p mp (eq ▸ mem)
        | follower mq link _ ih =>
          intro p mp eq
          rw [Targets.same_order (reading_static d) read' read mq (pick.parts.subset mp) eq.symm] at link
          obtain ⟨q,here,id⟩ := pick.owners p mp _ link
          exact ih q here id
        | orphan mq link away =>
          intro p mp eq
          rw [Targets.same_order (reading_static d) read' read mq (pick.parts.subset mp) eq.symm] at link
          obtain ⟨q,here,id⟩ := pick.owners p mp _ link
          -- The owner is a section of a file, so it is a part for the other options too.
          have own : q.block.id % LinkIndex.stride ≠ inputCommon := by
            rcases Sources.part_source (reading_static d) read p (pick.parts.subset mp) with ⟨c,_,rfl⟩ | ⟨idx,b,f,s,_,from_⟩
            · cases link
            rw [from_.order,orderedOwner] at link
            split at link
            · cases link
            · rename_i flag
              have few := (tables from_.read).2.1
              have low := from_.owned (fun none_ => flag (by simp [none_]))
              rw [id,← Option.some.inj link]
              unfold LinkIndex.stride inputCommon
              omega
          obtain ⟨o,mo,same⟩ := Targets.same_place (reading_static d) read' read (pick.parts.subset here) (pick.objects q here) own
          exact away o mo (by rw [same]; exact id)
      exact none_ lost p (kept p mp) own
    · exact away p (inside p mp) own
  · have number := constant_ids h _ constant
    rcases bad with lost | ⟨low,zero,_⟩
    · generalize id : c.sectionId = k at lost
      cases lost with
      | group mem =>
        refine Targets.winner_survives win ?_ (id ▸ mem)
        rcases number with zero | abs
        · rw [zero]; decide
        · rw [abs]; decide
      | follower mq | orphan mq =>
        obtain ⟨some_,other⟩ := (made.parts _ mq).1
        rw [id] at number
        exact number.elim some_ other
    · rcases number with none_ | abs
      · exact zero none_
      · rw [abs] at low
        exact absurd low (by decide)

/-- A program has no field that leads to a definition in a section that cannot be in it. -/
theorem usable {d : Demand} {t : Target} (h : Selects d t) (scanned : Scanned t) {opt i ps} (decoded : Decoded d opt i ps)
    (input : t.job.source.input = i) (inside : ∀ p ∈ t.job.parts ++ t.tls, p ∈ ps) :
    ∀ n c, t.Uses n → oracle i (key n) = some c → ¬Unplaced i ps c := fun _ _ uses win =>
  has_place h decoded input inside (scanned.placed (sited h) uses (input ▸ win)) win

variable {σ : Type} [bald_output_apply_types.Foreign σ] {s : Sections} {m : Match} {b : Binding σ} {a : Addresses} {t : Target}
  {g : Plan}

/-- Dividing sections adds no place for constants. -/
theorem cut_absolute (sited : Sited t) (merged : Merged s m b t g) : (g.cut t).absoluteIds = t.job.absoluteIds := by
  have absolute : (Named.store t.job g.stored).absoluteIds = t.job.absoluteIds := by
    unfold Named.store; split <;> rfl
  have input : (Named.store t.job g.stored).source.input = t.job.source.input := by
    unfold Named.store; split <;> rfl
  unfold Plan.cut Frames.Audit.cut
  split
  · exact absolute
  rename_i some_
  rw [← absolute]
  have divides := merged.divides.resolve_left (by simpa using some_)
  have first : ((Entities.lower (Named.store t.job g.stored) g.entries).source.input.regular.head?.any
      fun o => o.defs.any (·.sectionId == 0)) =
      ((Named.store t.job g.stored).source.input.regular.head?.any fun o => o.defs.any (·.sectionId == 0)) := by
    rw [← Entities.select_head (Named.store t.job g.stored).source.input]
    change ((select (Named.store t.job g.stored).source.input ++ [_]).head?.any _) = _
    cases h : select (Named.store t.job g.stored).source.input with
    | cons o os => rfl
    | nil =>
      obtain ⟨e,es,eq⟩ := List.exists_cons_of_ne_nil (show g.entries ≠ [] by simpa using some_)
      obtain ⟨_,p,mp,_⟩ := divides.2.1 e (by simp [eq])
      rw [store_parts] at mp
      obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mp
      have here := sited.chosen q (List.mem_append_left _ mq)
      simp only [LinkPlan.belongs,decide_eq_true_eq] at here
      rw [← input,h] at here
      exact absurd here.1 List.not_mem_nil
  unfold Job.absoluteIds Job.assignmentIds
  rw [first]
  rfl

/-- A definition outside of all sections has its own value as its address. -/
theorem address_constant (sited : Sited t) (scanned : Scanned t) (merged : Merged s m b t g) {c : Defn}
    (outside : c.sectionId ∈ t.job.absoluteIds) {n : Nat} (gives : g.address (g.layout a t) c = some n) : n = c.value := by
  have whole : Entities.divided g.entries c.sectionId = false := by
    refine Bool.eq_false_iff.mpr fun split => ?_
    obtain ⟨e,me,own⟩ := List.any_eq_true.mp split
    rcases merged.divides with none_ | divides
    · rw [none_] at me; cases me
    obtain ⟨_,p,mp,owner,_⟩ := divides.2.1 e me
    rw [store_parts] at mp
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mp
    have unique := job_unique (all_unique scanned.covered)
    refine (List.nodup_append.mp unique).2.2 _ (List.mem_map_of_mem mq) _ outside ?_
    rw [← beq_iff_eq.mp own,owner,stored_id]
  unfold Plan.address at gives
  rw [whole] at gives
  simp only [Bool.false_eq_true,ite_false] at gives
  split at gives
  · rw [← Option.some.inj gives,LinkPlan.target,at_absolute merged (cut_absolute sited merged ▸ outside)]
    exact Nat.zero_add _
  · cases gives

#print axioms Scanned.ordinary
#print axioms Scanned.placed
#print axioms address_constant
#print axioms usable
end BaldStage
