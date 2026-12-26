import DeliverSteps
import RowFollows

/-! Match the IDs recorded before GC to the names of the parts still in an ordinary job.
The two decodes need not give the same labels or relocations to a section. -/
open LinkObjects LinkReference
namespace RowFollows

/-- A well-formed constructor spelling that collects into an array belongs to its family.
GNU also collects malformed suffixes, which the reference priority parser rejects. -/
theorem array_name {a : List Nat} (numbered : Order.numbered a = true) (f : LinkArrays.Family) :
    LinkArrays.canonical a = f.name ↔ Named.outputName a = f.name := by
  unfold LinkArrays.canonical LinkArrays.rename
  cases h : LinkArrays.family a with
  | some k => rw [DeliverSteps.family_output h]; rfl
  | none =>
    have plain : ∀ k : LinkArrays.Family, a ≠ k.name := by
      rintro k rfl
      cases k <;> contradiction
    change a = f.name ↔ _
    refine iff_of_false (plain f) fun eq => ?_
    unfold Named.outputName at eq
    cases found : Named.collector a with
    | none => rw [found] at eq; exact plain f eq
    | some r =>
      rw [found] at eq
      change LinkReserved.ascii r.name = f.name at eq
      have table : ∀ r ∈ Named.collected, ∀ k ∈ [LinkArrays.Family.init,.fini,.preinit],
          LinkReserved.ascii r.name = k.name →
          r.alone = [] ∧ r.starts = [] ∧ ∀ x ∈ r.names,
            (LinkArrays.family (LinkReserved.ascii x)).isSome = true ∧
            x ++ "." ∈ [".init_array.",".fini_array.",".ctors.",".dtors."] := by decide +kernel
      have member : f ∈ [LinkArrays.Family.init,.fini,.preinit] := by cases f <;> simp
      unfold Named.collector at found
      obtain ⟨alone,starts,names⟩ := table r (List.mem_of_find?_eq_some found) f member eq
      have yes := List.find?_some found
      simp only [alone,starts,List.any_nil,Bool.or_false,List.any_eq_true,Bool.or_eq_true,beq_iff_eq] at yes
      obtain ⟨x,mx,same | pre⟩ := yes
      · rw [same] at h
        have some_ := (names x mx).1
        rw [h] at some_
        cases some_
      · simp only [Order.numbered,h,Option.isSome_none,Bool.or_false,List.all_eq_true] at numbered
        have no := numbered _ (names x mx).2
        rw [pre] at no
        cases no

/-- Filtering the unframed job gives the very list used by Named.Spans on the original job. -/
theorem unframed_inputs {j : Job} {ids : List Nat}
    (records : ∀ p ∈ j.parts, p.block.unwind = true → p.block.id ∉ ids) :
    ((Named.unframed j).parts.filter fun p => ids.contains p.block.id) =
      (j.parts.filter fun p => ids.contains p.block.id) := by
  unfold Named.unframed
  dsimp only
  rw [List.filter_filter]
  apply List.filter_congr
  intro p mp
  cases h : p.block.unwind with
  | false => simp
  | true => simp [records p mp h]

/-- The spelling of a requested section is either a C identifier or a canonical array
name. The array input can itself have a suffix or a legacy name. -/
theorem request_name {opt : LinkOptions} {i : LinkResolve.Input} {ps : List Part}
    {e : SectionBounds.Edge} (request : e ∈ SectionBounds.requests opt i ps) :
    sectionIdentifier e.secName = true ∨ ∃ f : LinkArrays.Family, e.secName = f.name := by
  unfold SectionBounds.requests at request
  obtain ⟨here,_⟩ := List.mem_filter.mp request
  obtain ⟨n,mn,here⟩ := List.mem_flatMap.mp here
  obtain ⟨stop,_,made⟩ := List.mem_filterMap.mp here
  obtain ⟨source,named⟩ := List.mem_filter.mp (List.mem_eraseDups.mp mn)
  unfold SectionBounds.edge at made
  dsimp only at made
  split at made
  · cases made
    change sectionIdentifier n = true ∨ ∃ f : LinkArrays.Family, n = f.name
    simp only [SectionBounds.named,Bool.or_eq_true] at named
    rcases named with c | array
    · exact .inl c
    right
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp source
    simp only [Function.comp_apply,LinkArrays.canonical,LinkArrays.rename] at array ⊢
    cases h : LinkArrays.family p.name with
    | none =>
      rw [h] at array
      change (LinkArrays.family p.name).isSome = true at array
      rw [h] at array
      cases array
    | some f => exact ⟨f,rfl⟩
  · cases made

#print axioms request_name
#print axioms array_name
#print axioms unframed_inputs
end RowFollows
