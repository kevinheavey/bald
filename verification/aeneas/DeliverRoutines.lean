import DeliverSteps

/-! The field `routines` of `Delivered`: the pieces of `.init` and `.fini` follow each other in the order of the link. -/
open LinkReference
namespace DeliverSteps
open StoreInput BinDelivers
open BaldStage (Cargo slotted cargo Joins)

/-- Neighbours that a filter keeps have only dropped entries between them. -/
theorem filter_next {α : Type} (f : α → Bool) (xs : List α) : ∀ x ∈ (xs.filter f).zip (xs.filter f).tail,
    ∃ i j : Nat, i < j ∧ xs[i]? = some x.1 ∧ xs[j]? = some x.2 ∧ ∀ (l : Nat) z, i < l → l < j → xs[l]? = some z → f z = false := by
  induction xs with
  | nil => intro x mx; cases mx
  | cons a xs ih =>
    -- What holds for the rest holds one place further.
    have later {x : α × α} (h : x ∈ (xs.filter f).zip (xs.filter f).tail) : ∃ i j : Nat, i < j ∧ (a :: xs)[i]? = some x.1 ∧ (a :: xs)[j]? = some x.2 ∧
        ∀ (l : Nat) z, i < l → l < j → (a :: xs)[l]? = some z → f z = false := by
      obtain ⟨i,j,lt,hi,hj,free⟩ := ih x h
      refine ⟨i+1,j+1,by omega,by simpa using hi,by simpa using hj,fun l z low high at_ => ?_⟩
      obtain ⟨l,rfl⟩ : ∃ l', l = l' + 1 := ⟨l-1,by omega⟩
      exact free l z (by omega) (by omega) (by simpa using at_)
    intro x mx
    by_cases keep : f a = true
    · rw [List.filter_cons_of_pos keep,List.tail_cons] at mx
      cases rest : xs.filter f with
      | nil => rw [rest] at mx; cases mx
      | cons b bs =>
        rw [rest,List.zip_cons_cons] at mx
        rcases List.mem_cons.mp mx with rfl | mx
        · -- The first entry that the filter keeps.
          obtain ⟨before,after,eq,none_,yes,_⟩ := List.filter_eq_cons_iff.mp rest
          refine ⟨0,before.length+1,by omega,rfl,by simp [eq],fun l z low high at_ => ?_⟩
          obtain ⟨l,rfl⟩ : ∃ l', l = l' + 1 := ⟨l-1,by omega⟩
          rw [List.getElem?_cons_succ,eq,List.getElem?_append_left (by omega)] at at_
          exact Bool.eq_false_iff.mpr (none_ z (List.mem_of_getElem? at_))
        · exact later (by rw [rest]; exact mx)
    · rw [List.filter_cons_of_neg keep] at mx
      exact later mx

/-- **The field `routines` of `Delivered`**, for the inputs that the binners leave in the order of the link. -/
theorem routines_delivered {named : List Nat} {ps : List Part} {out : Nat → Nat} {meant : Place → Part} {mine : Nat → List Place}
    {tail : Nat → List Tail} {n : List Nat} (unique : (ps.map (·.block.id)).Nodup)
    (once : ∀ k, ((mine k).map meant).Nodup)
    /- All pieces of the routine meet in section `k`, and nothing else there has bytes (`Separate.routines`). -/
    (k : Nat) (home : ∀ p ∈ ps, 0 < p.size → LinkObjects.startup p.name p.flags = true → p.name = n → out p.block.id = k ∧ ∃ a ∈ mine k, meant a = p)
    (filled : ∀ a ∈ mine k, 0 < (meant a).size → meant a ∈ ps ∧ LinkObjects.startup (meant a).name (meant a).flags = true ∧ (meant a).name = n)
    (order : (mine k).Pairwise fun a c => ¬Order.before named (meant c) (meant a)) :
    ∃ qs : List Part, qs.Perm ((ps.filter fun p => LinkObjects.startup p.name p.flags && p.name == n).filter (0 < ·.size)) ∧
      qs.Pairwise (fun p q => ¬Order.before named q p) ∧ ∀ x ∈ qs.zip qs.tail,
        out x.1.block.id = out x.2.block.id ∧
          Joins (pieces meant (mine (out x.1.block.id)) (tail (out x.1.block.id))) (cargo x.1) (cargo x.2) := by
  have parts : ps.Nodup := List.Nodup.of_map _ unique
  have good : ∀ p ∈ ((mine k).map meant).filter (0 < ·.size), p ∈ ps ∧ LinkObjects.startup p.name p.flags = true ∧ p.name = n ∧ 0 < p.size := by
    intro p mp
    obtain ⟨mp,live⟩ := List.mem_filter.mp mp
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mp
    have live := of_decide_eq_true live
    exact ⟨(filled a ma live).1,(filled a ma live).2.1,(filled a ma live).2.2,live⟩
  refine ⟨((mine k).map meant).filter (0 < ·.size),?_,?_,fun x mx => ?_⟩
  · refine (List.perm_ext_iff_of_nodup ((once k).filter _) ((parts.filter _).filter _)).mpr fun p => ?_
    constructor
    · intro mp
      obtain ⟨one,two,three,four⟩ := good p mp
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨one,by rw [Bool.and_eq_true]; exact ⟨two,beq_iff_eq.mpr three⟩⟩,by simpa using four⟩
    · intro mp
      obtain ⟨mp,live⟩ := List.mem_filter.mp mp
      obtain ⟨mp,yes⟩ := List.mem_filter.mp mp
      simp only [Bool.and_eq_true,beq_iff_eq] at yes
      obtain ⟨_,a,ma,rfl⟩ := home p mp (by simpa using live) yes.1 yes.2
      exact List.mem_filter.mpr ⟨List.mem_map_of_mem ma,live⟩
  · exact (List.pairwise_map.mpr order).filter _
  · obtain ⟨i,j,lt,hi,hj,between⟩ := filter_next _ _ x mx
    have here {p : Part} (mp : p ∈ ((mine k).map meant).filter (0 < ·.size)) : out p.block.id = k := by
      obtain ⟨one,two,three,live⟩ := good p mp
      exact (home p one live two three).1
    have one := here (List.of_mem_zip mx).1
    have two := here (List.mem_of_mem_tail (List.of_mem_zip mx).2)
    refine ⟨one.trans two.symm,?_⟩
    rw [one]
    have at_ {i : Nat} (low : i < (mine k).length) :
        (pieces meant (mine k) (tail k))[i]? = (((mine k).map meant)[i]?).map cargo := by
      unfold pieces
      rw [List.getElem?_append_left (by simpa using low),List.getElem?_map,List.getElem?_map,Option.map_map]
      rfl
    have li : i < (mine k).length := by simpa using (List.getElem?_eq_some_iff.mp hi).1
    have lj : j < (mine k).length := by simpa using (List.getElem?_eq_some_iff.mp hj).1
    refine ⟨i,j,lt,by rw [at_ li,hi]; rfl,by rw [at_ lj,hj]; rfl,fun l z low high mz => ?_⟩
    rw [at_ (by omega)] at mz
    obtain ⟨p,mp,rfl⟩ := Option.map_eq_some_iff.mp mz
    have := between l p low high mp
    simpa [cargo] using this

#print axioms routines_delivered
end DeliverSteps
