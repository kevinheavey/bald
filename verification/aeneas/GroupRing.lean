import GcMark
import Straight
import LoopRounds
import Mathlib.Logic.Relation

/-! A COMDAT group stays or goes as a whole. GC stores each group as a ring: the word of a
member holds the next one. The words of other sections hold the largest number. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure bald_gc_state
open bald_input_types (SectionId ObjectFile ComdatGroup)
namespace GroupRingProofs
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ]

/-- The next member of a group, round its end. -/
def after (members : List SectionId) (i : Nat) (h : i < members.length) : SectionId :=
  members[(i+1) % members.length]'(Nat.mod_lt _ (by omega))

/-- One group is linked, and the other words keep their values. -/
structure Linked (members : List SectionId) (old new : List Std.U32) : Prop where
  length : new.length = old.length
  ring : ∀ i (h : i < members.length), new[members[i].val]? = some (after members i h)
  rest : ∀ j, (∀ m ∈ members, m.val ≠ j) → new[j]? = old[j]?

private theorem put {T : Type} (x : T) : ∀ (l : List T) (i : Nat), l.set_opt i (some x) = l.set i x
  | [],i => by simp
  | y :: l,0 => by simp
  | y :: l,i+1 => by simp [List.set_opt,put x l i]

private theorem get_mut_exact (s : Slice Std.U32) (i : Std.Usize) (h : i.val < s.val.length) : ∃ back,
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) s i = ok (some s.val[i.val],back) ∧
      ∀ x, (back (some x)).val = s.val.set i.val x := by
  refine ⟨s.set_opt i,?_,fun x => by simp [Slice.set_opt,put]⟩
  simp [core.slice.Slice.get_mut,h]

theorem members_exact (next : Slice Std.U32) (members : Slice SectionId) (distinct : members.val.Nodup)
    (inside : ∀ m ∈ members.val, m.val < next.val.length) :
    ∃ next', link_members next members = ok next' ∧ Linked members.val next.val next'.val := by
  suffices goal : ∀ (rest : List SectionId) (i : Std.Usize) (now : Slice Std.U32), members.val.drop i.val = rest → i.val ≤ members.val.length →
      now.val.length = next.val.length →
      (∀ k (h : k < members.val.length), k < i.val → now.val[members.val[k].val]? = some (after members.val k h)) →
      (∀ j, (∀ m ∈ members.val.take i.val, m.val ≠ j) → now.val[j]? = next.val[j]?) →
      ∃ next', link_members_loop ⟨⟨members,i.val⟩,i⟩ now members = ok next' ∧ Linked members.val next.val next'.val by
    obtain ⟨next',run,linked⟩ := goal members.val 0#usize next (by simp) (by simp) rfl (by simp) (by simp)
    refine ⟨next',?_,linked⟩
    rw [← run]
    simp [link_members,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default]
  intro rest
  induction rest with
  | nil =>
    intro i now start le length ring rest
    have past := List.drop_eq_nil_iff.mp start
    refine ⟨now,LoopRounds.last ?_,length,fun k h => ring k h (by omega),fun j h => rest j (by rwa [List.take_of_length_le past])⟩
    have none_ : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter SectionId)
        ⟨⟨members,i.val⟩,i⟩ = ok (none,⟨⟨members,i.val⟩,i⟩) := by
      unfold core.iter.adapters.enumerate.IteratorEnumerate.next
      exact (Straight.pass (LoopRounds.noItem members i.val start) _).trans rfl
    simp [link_members_loop.body,none_]
  | cons m tail ih =>
    intro i now start le length ring rest
    obtain ⟨item,start',mem⟩ := LoopRounds.item members i.val m tail start
    have here : i.val < members.val.length := by
      by_contra out
      rw [List.drop_eq_nil_of_le (by omega)] at start
      cases start
    have at_ : members.val[i.val] = m := by
      rw [List.drop_eq_getElem_cons here,List.cons.injEq] at start
      exact start.1
    obtain ⟨n,sum,wraps,is⟩ := Straight.plusSize i 1#usize (by have := members.property; simp; omega)
    have is : n.val = i.val + 1 := by rw [is]; rfl
    have next_ : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter SectionId)
        ⟨⟨members,i.val⟩,i⟩ = ok (some (i,m),⟨⟨members,n.val⟩,n⟩) := by
      unfold core.iter.adapters.enumerate.IteratorEnumerate.next
      refine (Straight.pass item _).trans ?_
      simp only [sum,bind_ok,is]
      rfl
    have wide : (UScalar.cast .Usize m : Std.Usize).val = m.val := by simp
    obtain ⟨back,slot,puts⟩ := get_mut_exact now (UScalar.cast .Usize m) (by rw [wide,length]; exact inside m mem)
    obtain ⟨r,rem,r_is⟩ := Straight.result (Usize.rem_spec n (y := Slice.len members) (by change members.val.length ≠ 0; omega))
    have r_is : r.val = (i.val + 1) % members.val.length := by rw [← is]; exact r_is
    obtain ⟨value,read,value_is⟩ := Straight.result (Slice.index_usize_spec members r (by rw [r_is]; exact Nat.mod_lt _ (by omega)))
    have value_is : value = after members.val i.val here := by rw [value_is]; simp only [after,r_is]
    have stored : (back (some value)).val = now.val.set m.val value := by rw [puts,wide]
    obtain ⟨next',run,linked⟩ := ih n (back (some value)) (by rw [is]; exact start') (by omega) (by rw [stored,List.length_set,length])
      (by
        intro k h small
        rw [stored]
        by_cases same : k = i.val
        · subst same
          rw [at_,List.getElem?_set_self (by rw [length]; exact inside m mem),value_is]
        · have other : m.val ≠ members.val[k].val := by
            intro e
            have : members.val[i.val] = members.val[k] := by rw [at_]; exact UScalar.eq_of_val_eq e
            exact same ((List.Nodup.getElem_inj_iff distinct).mp this).symm
          rw [List.getElem?_set_ne other]
          exact ring k h (by omega))
      (by
        intro j h
        rw [is,List.take_add_one,List.getElem?_eq_getElem here,Option.toList_some,at_] at h
        rw [stored,List.getElem?_set_ne (h m (by simp))]
        exact rest j fun x hx => h x (by simp [hx]))
    refine ⟨next',?_,linked⟩
    unfold link_members_loop at run ⊢
    refine (LoopRounds.more ?_).trans run
    unfold link_members_loop.body
    refine (Straight.pass next_ _).trans ?_
    simp only [uncurry,bald_input_types.SectionId.index,bind_ok]
    refine (Straight.pass slot _).trans ?_
    simp only [uncurry,sum,wraps,lift,bind_ok,rem,read,bald_input_types.SectionId.get]

/-- Following the ring from any member visits every member. -/
theorem visits (members : List SectionId) (old new : List Std.U32) (linked : Linked members old new) (a b : SectionId)
    (ha : a ∈ members) (hb : b ∈ members) : Relation.ReflTransGen (fun x y : SectionId => new[x.val]? = some y) a b := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hb
  have walk : ∀ k, Relation.ReflTransGen (fun x y : SectionId => new[x.val]? = some y) members[i]
      (members[(i+k) % members.length]'(Nat.mod_lt _ (by omega))) := by
    intro k
    induction k with
    | zero => simp only [Nat.add_zero,Nat.mod_eq_of_lt hi]; exact .refl
    | succ k ih =>
      refine ih.tail ?_
      have := linked.ring _ (Nat.mod_lt (i+k) (by omega : 0 < members.length))
      simp only [after,Nat.mod_add_mod] at this
      exact this
  have := walk (members.length - i + j)
  simpa [show i + (members.length - i + j) = members.length + j by omega,Nat.mod_eq_of_lt hj] using this

/-- What the ring of a file says, if no section is in two groups. -/
structure Rings (groups : List (List SectionId)) (ring : List Std.U32) : Prop where
  linked : ∀ g ∈ groups, ∀ i (h : i < g.length), ring[g[i].val]? = some (after g i h)
  alone : ∀ j n, (∀ g ∈ groups, ∀ m ∈ g, m.val ≠ j) → ring[j]? = some n → n = core.num.U32.MAX

private theorem groups_exact (groups : Slice ComdatGroup) :
    ∀ (rest : List ComdatGroup) (i : Nat) (now : alloc.vec.Vec Std.U32), groups.val.drop i = rest →
      (rest.map (·.members.val)).flatten.Nodup → (∀ g ∈ rest, ∀ m ∈ g.members.val, m.val < now.val.length) →
      ∃ ring, group_ring_loop ⟨groups,i⟩ now = ok ring ∧
        (∀ g ∈ rest, ∀ k (h : k < g.members.val.length), ring.val[g.members.val[k].val]? = some (after g.members.val k h)) ∧
        ∀ j, (∀ g ∈ rest, ∀ m ∈ g.members.val, m.val ≠ j) → ring.val[j]? = now.val[j]? := by
  intro rest
  induction rest with
  | nil =>
    intro i now start _ _
    refine ⟨now,LoopRounds.last ?_,by simp,by simp⟩
    simp [group_ring_loop.body,LoopRounds.noItem groups i start]
  | cons g rest ih =>
    intro i now start distinct inside
    obtain ⟨item,start,-⟩ := LoopRounds.item groups i g rest start
    simp only [List.map_cons,List.flatten_cons] at distinct
    obtain ⟨own,later,apart⟩ := List.nodup_append.mp distinct
    obtain ⟨linked,run,shape⟩ := members_exact now.slice g.members own (inside g (by simp))
    obtain ⟨ring,walk,ringed,kept⟩ := ih (i+1) ⟨linked⟩ start later (by
      intro h hh m hm
      have : (⟨linked⟩ : alloc.vec.Vec Std.U32).val.length = now.val.length := shape.length
      rw [this]
      exact inside h (List.mem_cons_of_mem _ hh) m hm)
    have others : ∀ m ∈ g.members.val, ∀ h ∈ rest, ∀ x ∈ h.members.val, x.val ≠ m.val := by
      intro m hm h hh x hx e
      refine apart m hm x ?_ (UScalar.eq_of_val_eq e.symm)
      exact List.mem_flatten.mpr ⟨h.members.val,List.mem_map.mpr ⟨h,hh,rfl⟩,hx⟩
    refine ⟨ring,?_,?_,?_⟩
    · unfold group_ring_loop at walk ⊢
      refine (LoopRounds.more ?_).trans walk
      simp only [group_ring_loop.body,item,bind_ok,uncurry,alloc.vec.Vec.deref_mut,lift,run]
    · intro h hh k hk
      rcases List.mem_cons.mp hh with rfl | hh
      · rw [kept _ (others _ (List.getElem_mem hk))]
        exact shape.ring k hk
      · exact ringed h hh k hk
    · intro j hj
      rw [kept j fun h hh => hj h (List.mem_cons_of_mem _ hh)]
      exact shape.rest j (hj g (by simp))

theorem ring_exact (obj : ObjectFile (σ := σ)) (distinct : (obj.comdat_groups.val.map (·.members.val)).flatten.Nodup)
    (inside : ∀ g ∈ obj.comdat_groups.val, ∀ m ∈ g.members.val, m.val < obj.sections.val.length) :
    ∃ ring, group_ring obj = ok ring ∧
      Rings (obj.comdat_groups.val.map (·.members.val)) (alloc.vec.Vec.val ring) := by
  have mapped {P : List SectionId → Prop} (h : ∀ g ∈ obj.comdat_groups.val, P g.members.val) :
      ∀ g ∈ obj.comdat_groups.val.map (·.members.val), P g := by simpa using h
  unfold group_ring
  by_cases none_ : obj.comdat_groups.val = []
  · refine ⟨alloc.vec.Vec.new Std.U32,by simp [core.slice.Slice.is_empty,none_],by simp [none_],?_⟩
    intro j n _ h
    simp [alloc.vec.Vec.new] at h
  · obtain ⟨start,fill,same⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneU32 core.num.U32.MAX (Slice.len obj.sections)
      (by simp))
    have same : start.val = List.replicate obj.sections.val.length core.num.U32.MAX := same.1
    obtain ⟨ring,run,ringed,kept⟩ := groups_exact obj.comdat_groups obj.comdat_groups.val 0 start rfl distinct
      (by rw [same,List.length_replicate]; exact inside)
    refine ⟨ring,?_,mapped ringed,?_⟩
    · simp only [core.slice.Slice.is_empty,Slice.length,List.length_eq_zero_iff,none_,decide_false,bind_ok,Bool.false_eq_true,ite_false,
        fill,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter,run]
    · intro j n outside h
      rw [kept j fun g hg => outside g.members.val (List.mem_map.mpr ⟨g,hg,rfl⟩),same] at h
      exact (List.eq_of_mem_replicate (List.mem_of_getElem? h))

#print axioms members_exact
#print axioms ring_exact
#print axioms visits
end GroupRingProofs
