import MachoRows
import IteratorStream

/-! Atoms that share the bytes of another: `place_folded` gives each the place of its representative, and `place_within` moves those that are a part of it. -/
open Aeneas Aeneas.Std Result bald_macho_section_merge
open LoopInverse (step got)
open IteratorStream (Reads)
open bald_macho_ids (AtomId)
namespace MachoFolded
set_option linter.unusedSimpArgs false

/-- Where an atom is. -/
def spot (p : bald_macho_core.MachoPlacements) (a : AtomId) : Option bald_macho_core.Placement := MachoRows.look p a.object.val a.section.val

theorem set_spot {p p' : bald_macho_core.MachoPlacements} {a : AtomId} {v} (run : bald_macho_core.MachoPlacements.set p a v = ok p') :
    spot p' a = v ∧ ∀ b, b ≠ a → spot p' b = spot p b := by
  have is := MachoRows.set_is run
  refine ⟨by rw [spot,is,ite_eq_left ⟨rfl,rfl⟩],fun b ne => ?_⟩
  rw [spot,is,ite_eq_right fun h => ne ?_]; · rfl
  obtain ⟨x,y⟩ := a
  obtain ⟨u,v⟩ := b
  exact congrArg₂ AtomId.mk (UScalar.eq_of_val_eq h.1) (UScalar.eq_of_val_eq h.2)

/-- One round of a loop that succeeds. -/
theorem round {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {r : β} (run : loop body x = ok r) :
    (body x = ok (.done r)) ∨ ∃ y, body x = ok (.cont y) ∧ loop body y = ok r := by
  cases first : body x with
  | ret c =>
    cases c with
    | done q => rw [LoopRounds.last first] at run; rw [got run]; exact .inl rfl
    | cont y => rw [LoopRounds.more first] at run; exact .inr ⟨y,rfl,run⟩
  | vis => rw [loop.eq_def,first] at run; simp at run
  | div => rw [loop.eq_def,first] at run; simp at run

/-- **Folded atoms.** If no representative is folded itself, each folded atom goes where its representative is. The others stay. -/
theorem folded_is {T : Type} {inst : core.iter.traits.iterator.Iterator T (AtomId × AtomId)} {folds : T} {pairs : List (AtomId × AtomId)} (reads : Reads inst.next folds pairs)
    (once : (pairs.map (·.1)).Nodup) {p p' : bald_macho_core.MachoPlacements} (run : place_folded inst p folds = ok p') :
    (∀ x ∈ pairs, x.2 ∉ pairs.map (·.1) → spot p' x.1 = spot p x.2) ∧ ∀ a ∉ pairs.map (·.1), spot p' a = spot p a := by
  unfold place_folded place_folded_loop at run
  induction reads generalizing p with
  | nil stop =>
    rcases round run with one | ⟨y,one,_⟩
    · change place_folded_loop.body inst _ _ = _ at one
      unfold place_folded_loop.body at one
      simp only [stop,bind_ok] at one
      obtain rfl : p = p' := by simpa using got one
      exact ⟨by simp,fun _ _ => rfl⟩
    · change place_folded_loop.body inst _ _ = _ at one
      unfold place_folded_loop.body at one
      simp [stop] at one
  | @cons i j x xs next rest ih =>
    obtain ⟨a,r⟩ := x
    have body : ∀ {c}, place_folded_loop.body inst i p = ok c → ∃ q, c = .cont (j,q) ∧ spot q a = spot p r ∧ ∀ b, b ≠ a → spot q b = spot p b := by
      intro c one
      unfold place_folded_loop.body at one
      simp only [next,bind_ok] at one
      obtain ⟨v,v_,one⟩ := step one
      obtain ⟨q,q_,one⟩ := step one
      obtain ⟨here_,others⟩ := set_spot q_
      exact ⟨q,(got one).symm,by rw [here_,MachoRows.get_is v_]; rfl,others⟩
    rcases round run with one | ⟨y,one,run⟩
    · obtain ⟨q,c,_⟩ := body one
      simp at c
    obtain ⟨q,c,here_,others⟩ := body one
    obtain rfl : y = (j,q) := by simpa using c
    obtain ⟨fresh,once⟩ := List.nodup_cons.mp once
    obtain ⟨folded,same⟩ := ih once run
    refine ⟨?_,?_⟩
    · intro x m apart
      rw [List.map_cons,List.mem_cons,not_or] at apart
      rcases List.mem_cons.mp m with rfl | m
      · rw [same _ fresh,here_]
      · rw [folded x m apart.2,others _ apart.1]
    · intro b out
      rw [List.map_cons,List.mem_cons,not_or] at out
      rw [same b out.2,others b out.1]

/-- A place that is a bit further on. -/
def further (n : Nat) (p q : bald_macho_core.Placement) : Prop := q.out_sec = p.out_sec ∧ q.offset.val = p.offset.val+n

/-- **Atoms in the middle of others.** -/
theorem within_is {offsets : Slice (AtomId × Std.U64)} {p p' : bald_macho_core.MachoPlacements} (once : (offsets.val.map (·.1)).Nodup)
    (small : ∀ x ∈ offsets.val, ∀ q, spot p x.1 = some q → q.offset.val+x.2.val < 2^64) (run : place_within p offsets = ok p') :
    (∀ x ∈ offsets.val, ∀ q, spot p x.1 = some q → ∃ q', spot p' x.1 = some q' ∧ further x.2.val q q') ∧ (∀ x ∈ offsets.val, spot p x.1 = none → spot p' x.1 = none) ∧
      ∀ a ∉ offsets.val.map (·.1), spot p' a = spot p a := by
  unfold place_within at run
  have steps := step run
  clear run
  obtain ⟨it,begin_,run⟩ := steps
  obtain rfl : (⟨offsets,0⟩ : core.slice.iter.Iter _) = it := got begin_
  have reads := IteratorStream.slice offsets
  unfold place_within_loop at run
  generalize (⟨offsets,0⟩ : core.slice.iter.Iter (AtomId × Std.U64)) = it at *
  generalize offsets.val = xs at *
  clear begin_
  induction reads generalizing p with
  | nil stop =>
    change core.slice.iter.IteratorSliceIter.next _ = _ at stop
    rcases round run with one | ⟨y,one,_⟩
    · change place_within_loop.body _ _ = _ at one
      unfold place_within_loop.body at one
      simp only [stop,bind_ok] at one
      obtain rfl : p = p' := by simpa using got one
      exact ⟨by simp,by simp,fun _ _ => rfl⟩
    · change place_within_loop.body _ _ = _ at one
      unfold place_within_loop.body at one
      simp [stop] at one
  | @cons i j x xs next rest ih =>
    change core.slice.iter.IteratorSliceIter.next _ = _ at next
    obtain ⟨a,n⟩ := x
    have body : ∀ {c}, place_within_loop.body i p = ok c → ∃ q, c = .cont (j,q) ∧ (∀ s, spot p a = some s → ∃ s', spot q a = some s' ∧ further n.val s s') ∧
        (spot p a = none → spot q a = none) ∧ ∀ b, b ≠ a → spot q b = spot p b := by
      intro c one
      unfold place_within_loop.body at one
      simp only [next,bind_ok] at one
      obtain ⟨v,v_,one⟩ := step one
      have v_ : v = spot p a := MachoRows.get_is v_
      cases v with
      | none =>
        obtain rfl := got one
        exact ⟨p,rfl,by simp [← v_],fun h => h,fun _ _ => rfl⟩
      | some s =>
        obtain ⟨m,m1,m2,m_⟩ := Straight.plus64 s.offset n (by have := small (a,n) (by simp) s v_.symm; scalar_tac)
        simp only [m1,m2,lift,bind_ok] at one
        obtain ⟨q,q_,one⟩ := step one
        obtain ⟨here_,others⟩ := set_spot q_
        exact ⟨q,(got one).symm,fun t t_ => ⟨_,here_,by obtain rfl := Option.some.inj (v_.trans t_); exact ⟨rfl,m_⟩⟩,by simp [← v_],others⟩
    rcases round run with one | ⟨y,one,run⟩
    · obtain ⟨q,c,_⟩ := body one
      simp at c
    obtain ⟨q,c,here_,gone,others⟩ := body one
    obtain rfl : y = (j,q) := by simpa using c
    obtain ⟨fresh,once⟩ := List.nodup_cons.mp once
    have ne : ∀ x ∈ xs, x.1 ≠ a := fun x m e => fresh (e ▸ List.mem_map_of_mem (f := (·.1)) m)
    obtain ⟨moved,none_,same⟩ := ih run once fun x m s h => small x (List.mem_cons_of_mem _ m) s (by rw [← others _ (ne x m)]; exact h)
    refine ⟨?_,?_,?_⟩
    · intro x m s h
      rcases List.mem_cons.mp m with rfl | m
      · rw [same _ fresh]; exact here_ s h
      · exact moved x m s (by rw [others _ (ne x m)]; exact h)
    · intro x m h
      rcases List.mem_cons.mp m with rfl | m
      · rw [same _ fresh]; exact gone h
      · exact none_ x m (by rw [others _ (ne x m)]; exact h)
    · intro b out
      rw [List.map_cons,List.mem_cons,not_or] at out
      rw [same b out.2,others b out.1]

#print axioms folded_is
#print axioms within_is
end MachoFolded
