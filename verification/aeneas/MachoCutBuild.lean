import MachoCutPart
import MachoCutShare
import MachoCutRetarget

/-! The new sections, one for each piece. -/
open Aeneas Aeneas.Std Result bald_macho_atom_cut bald_macho_input ParseRun ControlFlow
open MachoInput (Orderly recordOf sectionOf)
open MachoLink.Bald (PieceOf)
namespace MachoCut
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The new sections for the pieces `v` of section `s`. -/
structure Built (d : List Std.U8) (s : MachoSection) (v : List Cell) (new : List MachoSection) : Prop where
  whole : ∀ x, v = [x] → new[x.2.2.val]? = some s
  cut : v.length ≠ 1 → ∀ q ∈ v, ∃ p, new[q.2.2.val]? = some p ∧ PieceOf (sectionOf d s) (sectionOf d p) q.1.val q.2.1.val ∧ p.relocs.val.map recordOf = share s.relocs.val q

/-- How many pieces the first `k` sections have. -/
def start (pieces : List (alloc.vec.Vec Cell)) (k : Nat) : Nat := ((pieces.take k).flatMap (·.val)).length

theorem start_next {pieces : List (alloc.vec.Vec Cell)} {k : Nat} {v} (h : pieces[k]? = some v) : start pieces (k+1) = start pieces k + v.val.length := by
  unfold start
  rw [List.take_add_one,h]
  simp

theorem numbered_from {pieces : List (alloc.vec.Vec Cell)} {count k : Nat} {v} (numbers : (pieces.flatMap (·.val)).map (·.2.2.val) = List.range count) (h : pieces[k]? = some v) :
    v.val.map (·.2.2.val) = List.range' (start pieces k) v.val.length := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp h
  have split : pieces = pieces.take k ++ pieces[k] :: pieces.drop (k+1) := by
    rw [← List.drop_eq_getElem_cons lt,List.take_append_drop]
  rw [split] at numbers
  simp only [List.flatMap_append,List.flatMap_cons,List.map_append] at numbers
  have middle := congrArg (fun l => (l.drop (start pieces k)).take (pieces[k].val.length)) numbers
  rw [List.drop_left' (by simp [start]),List.take_left' (by simp)] at middle
  rw [middle,List.range_eq_range',List.drop_range']
  have long := congrArg List.length numbers
  simp only [List.length_append,List.length_map,List.length_range] at long
  have : start pieces k = ((pieces.take k).flatMap (·.val)).length := rfl
  have cut := List.range'_append_1 (s := start pieces k) (m := pieces[k].val.length) (n := count - start pieces k - pieces[k].val.length)
  rw [show pieces[k].val.length + (count - start pieces k - pieces[k].val.length) = count - start pieces k by omega] at cut
  rw [show 0 + start pieces k * 1 = start pieces k by omega,← cut,List.take_left' (by simp)]

theorem start_up {pieces : List (alloc.vec.Vec Cell)} {i k : Nat} (le : i ≤ k) : start pieces i ≤ start pieces k := by
  unfold start
  have := List.take_append_drop i (pieces.take k)
  rw [List.take_take,Nat.min_eq_left le] at this
  rw [← this]
  simp

/-- The numbers of the pieces of section `i`. -/
theorem number_in {pieces : List (alloc.vec.Vec Cell)} {count i : Nat} {v : alloc.vec.Vec Cell} (numbers : (pieces.flatMap (·.val)).map (·.2.2.val) = List.range count) (h : pieces[i]? = some v)
    {q} (m : q ∈ v.val) : start pieces i ≤ q.2.2.val ∧ q.2.2.val < start pieces (i+1) := by
  have mine := numbered_from numbers h
  have : q.2.2.val ∈ v.val.map (·.2.2.val) := List.mem_map_of_mem m
  rw [mine,List.mem_range'_1] at this
  rw [start_next h]
  exact this

theorem parts_ok {v : alloc.vec.Vec Cell} {s : MachoSection} {new new' : alloc.vec.Vec MachoSection} (h : rebuild_loop0_loop0 ⟨v.slice,0⟩ new s = ok new') :
    ∃ ps, new'.val = new.val ++ ps ∧ List.Forall₂ (fun (q : Cell) p => part s q.1 q.2.1 = ok p) v.val ps := by
  unfold rebuild_loop0_loop0 at h
  refine loop_ok (Inv := fun x => ∃ k ps, x.1 = ⟨v.slice,k⟩ ∧ x.2.val = new.val ++ ps ∧ List.Forall₂ (fun (q : Cell) p => part s q.1 q.2.1 = ok p) (v.val.take k) ps) (left := fun x => v.val.length - x.1.i)
    (Post := fun x => ∃ ps, x.val = new.val ++ ps ∧ List.Forall₂ (fun (q : Cell) p => part s q.1 q.2.1 = ok p) v.val ps) ?goes ?stops _ _ ⟨0,[],rfl,by simp,.nil⟩ h
  case goes =>
    rintro ⟨it,n⟩ ⟨it',n'⟩ ⟨k,ps,rfl,sum_,all⟩ run
    try dsimp only at sum_ all run ⊢
    unfold rebuild_loop0_loop0.body at run
    two run with o it1 step
    rcases take_ok step with ⟨rfl,_⟩ | ⟨x,rfl,hx,rfl⟩
    · cases same run
    have hx : v.val[k]? = some x := hx
    have lt := (List.getElem?_eq_some_iff.mp hx).1
    obtain ⟨a,b,c⟩ := x
    try dsimp only at run
    peel run with p made
    peel run with n1 e1
    cases same run
    refine ⟨⟨k+1,ps ++ [p],rfl,by rw [MachoInput.pushed e1,sum_,List.append_assoc],?_⟩,by simp only; omega⟩
    rw [List.take_add_one,hx]
    exact List.rel_append all (.cons made .nil)
  case stops =>
    rintro ⟨it,n⟩ n' ⟨k,ps,rfl,sum_,all⟩ run
    try dsimp only at sum_ all run ⊢
    unfold rebuild_loop0_loop0.body at run
    two run with o it1 step
    rcases take_ok step with ⟨rfl,past⟩ | ⟨⟨a,b,c⟩,rfl,hx,rfl⟩
    · cases same run
      have past : v.val.length ≤ k := past
      rw [List.take_of_length_le past] at all
      exact ⟨ps,sum_,all⟩
    · exfalso
      try dsimp only at run
      peel run with p made
      peel run with n1 e1
      cases same run

/-- The sections that `rebuild` has not taken yet. -/
def Left (old : List MachoSection) (k : Nat) (it : core.iter.adapters.enumerate.Enumerate (alloc.vec.into_iter.IntoIter MachoSection)) : Prop :=
  (it.iter : alloc.vec.Vec MachoSection).val = old.drop k ∧ it.count.val = k

theorem into_next {T : Type} {v w : alloc.vec.Vec T} {o} (h : alloc.vec.into_iter.IteratorIntoIter.next v = ok (o,w)) : (o = none ∧ v.val = []) ∨ ∃ a, o = some a ∧ v.val = a :: w.val := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next at h
  split at h
  · rename_i e
    cases same h
    exact .inl ⟨rfl,e⟩
  · rename_i a l e
    cases same h
    exact .inr ⟨a,rfl,e.trans (by simp)⟩

theorem left_next {old : List MachoSection} {k it it' o} (at_ : Left old k it)
    (h : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorVecIntoIter MachoSection) it = ok (o,it')) :
    (o = none ∧ old.length ≤ k) ∨ ∃ i s, o = some (i,s) ∧ i.val = k ∧ old[k]? = some s ∧ Left old (k+1) it' := by
  obtain ⟨rest,count⟩ := at_
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at h
  two h with o1 it1 step
  rcases into_next step with ⟨rfl,empty⟩ | ⟨a,rfl,e⟩
  · cases same h
    refine .inl ⟨rfl,?_⟩
    rw [rest] at empty
    exact List.drop_eq_nil_iff.mp empty
  · peel h with n sum
    cases same h
    rw [rest] at e
    have here : old[k]? = some a := by
      have := congrArg List.head? e
      rwa [List.head?_drop] at this
    refine .inr ⟨it.count,a,rfl,count,here,?_,?_⟩
    · have := congrArg List.tail e
      rw [List.tail_drop] at this
      exact this.symm
    · dsimp only; rw [plus sum,count]; rfl

/-- **Each piece becomes a section with its contents and its relocations.** -/
theorem rebuild_ok {d : Slice Std.U8} (short : d.val.length < 2^32) {old : alloc.vec.Vec MachoSection} {pieces : Slice (alloc.vec.Vec Cell)} (sound : Sound old.val pieces.val) {count : Std.Usize}
    (numbers : (pieces.val.flatMap (·.val)).map (·.2.2.val) = List.range count.val) (good : ∀ s ∈ old.val, Orderly d.val s) {new : alloc.vec.Vec MachoSection}
    (h : rebuild old pieces count = ok new) : new.val.length = count.val ∧ ∀ (k : Nat) s v, old.val[k]? = some s → pieces.val[k]? = some v → Built d.val s v.val new.val := by
  unfold rebuild at h
  try dsimp only at h
  peel h with it start_
  cases same start_
  peel h with it1 start_
  cases same start_
  unfold rebuild_loop0 at h
  have last := loop_ok (Inv := fun x => ∃ k, Left old.val k x.1 ∧ x.2.val.length = start pieces.val k ∧ ∀ (i : Nat) s v, i < k → old.val[i]? = some s → pieces.val[i]? = some v → Built d.val s v.val x.2.val)
    (left := fun x => (x.1.iter : alloc.vec.Vec MachoSection).val.length) (Post := fun x => x.val.length = start pieces.val old.val.length ∧ ∀ (i : Nat) s v, old.val[i]? = some s → pieces.val[i]? = some v → Built d.val s v.val x.val)
    ?goes ?stops _ _ ⟨0,⟨rfl,rfl⟩,by simp [start,alloc.vec.Vec.with_capacity,alloc.vec.Vec.new],fun _ _ _ lt => by omega⟩ h
  · obtain ⟨long,all⟩ := last
    refine ⟨?_,all⟩
    rw [long,← sound.long]
    unfold start
    have := congrArg List.length numbers
    simpa using this
  case goes =>
    rintro ⟨it,n⟩ ⟨it',n'⟩ ⟨k,at_,long,all⟩ run
    try dsimp only at at_ long all run ⊢
    unfold rebuild_loop0.body at run
    two run with o it1 step
    rcases left_next at_ step with ⟨rfl,_⟩ | ⟨i,s,rfl,hi,hs,at1⟩
    · cases same run
    try dsimp only at run
    peel run with v get
    have get := entry get
    rw [hi] at get
    have left_ : (it1.iter : alloc.vec.Vec MachoSection).val.length < (it.iter : alloc.vec.Vec MachoSection).val.length := by
      rw [at1.1,at_.1]
      have := (List.getElem?_eq_some_iff.mp hs).1
      simp only [List.length_drop]; omega
    have mine := numbered_from numbers get
    -- What an earlier section has stays as it is.
    have extend {new : List MachoSection} (kept : ∀ i, i < start pieces.val k → new[i]? = n.val[i]?) (one : Built d.val s v.val new) :
        ∀ (i : Nat) s v, i < k+1 → old.val[i]? = some s → pieces.val[i]? = some v → Built d.val s v.val new := by
      intro i t w lt ht hw
      by_cases old_ : i < k
      · have before := all i t w old_ ht hw
        have low : ∀ q ∈ w.val, q.2.2.val < start pieces.val k := fun q m =>
          Nat.lt_of_lt_of_le (number_in numbers hw m).2 (start_up (by omega))
        refine ⟨fun x e => ?_,fun several q m => ?_⟩
        · rw [kept _ (low x (by rw [e]; simp))]; exact before.whole x e
        · rw [kept _ (low q m)]; exact before.cut several q m
      · obtain rfl : i = k := by omega
        rw [hs] at ht; rw [get] at hw
        cases ht; cases hw; exact one
    try dsimp only at run
    rcases tested run with ⟨one,run⟩ | ⟨several,run⟩
    · peel run with n1 e1
      cases same run
      have push := MachoInput.pushed e1
      have one : v.val.length = 1 := congrArg UScalar.val one
      refine ⟨⟨k+1,at1,by rw [push,start_next get,one,List.length_append,long]; rfl,extend (fun i lt => by rw [push,List.getElem?_append_left (by omega)]) ⟨fun x e => ?_,fun no => absurd one no⟩⟩,left_⟩
      rw [e] at mine
      simp at mine
      rw [mine,push,← long]
      simp
    · peel run with it2 start_
      cases same start_
      peel run with n1 inner
      peel run with v1 get1
      have get1 := entry get1
      rw [hi,get] at get1
      cases get1
      two run with s1 back open_
      cases same open_
      peel run with s2 share_
      cases same run
      have share_ : distribute_relocations s v.slice n1.slice = ok s2 := by rw [deref_is] at share_; exact share_
      have inner : rebuild_loop0_loop0 ⟨v.slice,0⟩ n s = ok n1 := by rw [deref_is] at inner; exact inner
      obtain ⟨ps,sum_,made⟩ := parts_ok inner
      have orderly := good s (List.mem_of_getElem? hs)
      have follow := sound.follow k s v hs get
      have several : v.val.length ≠ 1 := fun e => several (UScalar.eq_of_val_eq e)
      have room := sound.room k s v hs get several
      have long_ := made.length_eq
      have at_piece : ∀ q ∈ v.val, ∃ p, n1.val[q.2.2.val]? = some p ∧ PieceOf (sectionOf d.val s) (sectionOf d.val p) q.1.val q.2.1.val ∧ p.relocs.val = [] := by
        intro q m
        obtain ⟨j,jt,rfl⟩ := List.mem_iff_getElem.mp m
        have num_ : v.val[j].2.2.val = start pieces.val k + j := by
          have := congrArg (·[j]?) mine
          simpa [jt] using this
        have inside := (follow_low follow).2 _ (List.mem_map_of_mem m)
        obtain ⟨both,none_⟩ := part_ok short orderly inside.2.1 inside.2.2 room (List.forall₂_iff_get.mp made |>.2 j jt (by omega))
        refine ⟨ps[j]'(by omega),?_,both,none_⟩
        rw [num_,sum_,← long,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
        exact List.getElem?_eq_getElem (by omega)
      have apart : (v.val.map (·.2.2)).Nodup := by
        have : ((v.val.map (·.2.2)).map (·.val)).Nodup := by
          rw [List.map_map]
          show (v.val.map (·.2.2.val)).Nodup
          rw [mine]; exact List.nodup_range'
        exact List.Nodup.of_map _ this
      have sent := distribute_ok orderly.plain orderly.low (ps := v.slice) follow apart (fun q m => by obtain ⟨p,a,_,b⟩ := at_piece q m; exact ⟨p,a,b⟩) share_
      refine ⟨⟨k+1,at1,?_,extend (fun i lt => ?_) ⟨fun x e => absurd (by rw [e]; rfl) several,fun _ q m => ?_⟩⟩,left_⟩
      · show s2.val.length = _
        rw [sent.long,start_next get]
        show n1.val.length = _
        rw [sum_,List.length_append,long,long_]
      · show s2.val[i]? = _
        rw [sent.others i fun q m e => by have := (number_in numbers get m).1; omega]
        show n1.val[i]? = _
        rw [sum_,List.getElem?_append_left (by omega)]
      · obtain ⟨p,here,both,_⟩ := at_piece q m
        obtain ⟨p1,w,a,b,c⟩ := sent.each q m
        have a : n1.val[q.2.2.val]? = some p1 := a
        rw [here] at a
        cases a
        exact ⟨_,b,both,c⟩
  case stops =>
    rintro ⟨it,n⟩ n' ⟨k,at_,long,all⟩ run
    try dsimp only at at_ long all run ⊢
    unfold rebuild_loop0.body at run
    two run with o it1 step
    rcases left_next at_ step with ⟨rfl,past⟩ | ⟨i,s,rfl,hi,hs,at1⟩
    · cases same run
      refine ⟨?_,fun i s v hs hv => all i s v (by have := (List.getElem?_eq_some_iff.mp hs).1; omega) hs hv⟩
      rw [long]
      unfold start
      rw [List.take_of_length_le (by rw [sound.long]; exact past),List.take_of_length_le (Nat.le_of_eq sound.long)]
    · exfalso
      try dsimp only at run
      peel run with v get
      rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
      · peel run with n1 e1
        cases same run
      · peel run with it2 start_
        peel run with n1 inner
        peel run with v1 get1
        two run with s1 back open_
        peel run with s2 share_
        cases same run

#print axioms rebuild_ok

end MachoCut
