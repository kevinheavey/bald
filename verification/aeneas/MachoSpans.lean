import MachoGroups

/-! `place_data` in `bald-macho-layout`: the segments after `__TEXT` lie behind each other, each on a page of its own, with their sections inside. -/
open Aeneas Aeneas.Std Result bald_macho_layout
open LoopInverse (step got rounds indexed)
open MachoStack (Set moved upward stack_is fails)
open MachoGroups (next_is pushed)
namespace MachoSpans
-- Some steps below are needed in only one of the two overflow modes.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- Sections that lie behind others, in two steps. -/
theorem join {a b c d f g : Nat} {l m : List Nat} {old mid new : List bald_macho_core.OutSec} (h : Set a l old mid b f) (k : Set c m mid new d g) (after : b ≤ c)
    (apart : ∀ x ∈ l, x ∉ m) : Set a (l ++ m) old new d d := by
  have e1 := h.ends
  have e2 := k.ends
  have still : ∀ x ∈ l, ∀ s, mid[x]? = some s → new[x]? = some s := by
    intro x m s s_
    obtain ⟨a,a_,same⟩ := k.same x s s_
    rw [a_,same (apart x m)]; rfl
  have spots : ∀ x ∈ l ++ m, ∃ s, new[x]? = some s ∧ a ≤ s.addr.val ∧ s.addr.val+s.extent.size.val ≤ d ∧ s.align_pow2.val < 64 ∧ s.addr.val%2^s.align_pow2.val = 0 ∧
      (s.zerofill = false → s.addr.val+s.extent.size.val ≤ d) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨s,s_,b1,b2,b3,b4,_⟩ := h.spots x hx
      exact ⟨s,still x hx s s_,b1,by omega,b3,b4,fun _ => by omega⟩
    · obtain ⟨s,s_,b1,b2,b3,b4,_⟩ := k.spots x hx
      exact ⟨s,s_,by omega,b2,b3,b4,fun _ => b2⟩
  refine ⟨k.size.trans h.size,?_,spots,List.pairwise_append.mpr ⟨?_,k.order,?_⟩,by omega⟩
  · intro x s s_
    obtain ⟨a,a_,same⟩ := h.same x s s_
    obtain ⟨b,b_,same'⟩ := k.same x _ a_
    refine ⟨b,b_,fun out => ?_⟩
    rw [List.mem_append,not_or] at out
    rw [same' out.2]; exact same out.1
  · refine h.order.imp_of_mem fun {x y} hx hy before s t s_ t_ => ?_
    obtain ⟨u,u_,_⟩ := h.spots x hx
    obtain ⟨v,v_,_⟩ := h.spots y hy
    obtain rfl := Option.some.inj ((still x hx u u_).symm.trans s_)
    obtain rfl := Option.some.inj ((still y hy v v_).symm.trans t_)
    exact before _ _ u_ v_
  · intro x hx y hy s t s_ t_
    obtain ⟨u,u_,_,b2,_⟩ := h.spots x hx
    obtain rfl := Option.some.inj ((still x hx u u_).symm.trans s_)
    obtain ⟨v,v_,b1,_⟩ := k.spots y hy
    obtain rfl := Option.some.inj (v_.symm.trans t_)
    omega

/-- **A segment**: its address, size and bytes in the file, with its sections `l` inside. -/
structure Span (page : Nat) (secs : List bald_macho_core.OutSec) (l : List Nat) (v z f : Nat) : Prop where
  paged : page ∣ v ∧ page ∣ z
  stored : f ≤ z
  inside : ∀ k ∈ l, ∃ s, secs[k]? = some s ∧ v ≤ s.addr.val ∧ s.addr.val+s.extent.size.val ≤ v+z ∧ (s.zerofill = false → s.addr.val+s.extent.size.val ≤ v+f)

/-- The numbers of a segment's sections. -/
def ids (m : alloc.vec.Vec bald_macho_ids.OutputSectionId) : List Nat := m.val.map (·.val)

theorem Span.kept {page : Nat} {secs new : List bald_macho_core.OutSec} {l : List Nat} {v z f : Nat} (h : Span page secs l v z f)
    (still : ∀ x ∈ l, ∀ s, secs[x]? = some s → new[x]? = some s) : Span page new l v z f :=
  ⟨h.paged,h.stored,fun k hk => by obtain ⟨s,s_,rest⟩ := h.inside k hk; exact ⟨s,still k hk s s_,rest⟩⟩

/-- Going up to a page, or an error. -/
theorem aligned {page e : Std.U64} (pow : AlignUp.Power page) {o} (run : place_data.closure.Insts.CoreOpsFunctionFnTupleU64OptionU64.call page e = ok o) {w : Misfit} {r}
    (or_ : core.option.Option.ok_or o w = ok r) :
    r = .Err w ∨ ∃ p : Std.U64, r = .Ok p ∧ e.val ≤ p.val ∧ page.val ∣ p.val ∧ p.val < e.val+page.val := by
  unfold place_data.closure.Insts.CoreOpsFunctionFnTupleU64OptionU64.call at run
  obtain ⟨o',up,spec,_⟩ := upward e page pow
  obtain rfl := got (up.symm.trans run)
  cases o' with
  | none => exact .inl (got (show ok (core.result.Result.Err w) = ok r from or_)).symm
  | some p => exact .inr ⟨p,(got (show ok (core.result.Result.Ok p) = ok r from or_)).symm,spec p rfl⟩

/-- The row of a segment. -/
abbrev Row := Std.U64 × Std.U64 × Std.U64

/-- **What holds after some segments.** -/
structure So (page start : Nat) (old secs : List bald_macho_core.OutSec) (segments : List (alloc.vec.Vec bald_macho_ids.OutputSectionId)) (rows : List Row) (stop : Nat) : Prop where
  set : Set start (segments.flatMap ids) old secs stop stop
  spans : List.Forall₂ (fun m x => Span page secs (ids m) x.1.val x.2.1.val x.2.2.val ∧ start ≤ x.1.val) segments rows
  order : rows.Pairwise fun x y => x.1.val+x.2.1.val ≤ y.1.val
  /-- The next page is behind them. -/
  behind : ∀ x ∈ rows, ∀ q, page ∣ q → stop ≤ q → x.1.val+x.2.1.val ≤ q

/-- One more segment. -/
theorem So.more {page start : Nat} {old secs new : List bald_macho_core.OutSec} {segments : List (alloc.vec.Vec bald_macho_ids.OutputSectionId)} {rows : List Row} {stop : Nat}
    (h : So page start old secs segments rows stop) {m : alloc.vec.Vec bald_macho_ids.OutputSectionId} (fresh : ∀ x ∈ segments.flatMap ids, x ∉ ids m) {x : Row} {e f : Nat}
    (dvd : page ∣ x.1.val) (after : stop ≤ x.1.val) (k : Set x.1.val (ids m) secs new e f) (size : e-x.1.val ≤ x.2.1.val ∧ page ∣ x.2.1.val ∧ x.2.1.val < e-x.1.val+page)
    (filled : x.2.2.val = f-x.1.val) : So page start old new (segments ++ [m]) (rows ++ [x]) e := by
  have e1 := h.set.ends
  have e2 := k.ends
  have still : ∀ y ∈ segments.flatMap ids, ∀ s, secs[y]? = some s → new[y]? = some s := by
    intro y hy s s_
    obtain ⟨a,a_,same⟩ := k.same y s s_
    rw [a_,same (fresh y hy)]; rfl
  refine ⟨by rw [List.flatMap_append,List.flatMap_singleton]; exact join h.set k after fresh,?_,?_,?_⟩
  · refine List.rel_append ?_ (.cons ⟨⟨⟨dvd,size.2.1⟩,by omega,fun y hy => ?_⟩,by omega⟩ .nil)
    · have rows_ := h.spans
      have sub : ∀ m ∈ segments, ∀ y ∈ ids m, y ∈ segments.flatMap ids := fun m hm y hy => List.mem_flatMap.mpr ⟨m,hm,hy⟩
      clear * - rows_ sub still
      induction rows_ with
      | nil => exact .nil
      | cons a _ ih =>
        refine .cons ⟨a.1.kept fun y hy => still y (sub _ (by simp) y hy),a.2⟩ (ih (fun y hy => still y ?_) fun m hm y hy => List.mem_flatMap.mpr ⟨m,hm,hy⟩)
        rw [List.flatMap_cons]; exact List.mem_append_right _ hy
    · obtain ⟨s,s_,b1,b2,_,_,b5⟩ := k.spots y hy
      exact ⟨s,s_,b1,by omega,fun z => by have := b5 z; omega⟩
  · refine List.pairwise_append.mpr ⟨h.order,List.pairwise_singleton ..,fun y hy z hz => ?_⟩
    obtain rfl := List.mem_singleton.mp hz
    exact h.behind y hy _ dvd after
  · intro y hy q hq less
    rcases List.mem_append.mp hy with hy | hy
    · exact h.behind y hy q hq (by omega)
    · obtain rfl := List.mem_singleton.mp hy
      obtain ⟨a,a_⟩ := dvd
      obtain ⟨b,b_⟩ := size.2.1
      obtain ⟨c,rfl⟩ := hq
      have less : page*(a+b) < page*(c+1) := by rw [Nat.mul_add,Nat.mul_add]; omega
      have := Nat.lt_of_mul_lt_mul_left less
      rw [a_,b_,← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (by omega)

/-- **The segments after `__TEXT`.** -/
theorem place_data_is {old new : Slice bald_macho_core.OutSec} {segments : Slice (alloc.vec.Vec bald_macho_ids.OutputSectionId)} {start page : Std.U64}
    {spans : alloc.vec.Vec (Std.U64 × Std.U64 × Std.U64)} (pow : AlignUp.Power page) (once : (segments.val.flatMap ids).Nodup)
    (run : place_data old segments start page = ok (.Ok spans,new)) : ∃ stop, So page.val start.val old.val new.val segments.val spans.val stop := by
  unfold place_data place_data_loop at run
  obtain ⟨it0,begin_,run1⟩ := step run
  obtain rfl : (⟨segments,0⟩ : core.slice.iter.Iter _) = it0 := got begin_
  refine rounds (left := fun x => segments.val.length-x.1.i)
    (keeps := fun x => x.1.slice = segments ∧ So page.val start.val old.val x.2.1.val (segments.val.take x.1.i) x.2.2.1.val x.2.2.2.val)
    (post := fun r => ∀ spans, r.1 = .Ok spans → ∃ stop, So page.val start.val old.val r.2.val segments.val spans.val stop) ?_ ?_ _ _ ⟨rfl,?_⟩ run1 spans rfl
  · rintro ⟨it,secs,v,e⟩ ⟨it',secs',v',e'⟩ ⟨sl,so⟩ one
    change place_data_loop.body _ _ _ _ _ = _ at one
    unfold place_data_loop.body at one
    obtain ⟨⟨o,it1⟩,next,one1⟩ := step one
    rcases next_is next with ⟨rfl,_⟩ | ⟨m,rfl,m_,sl',i'⟩
    · simp at one1
    have sl : it.slice = segments := sl
    rw [sl] at m_
    have less : it.i < segments.val.length := (List.getElem?_eq_some_iff.mp m_).1
    have so : So page.val start.val old.val secs.val (segments.val.take it.i) v.val e.val := so
    obtain ⟨o1,o1_,one2⟩ := step one1
    obtain ⟨r,r_,one2⟩ := step one2
    rcases aligned pow o1_ r_ with rfl | ⟨p,rfl,p1,p2,p3⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,fails] at one2
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at one2
    obtain ⟨⟨r1,secs1⟩,stacked,one3⟩ := step one2
    cases r1 with
    | Err w => simp [core.result.Result.Insts.CoreOpsTry.branch,fails] at one3
    | Ok ef =>
    obtain ⟨e1,f1⟩ := ef
    simp only [uncurry,bind_ok] at one3
    have nodup : ((segments.val.take it.i).flatMap ids ++ (ids m ++ (segments.val.drop (it.i+1)).flatMap ids)).Nodup := by
      have split_ : segments.val = segments.val.take it.i ++ m :: segments.val.drop (it.i+1) := by
        obtain ⟨_,e_⟩ := List.getElem?_eq_some_iff.mp m_
        rw [← e_,List.getElem_cons_drop,List.take_append_drop]
      have := once
      rw [split_,List.flatMap_append,List.flatMap_cons] at this
      exact this
    have own : (ids m).Nodup := (List.nodup_append.mp (List.nodup_append.mp nodup).2.1).1
    have fresh : ∀ x ∈ (segments.val.take it.i).flatMap ids, x ∉ ids m := fun x hx hm =>
      (List.nodup_append.mp nodup).2.2 x hx x (List.mem_append_left _ hm) rfl
    have whole : (alloc.vec.Vec.deref m).val = m.val := by simp [alloc.vec.Vec.deref]
    have k := stack_is (by rw [whole]; exact own) stacked
    rw [whole] at k
    have ends := k.ends
    obtain ⟨d,d_,one4⟩ := step one3
    obtain ⟨d1,s1,s2,s3⟩ := Straight.minus64 e1 p (by omega)
    obtain rfl : d1 = d := by
      first
      | exact got (s1.symm.trans d_)
      | exact s2.symm.trans (got d_)
    obtain ⟨o2,o2_,one5⟩ := step one4
    obtain ⟨r2,r2_,one5⟩ := step one5
    rcases aligned pow o2_ r2_ with rfl | ⟨z,rfl,z1,z2,z3⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,fails] at one5
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at one5
    obtain ⟨g,g_,one6⟩ := step one5
    obtain ⟨g1,t1,t2,t3⟩ := Straight.minus64 f1 p (by omega)
    obtain rfl : g1 = g := by
      first
      | exact got (t1.symm.trans g_)
      | exact t2.symm.trans (got g_)
    obtain ⟨v1,v1_,one7⟩ := step one6
    obtain ⟨rfl,rfl,rfl,rfl⟩ : it1 = it' ∧ secs1 = secs' ∧ v1 = v' ∧ e1 = e' := by simpa using got one7
    have i' : it1.i = it.i+1 := i'
    refine ⟨⟨sl'.trans sl,?_⟩,by change segments.val.length-it1.i < segments.val.length-it.i; omega⟩
    show So page.val start.val old.val secs1.val (segments.val.take it1.i) v1.val e1.val
    rw [i',List.take_add_one,m_,pushed v1_]
    exact so.more fresh (x := (p,z,g1)) p2 p1 k ⟨by rw [← s3]; exact z1,z2,by rw [← s3]; exact z3⟩ t3
  · rintro ⟨it,secs,v,e⟩ ⟨r,secs'⟩ ⟨sl,so⟩ one spans rfl
    change place_data_loop.body _ _ _ _ _ = _ at one
    unfold place_data_loop.body at one
    obtain ⟨⟨o,it1⟩,next,one1⟩ := step one
    rcases next_is next with ⟨rfl,past⟩ | ⟨m,rfl,m_,sl',i'⟩
    · obtain ⟨rfl,rfl⟩ : v = spans ∧ secs = secs' := by simpa using got one1
      have so : So page.val start.val old.val secs.val (segments.val.take it.i) v.val e.val := so
      have sl : it.slice = segments := sl
      rw [List.take_of_length_le (by rw [← sl]; exact past)] at so
      exact ⟨_,so⟩
    · exfalso
      obtain ⟨o1,o1_,one2⟩ := step one1
      obtain ⟨r,r_,one2⟩ := step one2
      rcases aligned pow o1_ r_ with rfl | ⟨p,rfl,_⟩
      · simp [core.result.Result.Insts.CoreOpsTry.branch,fails] at one2
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at one2
      obtain ⟨⟨r1,secs1⟩,_,one3⟩ := step one2
      cases r1 with
      | Err w => simp [core.result.Result.Insts.CoreOpsTry.branch,fails] at one3
      | Ok ef =>
      simp only [uncurry,bind_ok] at one3
      obtain ⟨d,_,one4⟩ := step one3
      obtain ⟨o2,o2_,one5⟩ := step one4
      obtain ⟨r2,r2_,one5⟩ := step one5
      rcases aligned pow o2_ r2_ with rfl | ⟨z,rfl,_⟩
      · simp [core.result.Result.Insts.CoreOpsTry.branch,fails] at one5
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at one5
      obtain ⟨g,_,one6⟩ := step one5
      obtain ⟨v1,_,one7⟩ := step one6
      simp at one7
  · refine ⟨by simpa using Set.start,?_,?_,?_⟩ <;> simp [alloc.vec.Vec.with_capacity]

#print axioms place_data_is
end MachoSpans
