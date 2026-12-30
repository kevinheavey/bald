import ConditionalEdges

/-! The last marking of a link: the late roots, then what kept metadata names, until it names no other section. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure bald_gc_unwind bald_gc_unwind.late
open ScanFrames ChaseWaiting
open ConditionalEdges (Armed Together)
namespace LateMarks
variable {M : Type} {held : M → Set Id} {follows : Id → Id → Prop} {edges : Id → Id → Prop} {names : Set Id → Set Id}

/-- `names s` are the sections that metadata names if exactly the sections `s` are kept. The list has the new ones. -/
def Named (late : Late M) (held : M → Set Id) (names : Set Id → Set Id) : Prop := ∀ m w m', late.mark_named m = ok (w,m') →
  held m' = held m ∪ names (held m) ∧ ∀ n, n ∈ w.val ↔ n ∈ held m' ∧ n ∉ held m

/-- The sections that every set has which holds the first ones, is closed under the edges, and holds what metadata names. -/
def Least (edges : Id → Id → Prop) (names : Set Id → Set Id) (s : Set Id) : Set Id :=
  {n | ∀ t, s ⊆ t → Closed edges t → names t ⊆ t → n ∈ t}

private theorem inside {s t u : Set Id} (added : Added edges s t) (sub : s ⊆ u) (closed : Closed edges u) : t ⊆ u := by
  intro n hn
  obtain ⟨a,ha,path⟩ := added.2 n hn
  clear hn
  induction path with
  | refl => exact sub ha
  | tail _ e ih => exact closed _ _ e ih

private theorem settle_exact (late : Late M) (c : Marking late.conditionalPassesInst.MarksInst held follows)
    (asks : ChaseSteps.Asks late.conditionalPassesInst.MarksInst held) (together : Together late.conditionalPassesInst held follows)
    (gs : Slice ArmedFdeGroup) (shared : Std.Usize) (armed : Armed gs.val shared.val) {m m' : M} {w : alloc.vec.Vec Id}
    (listed : ∀ a ∈ w.val, a ∈ held m) (owed : ∀ a ∈ held m, a ∈ w.val ∨ ∀ n, follows a n → n ∈ held m)
    (run : settle late m gs shared w = ok m') :
    Added (fun a b => Kept gs.val a b ∨ follows a b) (held m) (held m') ∧ Closed (fun a b => Kept gs.val a b ∨ follows a b) (held m') := by
  unfold settle at run
  obtain ⟨m1,drain,run⟩ := ScanFrames.split run
  obtain ⟨added,closed⟩ := together.drain _ _ _ drain listed owed
  have is := ConditionalEdges.fixpoint_exact _ c asks together gs shared armed closed run
  rw [is]
  refine ⟨Added.trans ⟨added.1,fun n hn => ?_⟩ ⟨fun n h => ⟨n,h,.refl⟩,fun n h => h⟩,?_⟩
  · obtain ⟨a,ha,path⟩ := added.2 n hn
    exact ⟨a,ha,Relation.ReflTransGen.mono (fun _ _ => .inr) _ _ path⟩
  · rintro a b e ⟨x,hx,path⟩
    exact ⟨x,hx,path.tail e⟩

/-- The last marking gives the least such set. Without metadata it is the closure under the edges. -/
theorem mark_late_exact (late : Late M) (c : Marking late.conditionalPassesInst.MarksInst held follows)
    (asks : ChaseSteps.Asks late.conditionalPassesInst.MarksInst held) (together : Together late.conditionalPassesInst held follows)
    (named : Named late held names) (monotone : ∀ s t, s ⊆ t → names s ⊆ names t)
    (gs : Slice ArmedFdeGroup) (shared : Std.Usize) (armed : Armed gs.val shared.val) (roots metadata : Bool) {m m' : M} {w : alloc.vec.Vec Id}
    (first : if roots then (∀ a ∈ w.val, a ∈ held m) ∧ ∀ a ∈ held m, a ∈ w.val ∨ ∀ n, follows a n → n ∈ held m
      else Closed (fun a b => Kept gs.val a b ∨ follows a b) (held m))
    (run : mark_late late m gs shared w roots metadata = ok m') :
    held m' = Least (fun a b => Kept gs.val a b ∨ follows a b) (if metadata then names else fun _ => ∅) (held m) := by
  unfold mark_late at run
  obtain ⟨⟨m1,b⟩,settled,run⟩ := ScanFrames.split run
  simp only [uncurry,ite_self] at run
  have start : Added (fun a b => Kept gs.val a b ∨ follows a b) (held m) (held m1) ∧
      Closed (fun a b => Kept gs.val a b ∨ follows a b) (held m1) := by
    cases roots with
    | true =>
      simp only [ite_true] at settled
      obtain ⟨m2,go,settled⟩ := ScanFrames.split settled
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective settled)
      exact settle_exact late c asks together gs shared armed first.1 first.2 go
    | false =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective settled)
      exact ⟨.refl _ _,first⟩
  cases metadata with
  | false =>
    obtain rfl := ok_injective run
    ext n
    exact ⟨fun h t sub closed _ => inside start.1 sub closed h,fun h => h _ start.1.1 start.2 (Set.empty_subset _)⟩
  | true =>
    simp only [ite_true] at run ⊢
    unfold mark_late_loop at run
    obtain ⟨m2,whole,last_⟩ := ScanFrames.split run
    clear run
    obtain rfl := ok_injective last_
    have last := PartialLoop.returns
      (inv := fun x : M => held m ⊆ held x ∧ Closed (fun a b => Kept gs.val a b ∨ follows a b) (held x) ∧
        held x ⊆ Least (fun a b => Kept gs.val a b ∨ follows a b) names (held m))
      (post := fun y : M => held m ⊆ held y ∧ Closed (fun a b => Kept gs.val a b ∨ follows a b) (held y) ∧
        held y ⊆ Least (fun a b => Kept gs.val a b ∨ follows a b) names (held m) ∧ names (held y) ⊆ held y)
      ?_ ⟨start.1.1,start.2,fun n h t sub closed _ => inside start.1 sub closed h⟩ whole
    · exact Set.Subset.antisymm last.2.2.1 fun n h => h _ last.1 last.2.1 last.2.2.2
    clear whole
    rintro x r ⟨low,closed,high⟩ body
    unfold mark_late_loop.body at body
    obtain ⟨⟨w1,x1⟩,mark_,body⟩ := ScanFrames.split body
    simp only [uncurry] at body
    obtain ⟨e,empty,body⟩ := ScanFrames.split body
    obtain ⟨is,list⟩ := named _ _ _ mark_
    have high1 : held x1 ⊆ Least (fun a b => Kept gs.val a b ∨ follows a b) names (held m) := by
      rw [is]
      rintro n (h | h)
      · exact high h
      · exact fun t sub c m => m (monotone _ _ (fun a ha => high ha t sub c m) h)
    cases e with
    | false =>
      simp only [Bool.false_eq_true,ite_false] at body
      obtain ⟨x2,settled,body⟩ := ScanFrames.split body
      obtain rfl := ok_injective body
      obtain ⟨added,closed2⟩ := settle_exact late c asks together gs shared armed (fun a h => ((list a).mp h).1) (fun a ha => by
        by_cases old : a ∈ held x
        · exact .inr fun n f => by rw [is]; exact .inl (closed a n (.inr f) old)
        · exact .inl ((list a).mpr ⟨ha,old⟩)) settled
      refine ⟨fun n h => added.1 (by rw [is]; exact .inl (low h)),closed2,fun n h t sub c m => ?_⟩
      exact inside added (fun a ha => high1 ha t sub c m) c h
    | true =>
      simp only [ite_true] at body
      obtain rfl := ok_injective body
      have none_ : w1.val = [] := by simpa [alloc.vec.Vec.is_empty] using empty
      have same : held x1 = held x := by
        refine Set.Subset.antisymm (fun n h => ?_) (by rw [is]; exact Set.subset_union_left)
        by_contra no
        have := (list n).mpr ⟨h,no⟩
        rw [none_] at this
        exact absurd this List.not_mem_nil
      refine ⟨by rw [same]; exact low,by rw [same]; exact closed,high1,?_⟩
      rw [same]
      intro n h
      rw [← same,is]
      exact .inr h

/-- Where metadata names a section for each kept one that refers to it, that set is what the first sections reach. -/
theorem least_reached (named : Id → Id → Prop) (s : Set Id) : Least edges (fun t => {n | ∃ a ∈ t, named a n}) s =
    {n | ∃ a ∈ s, Relation.ReflTransGen (fun a b => edges a b ∨ named a b) a n} := by
  ext n
  constructor
  · intro h
    refine h _ (fun a ha => ⟨a,ha,.refl⟩) ?_ ?_
    · rintro a b e ⟨x,hx,path⟩
      exact ⟨x,hx,path.tail (.inl e)⟩
    · rintro b ⟨a,⟨x,hx,path⟩,e⟩
      exact ⟨x,hx,path.tail (.inr e)⟩
  · rintro ⟨a,ha,path⟩ t sub closed names_
    induction path with
    | refl => exact sub ha
    | tail _ e ih => exact e.elim (fun e => closed _ _ e ih) fun e => names_ ⟨_,ih,e⟩

#print axioms least_reached
#print axioms mark_late_exact
end LateMarks
