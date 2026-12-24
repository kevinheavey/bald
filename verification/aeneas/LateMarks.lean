import ChaseWaiting

/-! The last marking of a link: the late roots, then what kept metadata names, until it names no other section. -/
open Aeneas Aeneas.Std Result bald_gc_closure bald_gc_unwind.late
open ScanFrames ChaseWaiting
namespace LateMarks
variable {L : Type} {late : Late L} {held : L → Set Id} {Owed : L → Prop} {edges : Id → Id → Prop} {names : Set Id → Set Id}

/-- What the steps do to the marks. `Owed` says that the worklist has every marked section with an edge still to follow,
and `names s` are the sections that metadata names if exactly the sections `s` are kept. -/
structure Steps (late : Late L) (held : L → Set Id) (Owed : L → Prop) (edges : Id → Id → Prop) (names : Set Id → Set Id) : Prop where
  settle : ∀ l l', late.settle l = ok l' → Owed l → Added edges (held l) (held l') ∧ Closed edges (held l')
  metadata : ∀ l b l', late.metadata l = ok (b,l') → Closed edges (held l) →
    held l' = held l ∪ names (held l) ∧ Owed l' ∧ (b = false → held l' = held l)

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

/-- The last marking gives the least such set. Without metadata it is the closure under the edges. -/
theorem mark_late_exact (steps : Steps late held Owed edges names) (monotone : ∀ s t, s ⊆ t → names s ⊆ names t) (roots metadata : Bool)
    {l l' : L} (first : if roots then Owed l else Closed edges (held l)) (run : mark_late late l roots metadata = ok l') :
    held l' = Least edges (if metadata then names else fun _ => ∅) (held l) := by
  unfold mark_late at run
  obtain ⟨l1,settled,run⟩ := split run
  have start : Added edges (held l) (held l1) ∧ Closed edges (held l1) := by
    cases roots with
    | true => exact steps.settle _ _ settled first
    | false => obtain rfl := ok_injective settled; exact ⟨.refl _ _,first⟩
  cases metadata with
  | false =>
    obtain rfl := ok_injective run
    ext n
    exact ⟨fun h t sub closed _ => inside start.1 sub closed h,fun h => h _ start.1.1 start.2 (Set.empty_subset _)⟩
  | true =>
    simp only [ite_true] at run ⊢
    unfold mark_late_loop at run
    have last := PartialLoop.returns
      (inv := fun x : L => held l ⊆ held x ∧ Closed edges (held x) ∧ held x ⊆ Least edges names (held l))
      (post := fun y : L => held l ⊆ held y ∧ Closed edges (held y) ∧ held y ⊆ Least edges names (held l) ∧ names (held y) ⊆ held y)
      ?_ ⟨start.1.1,start.2,fun n h t sub closed _ => inside start.1 sub closed h⟩ run
    · exact Set.Subset.antisymm last.2.2.1 fun n h => h _ last.1 last.2.1 last.2.2.2
    clear run
    rintro x r ⟨low,closed,high⟩ body
    unfold mark_late_loop.body at body
    obtain ⟨⟨b,x1⟩,named,body⟩ := split body
    obtain ⟨is,owed,quiet⟩ := steps.metadata _ _ _ named closed
    have high1 : held x1 ⊆ Least edges names (held l) := by
      rw [is]
      rintro n (h | h)
      · exact high h
      · exact fun t sub c m => m (monotone _ _ (fun a ha => high ha t sub c m) h)
    cases b with
    | true =>
      obtain ⟨x2,settled,body⟩ := split body
      obtain rfl := ok_injective body
      obtain ⟨added,closed2⟩ := steps.settle _ _ settled owed
      refine ⟨fun n h => added.1 (by rw [is]; exact .inl (low h)),closed2,fun n h t sub c m => ?_⟩
      exact inside added (fun a ha => high1 ha t sub c m) c h
    | false =>
      obtain rfl := ok_injective body
      have same := quiet rfl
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
