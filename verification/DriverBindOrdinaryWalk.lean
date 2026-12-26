import DriverTwiceBind

/-! Exact observations of the strict regular walk on independent definitions.
The file number comes from the outer list, so empty summaries still count. -/
namespace LinkReference.Equivalence.DriverBindOrdinary
open CoreLink DriverTwicePair

def Offers (rs : Rows) (n : String) (f j : Nat) : Prop :=
  ∃ os, rs[f]? = some os ∧ (⟨n,j,.regular false⟩ : Offer SystemLink.Claim) ∈ os

private abbrev Event := Nat × Offer SystemLink.Claim

private def events (rs : Rows) : List Event :=
  rs.zipIdx.flatMap fun row => row.1.map (row.2,·)

private theorem event {rs : Rows} {f : Nat} {o : Offer SystemLink.Claim} :
    (f,o) ∈ events rs ↔ ∃ os, rs[f]? = some os ∧ o ∈ os := by
  constructor
  · intro mem
    obtain ⟨⟨os,i⟩,row,hit⟩ := List.mem_flatMap.mp mem
    obtain ⟨x,h,eq⟩ := List.mem_map.mp hit
    cases eq
    exact ⟨os,List.mem_zipIdx_iff_getElem?.mp row,h⟩
  · rintro ⟨os,row,h⟩
    exact List.mem_flatMap.mpr ⟨(os,f),List.mem_zipIdx_iff_getElem?.mpr row,
      List.mem_map.mpr ⟨o,h,rfl⟩⟩

private theorem once {rs : Rows} (nodup : ∀ os ∈ rs, os.Nodup) :
    (events rs).Nodup := by
  have indices : (rs.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  refine List.pairwise_flatMap.mpr ⟨?_,(List.pairwise_map.mp indices).imp ?_⟩
  · rintro ⟨os,i⟩ row
    have h := nodup os (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp row))
    exact List.pairwise_map.mpr (h.imp fun {_ _} ne eq => ne (congrArg Prod.snd eq))
  · intro a b ne
    intro e l y r same
    subst y
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp l
    obtain ⟨_,_,eq⟩ := List.mem_map.mp r
    exact ne (congrArg Prod.fst eq.symm)

private def step (n : String) (s : Walk) (e : Event) := visit false n e.1 s e.2

private theorem skip {n : String} {xs : List Event}
    (absent : ∀ e ∈ xs, e.2.name ≠ n) (s : Walk) :
    xs.foldl (step n) s = s := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    have ne := absent e (.head _)
    have same : step n s e = s := by
      unfold step visit
      cases e.2.claim <;> simp [ne]
    rw [List.foldl_cons,same]
    exact ih fun x h => absent x (.tail _ h)

/-- On these inputs every spelling has either one clean hit or no effect at all. -/
theorem exactWalk {rs : Rows} (plain : ∀ os ∈ rs, ∀ o ∈ os, o.claim = .regular false)
    (nodup : ∀ os ∈ rs, os.Nodup)
    (unique : ∀ n f j g s, Offers rs n f j → Offers rs n g s → f = g ∧ j = s) :
    clean rs (walk false rs) = true ∧
    ∀ n f j, (walk false rs n).winner = some (f,j) ↔ Offers rs n f j := by
  have run (n : String) : walk false rs n = (events rs).foldl (step n) {} := by
    simp only [walk,events,List.foldl_flatMap,List.foldl_map,step]
  have offered (e : Event) (mem : e ∈ events rs) :
      e.2.claim = .regular false ∧ Offers rs e.2.name e.1 e.2.symbol := by
    obtain ⟨f,⟨n,j,c⟩⟩ := e
    obtain ⟨os,row,hit⟩ := event.mp mem
    have h : c = .regular false := plain os (List.mem_of_getElem? row) _ hit
    subst c
    exact ⟨rfl,os,row,hit⟩
  have result (n : String) : (walk false rs n).collision = false ∧
      ∀ f j, (walk false rs n).winner = some (f,j) ↔ Offers rs n f j := by
    rw [run]
    by_cases hit : ∃ f j, Offers rs n f j
    · obtain ⟨f,j,h⟩ := hit
      let x : Event := (f,⟨n,j,.regular false⟩)
      have mem : x ∈ events rs := event.mpr h
      have only (e : Event) (m : e ∈ events rs) (eq : e.2.name = n) : e = x := by
        obtain ⟨claim,o⟩ := offered e m
        rw [eq] at o
        obtain ⟨a,b⟩ := unique n _ _ _ _ o h
        obtain ⟨g,⟨name,s,c⟩⟩ := e
        change g = f at a
        change s = j at b
        change name = n at eq
        change c = .regular false at claim
        rw [a,b,eq,claim]
      obtain ⟨l,r,split⟩ := List.mem_iff_append.mp mem
      have nd := once nodup
      rw [split] at nd ⊢
      obtain ⟨_,rest,apart⟩ := List.nodup_append.mp nd
      have left : ∀ e ∈ l, e.2.name ≠ n := by
        intro e m eq
        exact apart e m x (.head _) (only e (by rw [split]; exact List.mem_append_left _ m) eq)
      have right : ∀ e ∈ r, e.2.name ≠ n := by
        intro e m eq
        have same := only e (by rw [split]; exact List.mem_append_right _ (.tail _ m)) eq
        exact (List.nodup_cons.mp rest).1 (same ▸ m)
      rw [List.foldl_append,skip left,List.foldl_cons,skip right]
      have update : step n {} x = ⟨.strong,some (f,j),false⟩ := by
        simp [step,x,visit,LinkBinding.Mir.select]
      rw [update]
      refine ⟨rfl,fun g s => ⟨fun eq => ?_,fun hg => ?_⟩⟩
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
        exact h
      · obtain ⟨rfl,rfl⟩ := unique n f j g s h hg
        rfl
    · have absent : ∀ e ∈ events rs, e.2.name ≠ n := by
        intro e m eq
        exact hit ⟨_,_,eq ▸ (offered e m).2⟩
      rw [skip absent]
      exact ⟨rfl,fun f j => ⟨fun eq => (by cases eq),fun h => (hit ⟨f,j,h⟩).elim⟩⟩
  exact ⟨List.all_eq_true.mpr fun _ _ => List.all_eq_true.mpr fun o _ =>
    by simp [(result o.name).1],fun n => (result n).2⟩

#print axioms exactWalk
end LinkReference.Equivalence.DriverBindOrdinary
