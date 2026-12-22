import LinkReferenceRiscVLayoutProofs

/-! Optimality of the outer RV64 search over legal placements and
generated transfer routes. A successful candidate need not be the
first one found, and its cost includes the padding of its own layout. -/
namespace LinkReference.RiscV.LayoutSearch
open Arch LinkObjects Relr.Elf RelaxSearch

variable {α σ : Type}

/-- Choose one successor per input. This records a single path
independently of the order in which the search visits its siblings. -/
inductive Path (next : σ → α → List σ) : List α → σ → σ → Prop where
  | done {s} : Path next [] s s
  | step {s t last a rows} : t ∈ next s a → Path next rows t last → Path next (a::rows) s last

def Routed (p : InputPlan) (cs : List Fixup) (q : InputPlan) : Prop :=
  ∃ changes, Path (stepRoute p) cs [] changes ∧ q ∈ routes p (!cs.isEmpty) changes

def Eligible (p : InputPlan) (cs : List Fixup) (q : InputPlan) : Prop :=
  Routed p cs q ∨ ∃ start last placedPlan,
    initial p = some start ∧
    Path (stepOrder p (fallthrough p)) p.job.parts start last ∧
    placed p (fallthrough p) last = some placedPlan ∧ Routed placedPlan cs q

private def Beats (s : Score) (b : Winner) := ∃ x, b = some x ∧ covers x.cost s

private def Meets (s : Score) (p : InputPlan) :=
  ∃ j, p.finish = .ok j ∧ covers (score j) s

private theorem better {s b p} (h : Beats s b ∨ Meets s p) : Beats s (consider b p) := by
  unfold consider
  split
  · rename_i reason failed
    rcases h with old | ⟨_,ok,_⟩
    · exact old
    rw [failed] at ok
    contradiction
  · rename_i j linked
    have good : Beats s b ∨ covers (score j) s := by
      rcases h with old | ⟨other,ok,le⟩
      · exact .inl old
      rw [linked] at ok
      cases ok
      exact .inr le
    dsimp only
    split
    · rename_i keep
      rcases good with old | le
      · exact old
      simp only [Option.any_eq_true] at keep
      obtain ⟨x,found,top⟩ := keep
      exact ⟨x,found,covers_trans top le⟩
    · rename_i replace
      refine ⟨_,rfl,?_⟩
      rcases good with ⟨x,rfl,le⟩ | le
      · have rev : covers (score j) x.cost := by
          simp [covers] at replace ⊢
          omega
        exact covers_trans rev le
      exact le

private theorem sweep (s : Score) (good : α → Prop) (f : Winner → α → Winner)
    (step : ∀ a b, Beats s b ∨ good a → Beats s (f b a))
    (xs : List α) (b : Winner) (h : Beats s b ∨ ∃ a ∈ xs, good a) :
    Beats s (xs.foldl f b) := by
  induction xs generalizing b with
  | nil => simpa using h
  | cons a xs ih =>
    rw [List.foldl_cons]
    apply ih
    rcases h with old | ⟨x,m,ok⟩
    · exact .inl (step a b (.inl old))
    rcases List.mem_cons.mp m with rfl | tail
    · exact .inl (step _ b (.inr ok))
    exact .inr ⟨x,tail,ok⟩

private theorem searched (s : Score) (next : σ → α → List σ) (visit : σ → Winner → Winner)
    (good : σ → Prop) (step : ∀ x b, Beats s b ∨ good x → Beats s (visit x b))
    (rows : List α) (start : σ) (best : Winner)
    (h : Beats s best ∨ ∃ last, Path next rows start last ∧ good last) :
    Beats s (search next visit rows start best) := by
  induction rows generalizing start best with
  | nil =>
    rw [search]
    apply step
    rcases h with old | ⟨_,done,ok⟩
    · exact .inl old
    cases done
    exact .inr ok
  | cons a rows ih =>
    rw [search]
    apply sweep s (fun x => ∃ last, Path next rows x last ∧ good last) _
      (fun x b => ih x b)
    rcases h with old | ⟨last,path,ok⟩
    · exact .inl old
    cases path with
    | step mem rest => exact .inr ⟨_,mem,last,rest,ok⟩

private theorem routed {s b p cs} (h : Beats s b ∨ ∃ q, Routed p cs q ∧ Meets s q) :
    Beats s (forOrder p cs b) := by
  apply searched s (stepRoute p) _
    (fun changes => ∃ q ∈ routes p (!cs.isEmpty) changes, Meets s q)
    (fun _ _ => sweep s (Meets s) consider (fun _ _ => better) _ _)
  rcases h with old | ⟨q,⟨changes,path,mem⟩,ok⟩
  · exact .inl old
  exact .inr ⟨changes,path,q,mem,ok⟩

private def PlacedChoice (s : Score) (p : InputPlan) (cs : List Fixup) (last : Order) :=
  ∃ x, placed p (fallthrough p) last = some x ∧ ∃ q, Routed x cs q ∧ Meets s q

private theorem selected {s p cs q} (ok : Eligible p cs q) (met : Meets s q) :
    Beats s (optimize p cs) := by
  unfold optimize
  cases beginAt : initial p with
  | none =>
    rcases ok with route | ⟨_,_,_,start,_⟩
    · exact routed (.inr ⟨q,route,met⟩)
    rw [beginAt] at start
    contradiction
  | some start =>
    apply searched s (stepOrder p (fallthrough p)) _ (PlacedChoice s p cs)
    · intro last b h
      cases done : placed p (fallthrough p) last with
      | none =>
        rcases h with old | ⟨_,linked,_⟩
        · exact old
        rw [done] at linked
        contradiction
      | some x =>
        apply routed
        rcases h with old | ⟨other,linked,rest⟩
        · exact .inl old
        rw [done] at linked
        cases linked
        exact .inr rest
    rcases ok with route | ⟨other,last,x,fromStart,path,done,route⟩
    · exact .inl (routed (.inr ⟨q,route,met⟩))
    rw [beginAt] at fromStart
    cases fromStart
    exact .inr ⟨last,path,x,done,q,route,met⟩

/-- Any legal complete order and route that links gives an upper bound
on the selected page-rounded extent. If the extents tie, the comparison
also includes the file-backed bytes of all loads. -/
theorem layout_minimum {p : InputPlan} {extend : Bool} {q j}
    (eligible : let input := {p with arch := backend p.arch}
                Eligible input (controls input extend) q)
    (linked : q.finish = .ok j) :
    ∃ out result, prepare p extend = .ok out ∧ out.finish = .ok result ∧
      covers (score result) (score j) ∧ fileEnd result ≤ fileEnd j := by
  obtain ⟨x,chosen,le⟩ := selected eligible (s := score j) ⟨j,linked,covers_self _⟩
  obtain ⟨result,valid,cost⟩ := x.checked
  rw [← cost] at le
  refine ⟨x.plan,result,?_,valid,le,?_⟩
  · simp [prepare,chosen,pure,Except.pure]
  simp [covers,score] at le
  omega

end LinkReference.RiscV.LayoutSearch
