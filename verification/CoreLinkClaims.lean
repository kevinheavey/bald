import CoreLinkTable

/-! The table of names as a function of what entered it. The choice for a name
is the result of a contest between the definitions of that name alone, in the
order of the files, and the marks say exactly whether some file asked. -/
namespace CoreLink
open Std

/-- One more definition competes with the choice so far. -/
def contest (join : Join δ) (name : String) (c : Option (Choice δ)) (e : Nat × Offer δ) : Result (Option (Choice δ)) :=
  match c with
  | none => .ok (some ⟨e.1,e.2.symbol,e.2.claim⟩)
  | some c =>
    match join name c.claim e.2.claim with
    | .error x => .error x
    | .ok (replace,claim) => .ok (some (if replace then ⟨e.1,e.2.symbol,claim⟩ else {c with claim}))

def winner (join : Join δ) (name : String) (es : List (Nat × Offer δ)) : Result (Option (Choice δ)) :=
  es.foldlM (contest join name) none

/-- A contest ends with a choice as soon as there is an entry. -/
theorem winner_some {join : Join δ} {name : String} {es : List (Nat × Offer δ)} {c : Option (Choice δ)}
    (ok : winner join name es = .ok c) : c.isSome = !es.isEmpty := by
  have grow : ∀ (es : List (Nat × Offer δ)) (a c : Option (Choice δ)), es.foldlM (contest join name) a = .ok c →
      c.isSome = (a.isSome || !es.isEmpty) := by
    intro es
    induction es with
    | nil => intro a c ok; cases ok; simp
    | cons e es ih =>
      intro a c ok
      obtain ⟨b,one,ok⟩ := bind_ok.mp (by simpa only [List.foldlM_cons] using ok)
      rw [ih b c ok]
      have : b.isSome := by
        unfold contest at one
        split at one
        · cases one; rfl
        · split at one <;> cases one; rfl
      simp [this]
  simpa using grow es none c ok

theorem winner_none {join : Join δ} {n : String} {es : List (Nat × Offer δ)} (h : winner join n es = .ok none) : es = [] := by
  simpa using winner_some h

/-- The definitions of a name, each with the number of its file. -/
def offersOf (ss : List (Summary δ)) (name : String) : List (Nat × Offer δ) :=
  ss.zipIdx.flatMap fun (s,i) => (s.offers.toList.filter (·.name == name)).map (i,·)

theorem mem_offersOf {ss : List (Summary δ)} {name : String} {i : Nat} {o : Offer δ} :
    (i,o) ∈ offersOf ss name ↔ ∃ s, ss[i]? = some s ∧ o ∈ s.offers ∧ o.name = name := by
  simp only [offersOf,List.mem_flatMap,List.mem_map,List.mem_filter,Array.mem_toList_iff,beq_iff_eq,Prod.mk.injEq,Prod.exists,
    List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨s,j,h,p,⟨hp,eq⟩,rfl,rfl⟩
    exact ⟨s,h,hp,eq⟩
  · rintro ⟨s,h,hp,eq⟩
    exact ⟨s,i,h,o,⟨hp,eq⟩,rfl,rfl⟩

theorem offersOf_snoc (ss : List (Summary δ)) (s : Summary δ) (name : String) :
    offersOf (ss++[s]) name = offersOf ss name ++ (s.offers.toList.filter (·.name == name)).map (ss.length,·) := by
  simp [offersOf,List.zipIdx_append]

namespace Table

private theorem named_find {t : Table δ} (exact : t.Exact) (n : String) : ((t.find? n).getD {name := n}).name = n := by
  cases h : t.find? n with
  | none => rfl
  | some g => exact find_name exact h

/-- The table is what the summaries `ss` make of it, with the requests `ds`. -/
structure Settled (join : Join δ) (t : Table δ) (ss : List (Summary δ)) (ds : List Demand) : Prop where
  exact : t.Exact
  files : t.files.size = ss.length
  chosen : ∀ n, winner join n (offersOf ss n) = .ok ((t.find? n).bind (·.chosen))
  pulls : ∀ n, (t.find? n).any (·.pulls) = true ↔ ∃ d ∈ ds, d.name = n ∧ d.pulls = true
  strict : ∀ n, (t.find? n).any (·.strict) = true ↔ ∃ d ∈ ds, d.name = n ∧ d.strict = true
  /-- The table has the names with a definition and those that somebody asks for. -/
  there : ∀ n, (t.find? n).isSome = true ↔ ((t.find? n).bind (·.chosen)).isSome = true ∨ ∃ d ∈ ds, d.name = n

variable {join : Join δ} {t u : Table δ} {ss : List (Summary δ)} {ds : List Demand}

theorem empty_settled : Settled join ({} : Table δ) [] [] :=
  ⟨empty_sound.exact,rfl,fun n => by simp [offersOf,winner,find?,pure,Except.pure],fun n => by simp [find?],
    fun n => by simp [find?],fun n => by simp [find?]⟩

theorem need_settled {more : List Demand} (h : t.Settled join ss ds) (ok : t.need more = .ok u) :
    u.Settled join ss (ds++more) := by
  induction more generalizing t ds with
  | nil => cases ok; simpa using h
  | cons d more ih =>
    obtain ⟨v,one,ok⟩ := bind_ok.mp (by simpa only [need,List.foldlM_cons] using ok)
    obtain ⟨ev,fv,g,hg,look⟩ := put_exact h.exact (fun _ _ e => by cases e; rfl) one
    cases hg
    have step : v.Settled join ss (ds++[d]) := by
      refine ⟨ev,by rw [fv]; exact h.files,fun n => ?_,fun n => ?_,fun n => ?_,fun n => ?_⟩
      · rw [h.chosen n,look n]
        split
        · rename_i e; subst e
          cases t.find? d.name <;> rfl
        · rfl
      · have old := h.pulls n
        rw [look n]
        by_cases e : n = d.name
        · subst e
          simp only [ite_true,Option.any_some,Bool.or_eq_true,List.mem_append,List.mem_singleton]
          cases hf : t.find? d.name with
          | none => simp only [hf,Option.any_none,Bool.false_eq_true,false_iff] at old; simp; grind
          | some g => simp only [hf,Option.any_some] at old; simp; grind
        · rw [ite_eq_right e,old]; simp; grind
      · have old := h.strict n
        rw [look n]
        by_cases e : n = d.name
        · subst e
          simp only [ite_true,Option.any_some,Bool.or_eq_true,List.mem_append,List.mem_singleton]
          cases hf : t.find? d.name with
          | none => simp only [hf,Option.any_none,Bool.false_eq_true,false_iff] at old; simp; grind
          | some g => simp only [hf,Option.any_some] at old; simp; grind
        · rw [ite_eq_right e,old]; simp; grind
      · have old := h.there n
        rw [look n]
        by_cases e : n = d.name
        · subst e
          rw [ite_eq_left rfl]
          exact iff_of_true rfl (.inr ⟨d,by simp,rfl⟩)
        · rw [ite_eq_right e,old]
          refine or_congr Iff.rfl ⟨fun ⟨c,hc,eq⟩ => ⟨c,List.mem_append_left _ hc,eq⟩,fun ⟨c,hc,eq⟩ => ?_⟩
          rcases List.mem_append.mp hc with hc | hc
          · exact ⟨c,hc,eq⟩
          · cases List.mem_singleton.mp hc; exact absurd eq.symm e
    have := ih step ok
    rwa [List.append_assoc] at this

private theorem define_contest {files : Array String} {file : Nat} {o : Offer δ} {g g' : Global δ}
    (ok : define join files file o g = .ok g') :
    contest join g.name g.chosen (file,o) = .ok g'.chosen ∧ g'.name = g.name ∧ g'.pulls = g.pulls ∧ g'.strict = g.strict := by
  unfold define at ok
  unfold contest
  split at ok
  · rename_i e; cases ok; simp [e]
  · rename_i c e
    rw [e]
    simp only
    split at ok
    · cases ok
    · rename_i j; cases ok; simp [j]

private theorem offers_settled {files : Array String} {file : Nat} {os : List (Offer δ)} {start : String → List (Nat × Offer δ)}
    (exact : t.Exact) (chosen : ∀ n, winner join n (start n) = .ok ((t.find? n).bind (·.chosen)))
    (ok : os.foldlM (fun t o => t.put o.name (define join files file o)) t = .ok u) :
    u.Exact ∧ u.files = t.files ∧
      (∀ n, winner join n (start n ++ (os.filter (·.name == n)).map (file,·)) = .ok ((u.find? n).bind (·.chosen))) ∧
      ∀ n, (u.find? n).any (·.pulls) = (t.find? n).any (·.pulls) ∧ (u.find? n).any (·.strict) = (t.find? n).any (·.strict) ∧
        ((u.find? n).isSome = true ↔ (t.find? n).isSome = true ∨ ((u.find? n).bind (·.chosen)).isSome = true) := by
  induction os generalizing t start with
  | nil => cases ok; exact ⟨exact,rfl,by simpa using chosen,fun n => ⟨rfl,rfl,by cases u.find? n <;> simp⟩⟩
  | cons o os ih =>
    obtain ⟨v,one,ok⟩ := bind_ok.mp (by simpa only [List.foldlM_cons] using ok)
    obtain ⟨ev,fv,g,hg,look⟩ := put_exact exact (fun _ _ e => (define_contest e).2.1) one
    obtain ⟨won,_,pull,strict⟩ := define_contest hg
    rw [named_find exact] at won
    have next : ∀ n, winner join n (start n ++ if o.name == n then [(file,o)] else []) =
        .ok ((v.find? n).bind (·.chosen)) := fun n => by
      rw [look n]
      by_cases e : n = o.name
      · subst e
        have was := chosen o.name
        unfold winner at was ⊢
        have : ((t.find? o.name).getD {name := o.name}).chosen = (t.find? o.name).bind (·.chosen) := by
          cases t.find? o.name <;> rfl
        rw [this] at won
        simp [List.foldlM_append,was,won,Bind.bind,Except.bind,pure,Except.pure]
      · have : (o.name == n) = false := by simpa using Ne.symm e
        rw [this,ite_eq_right e]
        simpa using chosen n
    obtain ⟨eu,fu,cu,mu⟩ := ih ev next ok
    refine ⟨eu,fu.trans fv,fun n => ?_,fun n => ?_⟩
    · rw [← cu n]
      congr 1
      by_cases e : (o.name == n) = true <;> simp [e]
    · refine ⟨?_,?_,?_⟩
      · rw [(mu n).1,look n]
        split
        · rename_i e; subst e
          rw [Option.any_some,pull]
          cases t.find? o.name <;> rfl
        · rfl
      · rw [(mu n).2.1,look n]
        split
        · rename_i e; subst e
          rw [Option.any_some,strict]
          cases t.find? o.name <;> rfl
        · rfl
      · rw [(mu n).2.2,look n]
        by_cases e : n = o.name
        · subst e
          have some_ : ((u.find? o.name).bind (·.chosen)).isSome = true := by
            have won := cu o.name
            cases c : (u.find? o.name).bind (·.chosen) with
            | some _ => rfl
            | none =>
              rw [c] at won
              have := winner_none won
              simp at this
          simp [some_]
        · rw [ite_eq_right e]

theorem add_settled {s : Summary δ} (h : t.Settled join ss ds) (ok : t.add join s = .ok u) :
    u.Settled join (ss++[s]) (ds++s.demands.toList) := by
  obtain ⟨v,offers,needs⟩ := bind_ok.mp ok
  obtain ⟨ev,fv,cv,mv⟩ := offers_settled (t := {t with files := t.files.push s.path}) h.exact h.chosen offers
  refine need_settled ⟨ev,by rw [fv]; simp [h.files],fun n => ?_,fun n => ?_,fun n => ?_,fun n => ?_⟩ needs
  · rw [offersOf_snoc,← h.files]; exact cv n
  · rw [(mv n).1]; exact h.pulls n
  · rw [(mv n).2.1]; exact h.strict n
  · rw [(mv n).2.2]
    have more : ((t.find? n).bind (·.chosen)).isSome = true → ((v.find? n).bind (·.chosen)).isSome = true := fun some_ => by
      cases c : (v.find? n).bind (·.chosen) with
      | some _ => rfl
      | none =>
        have won := cv n
        rw [c] at won
        have none_ := List.append_eq_nil_iff.mp (winner_none won)
        have old := h.chosen n
        rw [none_.1] at old
        have old : none = (t.find? n).bind (·.chosen) := Except.ok.inj old
        rw [← old] at some_; cases some_
    show (t.find? n).isSome = true ∨ _ ↔ _
    rw [h.there n]
    constructor
    · rintro ((a | a) | a)
      · exact .inl (more a)
      · exact .inr a
      · exact .inl a
    · rintro (a | a)
      · exact .inr a
      · exact .inl (.inr a)

theorem Settled.sound_choice (h : t.Settled join ss ds) {n : String} {g : Global δ} (at_ : t.find? n = some g) :
    winner join n (offersOf ss n) = .ok g.chosen := by simpa [at_] using h.chosen n

end Table

namespace Table
variable {join : Join δ} {t : Table δ} {ss : List (Summary δ)} {ds : List Demand}

/-- A name is missing if no file defines it and one asks archives for it. -/
theorem Settled.missing (h : t.Settled join ss ds) (n : String) :
    (t.find? n).any Global.missing = true ↔
      (∀ s ∈ ss, ∀ o ∈ s.offers, o.name ≠ n) ∧ ∃ d ∈ ds, d.name = n ∧ d.pulls = true := by
  have none_ : (∀ s ∈ ss, ∀ o ∈ s.offers, o.name ≠ n) ↔ offersOf ss n = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    constructor
    · rintro h ⟨i,o⟩ mem
      obtain ⟨s,hs,ho,eq⟩ := mem_offersOf.mp mem
      exact h s (List.mem_of_getElem? hs) o ho eq
    · intro h s hs o ho eq
      obtain ⟨i,hi⟩ := List.getElem?_of_mem hs
      exact h (i,o) (mem_offersOf.mpr ⟨s,hi,ho,eq⟩)
  have won := winner_some (h.chosen n)
  rw [none_,← h.pulls n]
  cases hf : t.find? n with
  | none => simp
  | some g =>
    simp only [hf,Option.bind_some] at won
    cases hc : g.chosen <;> cases ho : offersOf ss n <;> simp_all [Global.missing]

/-- An archive member is wanted exactly if it defines a missing name. -/
theorem Settled.wants_exact (h : t.Settled join ss ds) (s : Summary δ) :
    t.wants s = true ↔ ∃ o ∈ s.offers, (∀ r ∈ ss, ∀ p ∈ r.offers, p.name ≠ o.name) ∧
      ∃ d ∈ ds, d.name = o.name ∧ d.pulls = true := by
  unfold wants
  simp only [Array.any_eq_true',h.missing]

end Table
end CoreLink
