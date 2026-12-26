import SystemLinkWinnerProofs

/-! Two strong definitions of a name. GNU ld's option for them says which one counts, and without it they are an error.
A selection that allows them reads the same files, so it can say what is wrong with a command that has no selection. -/
namespace SystemLink
open Std
open CoreLink (Offer Summary Table Search bind_ok)

/-- Two of the chosen files define a name, both strongly and in sections that stay, or one file does so twice. -/
def Choosing.Twice (c : Choosing) : Prop :=
  ∃ (n : String) (f g i j : Nat) (a b : ObjectFile) (s t : HashSet Nat), (f < g ∨ f = g ∧ i ≠ j) ∧
    c.files[f]? = some a ∧ c.dropped[f]? = some s ∧ c.files[g]? = some b ∧ c.dropped[g]? = some t ∧
    (⟨n,i,.regular false⟩ : Offer Claim) ∈ (a.summary s).offers ∧ (⟨n,j,.regular false⟩ : Offer Claim) ∈ (b.summary t).offers

/-! ## Allowing them changes no other link -/

private theorem settle_map {σ μ : Type} {x : Search σ μ} {φ : σ → σ} (wants : ∀ s m, x.wants (φ s) m = x.wants s m)
    (load : ∀ s m t, x.load s m = .ok t → x.load (φ s) m = .ok (φ t)) {s t : σ} {pools rest : List (List μ)}
:
    (x.round s pools = .ok (t,rest) → x.round (φ s) pools = .ok (φ t,rest)) ∧ (x.settle s pools = .ok (t,rest) → x.settle (φ s) pools = .ok (φ t,rest)) := by
  have sweep : ∀ (ms left : List μ) (s t : σ) (rest : List μ), x.sweep s ms left = .ok (t,rest) → x.sweep (φ s) ms left = .ok (φ t,rest) := by
    intro ms
    induction ms with
    | nil => intro left s t rest ok; simp only [Search.sweep,Except.ok.injEq,Prod.mk.injEq] at ok ⊢; exact ⟨by rw [ok.1],ok.2⟩
    | cons m ms ih =>
      intro left s t rest ok
      simp only [Search.sweep,wants] at ok ⊢
      split at ok <;> rename_i w
      · split at ok
        · rename_i u loaded; simp only [w,ite_true,load _ _ _ loaded]; exact ih _ _ _ _ ok
        · cases ok
      · simp only [w,Bool.false_eq_true,ite_false]; exact ih _ _ _ _ ok
  have exhaust : ∀ (n : Nat) (pool : List μ), pool.length = n → ∀ (s t : σ) (rest : List μ),
      x.exhaust s pool = .ok (t,rest) → x.exhaust (φ s) pool = .ok (φ t,rest) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro pool len s t rest ok
      unfold Search.exhaust at ok ⊢
      split at ok
      · cases ok
      · rename_i u left swept
        simp only [sweep _ _ _ _ _ swept]
        split at ok <;> rename_i less
        · simp only [less,ite_true]; exact ih _ (len ▸ less) _ rfl _ _ _ ok
        · cases ok; simp only [less,ite_false]
  have round : ∀ (pools : List (List μ)) (s t : σ) (rest : List (List μ)), x.round s pools = .ok (t,rest) →
      x.round (φ s) pools = .ok (φ t,rest) := by
    intro pools
    induction pools with
    | nil => intro s t rest ok; simp only [Search.round,Except.ok.injEq,Prod.mk.injEq] at ok ⊢; exact ⟨by rw [ok.1],ok.2⟩
    | cons p ps ih =>
      intro s t rest ok
      simp only [Search.round] at ok ⊢
      split at ok
      · cases ok
      · rename_i u left done
        simp only [exhaust _ _ rfl _ _ _ done]
        split at ok
        · cases ok
        · rename_i v more next
          cases ok
          simp only [ih _ _ _ next]
  have settle : ∀ (n : Nat) (pools : List (List μ)), Search.count pools = n → ∀ (s t : σ) (rest : List (List μ)),
      x.settle s pools = .ok (t,rest) → x.settle (φ s) pools = .ok (φ t,rest) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro pools len s t rest ok
      unfold Search.settle at ok ⊢
      split at ok
      · cases ok
      · rename_i u left done
        simp only [round _ _ _ _ done]
        split at ok <;> rename_i less
        · simp only [less,ite_true]; exact ih _ (len ▸ less) _ rfl _ _ _ ok
        · cases ok; simp only [less,ite_false]
  exact ⟨round pools s t rest,settle _ pools rfl s t rest⟩

private theorem fold_more {α β : Type} {f g : β → α → CoreLink.Result β} (more : ∀ b a c, f b a = .ok c → g b a = .ok c)
    {xs : List α} {b c : β} (ok : xs.foldlM f b = .ok c) : xs.foldlM g b = .ok c := by
  induction xs generalizing b with
  | nil => exact ok
  | cons x xs ih =>
    simp only [List.foldlM_cons] at ok ⊢
    obtain ⟨d,first,rest⟩ := bind_ok.mp ok
    exact bind_ok.mpr ⟨d,more _ _ _ first,ih rest⟩

private theorem join_more {m : Bool} {n : String} {a b : Claim} {r} (ok : Claim.join m n a b = .ok r) : Claim.join true n a b = .ok r := by
  cases m with
  | true => exact ok
  | false => unfold Claim.join at ok ⊢; split at ok <;> simp_all

private theorem add_more {m : Bool} {t u : Table Claim} {s : Summary Claim} (ok : t.add (Claim.join m) s = .ok u) :
    t.add (Claim.join true) s = .ok u := by
  unfold Table.add at ok ⊢
  obtain ⟨v,offered,needed⟩ := bind_ok.mp ok
  refine bind_ok.mpr ⟨v,fold_more (fun b o c ok => ?_) offered,needed⟩
  unfold Table.put at ok ⊢
  have defines : ∀ g h, Table.define (Claim.join m) (t.files.push s.path) t.files.size o g = .ok h →
      Table.define (Claim.join true) (t.files.push s.path) t.files.size o g = .ok h := by
    intro g h ok
    unfold Table.define at ok ⊢
    split at ok
    · exact ok
    · split at ok
      · cases ok
      · rename_i joined; simp only [join_more joined]; exact ok
  split at ok
  · split at ok
    · obtain ⟨h,one,two⟩ := bind_ok.mp ok
      exact bind_ok.mpr ⟨h,defines _ _ one,two⟩
    · cases ok
  · obtain ⟨h,one,two⟩ := bind_ok.mp ok
    exact bind_ok.mpr ⟨h,defines _ _ one,two⟩

/-- The same choice with the option. -/
def Choosing.allowing (c : Choosing) : Choosing := {c with multiple := true}

theorem Choosing.load_allowing {c d : Choosing} {x : Candidate} (ok : c.load x = .ok d) : c.allowing.load x = .ok d.allowing := by
  cases x with
  | object file always summary =>
    simp only [Choosing.load,Choosing.release_exact,Choosing.split_exact,bind_ok,pure,Except.pure,Except.ok.injEq] at ok ⊢
    obtain ⟨a,one,b,two,e,three,t,four,rfl⟩ := ok
    exact ⟨a,one,b,two,e,three,t,add_more four,rfl⟩
  | shared lib always summary =>
    simp only [Choosing.load,Choosing.split_exact,bind_ok,pure,Except.pure,Except.ok.injEq] at ok ⊢
    obtain ⟨a,one,t,two,rfl⟩ := ok
    exact ⟨a,one,t,add_more two,rfl⟩

private theorem arrange_allowing (c : Choosing) : c.arrange.allowing = c.allowing.arrange := by
  unfold Choosing.arrange Choosing.places Choosing.allowing; dsimp only; split <;> rfl

private theorem same_search {c d : Choosing} {pools rest : List (List Candidate)} :
    (Choosing.search.round c pools = .ok (d,rest) → Choosing.search.round c.allowing pools = .ok (d.allowing,rest)) ∧
      (Choosing.search.settle c pools = .ok (d,rest) → Choosing.search.settle c.allowing pools = .ok (d.allowing,rest)) :=
  settle_map (φ := Choosing.allowing) (fun s m => by cases m <;> rfl) fun _ _ _ => Choosing.load_allowing

private theorem asks_allowing {q : Request} {name : String} {c d : Choosing} (h : q.Asks c name d) :
    ({q with multiple := true} : Request).Asks c.allowing name d.allowing := by
  cases h with
  | known old => exact .known old
  | new wanted new added => exact .new wanted new added

private theorem round_allowing {q : Request} {inputs : List Input} {c d : Choosing} {left : List (List Candidate)} (h : q.Round c inputs d left) :
    ({q with multiple := true} : Request).Round c.allowing inputs d.allowing left := by
  induction h with
  | done => exact .done _
  | ask asked asks _ ih => exact .ask asked (asks_allowing asks) ih
  | search file once _ ih => exact .search file (Search.rounds_iff.mp (same_search.1 (Search.rounds_iff.mpr once))) ih

private theorem walk_allowing {q : Request} {inputs : List Input} {c d : Choosing} (ok : q.walk c inputs = .ok d) :
    ({q with multiple := true} : Request).walk c.allowing inputs = .ok d.allowing := by
  have walks := Request.walk_iff.mp ok
  clear ok
  apply Request.walk_iff.mpr
  induction walks with
  | done => exact .done _
  | ask asked asks _ ih => exact .ask asked (asks_allowing asks) ih
  | search file enters settled _ ih =>
    refine .search file ?_ (Search.settles_iff.mp (same_search.2 (Search.settles_iff.mpr settled))) ih
    cases enters with
    | plain names => exact .plain names
    | group names first => exact .group names (round_allowing first)

theorem Request.begin_allowing {q : Request} {c : Choosing} (ok : q.begin_ = .ok c) :
    ({q with multiple := true} : Request).begin_ = .ok c.allowing := by
  unfold begin_ at ok ⊢
  obtain ⟨t,added,ok⟩ := bind_ok.mp ok
  cases ok
  exact bind_ok.mpr ⟨t,add_more added,rfl⟩

/-- If the link has a selection without the option, it has the same one with it. -/
theorem Request.choose_allowing {q : Request} {inputs : List Input} {c : Choosing} (ok : q.choose inputs = .ok c) :
    ({q with multiple := true} : Request).choose inputs = .ok c.allowing := by
  unfold choose at ok ⊢
  obtain ⟨b,start,ok⟩ := bind_ok.mp ok
  obtain ⟨t,asked,ok⟩ := bind_ok.mp ok
  refine bind_ok.mpr ⟨_,begin_allowing start,bind_ok.mpr ⟨t,asked,?_⟩⟩
  obtain ⟨d,ran,ok⟩ := bind_ok.mp ok
  obtain ⟨v,all,eq⟩ := bind_ok.mp ok
  cases eq
  refine bind_ok.mpr ⟨_,walk_allowing ran,bind_ok.mpr ⟨v,all,?_⟩⟩
  rw [arrange_allowing]; rfl

/-! ## Without it there are none -/

private theorem filtered_places {α β : Type} {h : α → Option β} {xs : List α} {f g : Nat} {x y : β} (less : f < g)
    (one : (xs.filterMap h)[f]? = some x) (two : (xs.filterMap h)[g]? = some y) :
    ∃ (p q : Nat), p < q ∧ xs[p]?.bind h = some x ∧ xs[q]?.bind h = some y := by
  induction xs generalizing f g with
  | nil => simp at one
  | cons a xs ih =>
    cases ha : h a with
    | none =>
      simp only [List.filterMap_cons,ha] at one two
      obtain ⟨p,q,lt,l,r⟩ := ih less one two
      exact ⟨p+1,q+1,by omega,by simpa using l,by simpa using r⟩
    | some b =>
      simp only [List.filterMap_cons,ha] at one two
      obtain ⟨g,rfl⟩ : ∃ k, g = k+1 := ⟨g-1,by omega⟩
      simp only [List.getElem?_cons_succ] at two
      cases f with
      | zero =>
        simp only [List.getElem?_cons_zero] at one
        obtain ⟨z,hz,hy⟩ := List.mem_filterMap.mp (List.mem_of_getElem? two)
        obtain ⟨q,hq⟩ := List.mem_iff_getElem?.mp hz
        exact ⟨0,q+1,by omega,by simpa [ha] using one,by simp [hq,hy]⟩
      | succ f =>
        simp only [List.getElem?_cons_succ] at one
        obtain ⟨p,q,lt,l,r⟩ := ih (by omega) one two
        exact ⟨p+1,q+1,by omega,by simpa using l,by simpa using r⟩

private theorem tidy_same {a b : ObjectFile} (machine : a.machine = .x86) (ok : Tidy.run a = .ok b) : b = a := by
  unfold Tidy.run at ok
  simp only [machine] at ok
  exact (Except.ok.inj ok).symm

/-- A file of the link has entered it at some point, with these sections lost. -/
private theorem entry_of {q : Request} {inputs : List Input} {c : Choosing} {es : List Entered} (h : q.Chooses inputs c es) {f : Nat}
    {a : ObjectFile} {s : HashSet Nat} (file : c.files[f]? = some a) (lost : c.dropped[f]? = some s) :
    ∃ x, (es.filterMap Entered.object?)[f]? = some (x,a,s) := by
  rw [← Array.getElem?_toList,h.history.files,List.getElem?_map] at file
  rw [← Array.getElem?_toList,h.history.dropped,List.getElem?_map] at lost
  obtain ⟨⟨x,b,t⟩,at_,eq⟩ := Option.map_eq_some_iff.mp file
  rw [at_] at lost
  cases eq
  cases lost
  exact ⟨x,at_⟩

private theorem offered {q : Request} {inputs : List Input} {c : Choosing} {es : List Entered} (h : q.Chooses inputs c es)
    (machine : q.machine = .x86) {p : Nat} {x a : ObjectFile} {s : HashSet Nat} {o : Offer Claim}
    (at_ : es[p]?.bind Entered.object? = some (x,a,s)) (mem : o ∈ (a.summary s).offers) : (p+1,o) ∈ definitions q.base es o.name := by
  obtain ⟨e,he,eq⟩ := Option.bind_eq_some_iff.mp at_
  cases e with
  | shared => cases eq
  | object x' a' s' =>
    cases eq
    have same : a = x := by
      obtain ⟨before,after,split⟩ := List.append_of_mem (List.mem_of_getElem? he)
      exact tidy_same ((h.history.machine _ (List.mem_of_getElem? he)).trans (h.settings.2.trans machine)) (h.history.groups _ _ _ _ _ split).1
    subst same
    exact CoreLink.mem_offersOf.mpr ⟨_,by simp only [List.getElem?_cons_succ,List.getElem?_map,he]; rfl,mem,rfl⟩

private theorem one_only {α : Type} {xs : List α} {x y : α} (one : xs.length = 1) (hx : x ∈ xs) (hy : y ∈ xs) : x = y := by
  obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp one
  rw [List.mem_singleton.mp hx,List.mem_singleton.mp hy]

/-- The uniqueness argument needs the history of the selected files, independently of the archive search. -/
theorem Request.Chooses.single {q : Request} {inputs : List Input} {c : Choosing} {es : List Entered}
    (h : q.Chooses inputs c es)
    (strict : q.multiple = false) (plain : q.assigned = []) (machine : q.machine = .x86) : ¬c.Twice := by
  rintro ⟨n,f,g,i,j,a,b,s,t,apart,af,sf,bg,tg,oi,oj⟩
  obtain ⟨x,hx⟩ := entry_of h af sf
  obtain ⟨y,hy⟩ := entry_of h bg tg
  obtain ⟨p,r,hp,hr,ne⟩ : ∃ p r, (p+1,(⟨n,i,.regular false⟩ : Offer Claim)) ∈ definitions q.base es n ∧
      (r+1,(⟨n,j,.regular false⟩ : Offer Claim)) ∈ definitions q.base es n ∧ (p ≠ r ∨ i ≠ j) := by
    rcases apart with less | ⟨rfl,ne⟩
    · obtain ⟨p,r,lt,one,two⟩ := filtered_places less hx hy
      exact ⟨p,r,offered h machine one oi,offered h machine two oj,.inl (by omega)⟩
    · rw [af] at bg; rw [sf] at tg
      cases bg; cases tg
      obtain ⟨e,he,eq⟩ := List.mem_filterMap.mp (List.mem_of_getElem? hx)
      obtain ⟨p,hp⟩ := List.mem_iff_getElem?.mp he
      have at_ : es[p]?.bind Entered.object? = some (x,a,s) := by rw [hp]; exact eq
      exact ⟨p,p,offered h machine at_ oi,offered h machine at_ oj,.inr ne⟩
  obtain ⟨w,wins,claim,_⟩ := h.history.strong_exact h.sorted hp rfl (by simp [Request.base,plain])
  have one := wins.single (h.settings.1.trans strict) claim
  have same := one_only one (List.mem_filter.mpr ⟨hp,by simp⟩) (List.mem_filter.mpr ⟨hr,by simp⟩)
  simp only [Prod.mk.injEq,Offer.mk.injEq] at same
  rcases ne with ne | ne
  · exact ne (by omega)
  · exact ne same.2.2.1

/-- A selection without the option has one strong definition of each name. -/
theorem Request.choose_single {q : Request} {inputs : List Input} {c : Choosing} (ok : q.choose inputs = .ok c)
    (strict : q.multiple = false) (plain : q.assigned = []) (machine : q.machine = .x86) : ¬c.Twice := by
  obtain ⟨_,h,_⟩ := q.choose_chooses ok
  exact h.single strict plain machine

#print axioms Request.choose_single
#print axioms Request.choose_allowing
end SystemLink
