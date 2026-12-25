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

private theorem search_map {σ μ : Type} {x : Search σ μ} {φ : σ → σ} (wants : ∀ s m, x.wants (φ s) m = x.wants s m) (grows : ∀ s m, x.grows (φ s) m = x.grows s m)
    (closed : ∀ s m, x.closed (φ s) m = x.closed s m) (stale : ∀ ns s m, x.stale ns (φ s) m = x.stale ns s m)
    (load : ∀ s m t, x.load s m = .ok t → x.load (φ s) m = .ok (φ t)) {s t : σ} {groups : List (List (List μ))}
    (ok : x.run s groups = .ok t) : x.run (φ s) groups = .ok (φ t) := by
  have takes : ∀ s l, x.takes (φ s) l = x.takes s l := fun s l => by unfold Search.takes; rw [wants,stale]
  have pass : ∀ {s ls t rest more}, Search.Pass x s ls t rest more → Search.Pass x (φ s) ls (φ t) rest more := by
    intro s ls t rest more h
    induction h with
    | done => exact .done _
    | take w l _ ih => rw [← grows]; exact .take ((takes ..).trans w) (load _ _ _ l) ih
    | skip w _ ih => rw [← closed]; exact .skip ((takes ..).trans w) ih
  have exhaust : ∀ {s pool t rest more}, Search.Exhausts x s pool t rest more → Search.Exhausts x (φ s) pool (φ t) rest more := by
    intro s pool t rest more h
    induction h with
    | stop p last => exact .stop (pass p) last
    | again p less _ ih => exact .again (pass p) less ih
  have round : ∀ {s pools t rest more}, Search.Rounds x s pools t rest more → Search.Rounds x (φ s) pools (φ t) rest more := by
    intro s pools t rest more h
    induction h with
    | done => exact .done _
    | next one _ ih => exact .next (exhaust one) ih
  have settle : ∀ {s pools t rest}, Search.Settles x s pools t rest → Search.Settles x (φ s) pools (φ t) rest := by
    intro s pools t rest h
    induction h with
    | stop p last => exact .stop (round p) last
    | again p many less _ ih => exact .again (round p) many less ih
  unfold Search.run at ok ⊢
  induction groups generalizing s with
  | nil => cases ok; rfl
  | cons g gs ih =>
    simp only [List.foldlM_cons] at ok ⊢
    obtain ⟨u,first,ok⟩ := bind_ok.mp ok
    obtain ⟨⟨v,left⟩,done,eq⟩ := bind_ok.mp first
    cases eq
    exact bind_ok.mpr ⟨_,bind_ok.mpr ⟨_,Search.settles_iff.mpr (settle (Search.settles_iff.mp done)),rfl⟩,ih ok⟩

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

private theorem load_more {c d : Choosing} {x : Candidate} (ok : c.load x = .ok d) : c.allowing.load x = .ok d.allowing := by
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

/-- If the link has a selection without the option, it has the same one with it. -/
theorem Request.choose_allowing {q : Request} {inputs : List Input} {c : Choosing} (ok : q.choose inputs = .ok c) :
    ({q with multiple := true} : Request).choose inputs = .ok c.allowing := by
  unfold choose at ok ⊢
  obtain ⟨b,start,ok⟩ := bind_ok.mp ok
  obtain ⟨t,asked,ok⟩ := bind_ok.mp ok
  unfold begin_ at start
  obtain ⟨u,added,start⟩ := bind_ok.mp start
  cases start
  refine bind_ok.mpr ⟨_,bind_ok.mpr ⟨u,add_more added,rfl⟩,bind_ok.mpr ⟨t,asked,?_⟩⟩
  obtain ⟨d,ran,eq⟩ := bind_ok.mp ok
  cases eq
  refine bind_ok.mpr ⟨_,search_map (x := Choosing.search) (φ := Choosing.allowing) (fun s m => by cases m <;> rfl) (fun s m => by cases m <;> rfl)
    (fun s m => by cases m <;> rfl) (fun _ s m => by cases m <;> rfl) (fun _ _ _ => load_more) ran,?_⟩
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

/-- A selection without the option has one strong definition of each name. -/
theorem Request.choose_single {q : Request} {inputs : List Input} {c : Choosing} (ok : q.choose inputs = .ok c)
    (strict : q.multiple = false) (plain : q.assigned = []) (machine : q.machine = .x86) : ¬c.Twice := by
  rintro ⟨n,f,g,i,j,a,b,s,t,apart,af,sf,bg,tg,oi,oj⟩
  obtain ⟨es,h,_⟩ := q.choose_chooses ok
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

#print axioms Request.choose_single
#print axioms Request.choose_allowing
end SystemLink
