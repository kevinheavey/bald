import PeQueueWalk
import PeQueueParts

/-! The alternates of the Lean linker in the order of their names, and the chains of them, are those of the model. -/
open PeLink CoreLink
namespace PeQueueRust
open PeQueue (State Setting Named Sim declares)

/-- The spelling of a pair. -/
def spelled (g : Setting) (p : Nat × Nat) : String × String := (g.spell p.1,g.spell p.2)

/-- Leave out what is there twice in a row. -/
def squeeze : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | a::l => match squeeze l with
    | [] => [a]
    | b::r => if a = b then b::r else a::b::r

theorem squeeze_mem (l : List (Nat × Nat)) (x : Nat × Nat) : x ∈ squeeze l ↔ x ∈ l := by
  induction l with
  | nil => simp [squeeze]
  | cons a l ih =>
    unfold squeeze
    split
    · rename_i e; rw [e] at ih; simp at ih; simp [ih]
    · rename_i b r e
      rw [e] at ih
      split
      · rename_i ab; subst ab; rw [ih]; simp; rintro rfl; exact ih.mp (by simp)
      · rw [List.mem_cons,ih,List.mem_cons]

theorem squeeze_head (l : List (Nat × Nat)) : (squeeze l).head? = l.head? := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold squeeze
    split
    · rfl
    · split
      · rename_i ab; subst ab; rfl
      · rfl

/-- A pass over the pairs does nothing more for one that comes again at once. -/
theorem pass_squeeze {pick : State → Nat × Nat → Bool} (once : ∀ s p, pick s p = true → pick (s.alias p.1 p.2) p = false) (l : List (Nat × Nat)) :
    ∀ s : State, s.pass pick (squeeze l) = s.pass pick l := by
  have step : ∀ (s : State) p r, s.pass pick (p::r) = (if pick s p then s.alias p.1 p.2 else s).pass pick r := fun _ _ _ => rfl
  induction l with
  | nil => intro s; rfl
  | cons a l ih =>
    intro s
    unfold squeeze
    split
    · rename_i e
      rw [step,step,← ih,e]
    · rename_i b r e
      split
      · rename_i ab
        subst ab
        rw [step s a l,← ih,e,step,step]
        congr 1
        cases yes : pick s a with
        | false => simp [yes]
        | true => simp [once s a yes]
      · rw [step s a (b::r),step s a l,← ih,e]

theorem declares_names (ps : List (Nat × Nat)) : ∀ s : State, (s.declared.map (·.1)).Nodup → ((ps.foldl State.declare s).declared.map (·.1)).Nodup ∧
    (∀ x ∈ (ps.foldl State.declare s).declared, x ∈ s.declared ∨ x ∈ ps) ∧
    (∀ x ∈ s.declared, x ∈ (ps.foldl State.declare s).declared) ∧ ∀ p ∈ ps, ∃ q ∈ (ps.foldl State.declare s).declared, q.1 = p.1 := by
  induction ps with
  | nil => intro s h; exact ⟨h,fun _ m => .inl m,fun _ m => m,by simp⟩
  | cons p ps ih =>
    intro s h
    rw [List.foldl_cons]
    unfold State.declare
    split
    · rename_i there
      obtain ⟨a,b,c,d⟩ := ih s h
      refine ⟨a,fun x m => (b x m).imp id (List.mem_cons_of_mem _),c,fun q m => ?_⟩
      rcases List.mem_cons.mp m with rfl | m
      · obtain ⟨y,my,e⟩ := List.any_eq_true.mp there
        exact ⟨y,c y my,by simpa using e⟩
      · exact d q m
    · rename_i new
      have fresh : p.1 ∉ s.declared.map (·.1) := by
        intro m
        obtain ⟨y,my,e⟩ := List.mem_map.mp m
        exact new (List.any_eq_true.mpr ⟨y,my,by simpa using e⟩)
      obtain ⟨a,b,c,d⟩ := ih {s with declared := s.declared ++ [p]} (by
        dsimp only
        rw [List.map_append,List.nodup_append]
        refine ⟨h,by simp,fun x m y my e => ?_⟩
        simp only [List.map_cons,List.map_nil,List.mem_singleton] at my
        exact fresh (my ▸ e ▸ m))
      refine ⟨a,fun x m => ?_,fun x m => c x (by simp [m]),fun q m => ?_⟩
      · rcases b x m with m | m
        · rcases List.mem_append.mp m with m | m
          · exact .inl m
          · exact .inr (by simp [List.mem_singleton.mp m])
        · exact .inr (List.mem_cons_of_mem _ m)
      · rcases List.mem_cons.mp m with rfl | m
        · exact ⟨q,c q (by simp),rfl⟩
        · exact d q m

theorem passes_squeeze {pick : State → Nat × Nat → Bool} (l : List (Nat × Nat)) :
    ∀ s : State, State.passes pick s (squeeze l) = State.passes pick s l := by
  have step : ∀ (s : State) p r, State.passes pick s (p::r) = (pick s p || State.passes pick (if pick s p then s.alias p.1 p.2 else s) r) := fun _ _ _ => rfl
  induction l with
  | nil => intro s; rfl
  | cons a l ih =>
    intro s
    unfold squeeze
    split
    · rename_i e
      rw [step,step,← ih,e]
    · rename_i b r e
      split
      · rename_i ab
        subst ab
        rw [step s a l,← ih,e,step,step]
        cases yes : pick s a with
        | false => simp [yes]
        | true => simp
      · rw [step s a (b::r),step s a l,← ih,e]

/-- Names in order, where a name that comes twice says the same, are strictly in order without repetitions. -/
theorem squeeze_strict {key : Nat → List Nat} {small : Nat → Prop} (apart : ∀ a, small a → ∀ b, small b → key a = key b → a = b) :
    ∀ {l : List (Nat × Nat)}, (∀ p ∈ l, small p.1) → l.Pairwise (fun a b => ¬key b.1 < key a.1) → (∀ a b, (a,b) ∈ l.zip l.tail → a.1 = b.1 → a.2 = b.2) →
      (squeeze l).Pairwise fun a b => key a.1 < key b.1 := by
  intro l
  induction l with
  | nil => intros; exact .nil
  | cons a l ih =>
    intro few order agree
    obtain ⟨first,order⟩ := List.pairwise_cons.mp order
    have rest := ih (fun p m => few p (List.mem_cons_of_mem _ m)) order (fun x y m => agree x y (by
      cases l with
      | nil => simp at m
      | cons c l => simp only [List.tail_cons,List.zip_cons_cons,List.mem_cons] at m ⊢; exact .inr m))
    unfold squeeze
    split
    · simp
    · rename_i b r e
      split
      · rwa [e] at rest
      · rename_i ne
        rw [e] at rest
        have head := squeeze_head l
        rw [e] at head
        obtain ⟨l',rfl⟩ : ∃ l', l = b::l' := by
          cases l with
          | nil => cases head
          | cons c l => simp only [List.head?_cons,Option.some.injEq] at head; exact ⟨l,by rw [head]⟩
        have lt : key a.1 < key b.1 := by
          refine lt_of_le_of_ne (not_lt.mp (first b (by simp))) fun same => ne ?_
          have names := apart _ (few a (by simp)) _ (few b (by simp)) same
          exact Prod.ext names (agree a b (by simp) names)
        refine List.pairwise_cons.mpr ⟨fun x m => ?_,rest⟩
        rcases List.mem_cons.mp m with rfl | m
        · exact lt
        · exact lt_trans lt ((List.pairwise_cons.mp rest).1 x m)

/-- **The alternates in the order of their names.** `all` are all that the Lean linker noted, with those that say the same twice. -/
theorem squeeze_sorted {key : Nat → List Nat} {all : List (Nat × Nat)} {small : Nat → Prop} (few : ∀ p ∈ all, small p.1)
    (apart : ∀ a, small a → ∀ b, small b → key a = key b → a = b)
    (agree : ∀ a b, (a,b) ∈ (all.mergeSort fun a b => !decide (key b.1 < key a.1)).zip (all.mergeSort fun a b => !decide (key b.1 < key a.1)).tail →
      a.1 = b.1 → a.2 = b.2) :
    squeeze (all.mergeSort fun a b => !decide (key b.1 < key a.1)) = ((declares all).mergeSort fun a b => !decide (key b.1 < key a.1)) ∧
      (∀ p ∈ all, ∀ q ∈ all, p.1 = q.1 → p = q) ∧ ∀ x, x ∈ (declares all).mergeSort (fun a b => !decide (key b.1 < key a.1)) ↔ x ∈ all := by
  have ordered : ∀ l : List (Nat × Nat), (l.mergeSort fun a b => !decide (key b.1 < key a.1)).Pairwise fun a b => ¬key b.1 < key a.1 := fun l =>
    (List.pairwise_mergeSort (le := fun a b => !decide (key b.1 < key a.1)) (fun a b c h k => by
        simp only [Bool.not_eq_true',decide_eq_false_iff_not,not_lt] at h k ⊢; exact le_trans h k) (fun a b => by
        simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,not_lt]; exact le_total _ _) l).imp fun h => by simpa using h
  have strict := squeeze_strict apart (fun p m => few p (List.mem_mergeSort.mp m)) (ordered all) agree
  have mem : ∀ x, x ∈ squeeze (all.mergeSort fun a b => !decide (key b.1 < key a.1)) ↔ x ∈ all := fun x => by rw [squeeze_mem,List.mem_mergeSort]
  -- Each name says one thing.
  have one : ∀ p ∈ all, ∀ q ∈ all, p.1 = q.1 → p = q := by
    intro p mp q mq e
    have apart_ : ∀ {l : List (Nat × Nat)}, (l.Pairwise fun a b => key a.1 < key b.1) → p ∈ l → q ∈ l → p = q := by
      intro l h
      induction h with
      | nil => intro m; cases m
      | @cons a l first _ ih =>
        intro m n
        rcases List.mem_cons.mp m with rfl | m' <;> rcases List.mem_cons.mp n with rfl | n'
        · rfl
        · exact absurd (first q n') (by rw [e]; exact lt_irrefl _)
        · exact absurd (first p m') (by rw [e]; exact lt_irrefl _)
        · exact ih m' n'
    exact apart_ strict ((mem p).mpr mp) ((mem q).mpr mq)
  obtain ⟨nodup,from_,_,every⟩ := declares_names all {} (by simp)
  have mem' : ∀ x, x ∈ (declares all).mergeSort (fun a b => !decide (key b.1 < key a.1)) ↔ x ∈ all := by
    intro x
    rw [List.mem_mergeSort]
    constructor
    · intro m; exact (from_ x m).resolve_left (by simp)
    · intro m
      obtain ⟨q,mq,e⟩ := every x m
      rwa [one x m q ((from_ q mq).resolve_left (by simp)) e.symm]
  have p : (squeeze (all.mergeSort fun a b => !decide (key b.1 < key a.1))).Perm ((declares all).mergeSort fun a b => !decide (key b.1 < key a.1)) := by
    refine (List.perm_ext_iff_of_nodup (strict.imp fun h e => by rw [e] at h; exact lt_irrefl _ h) ?_).mpr fun x => (mem x).trans (mem' x).symm
    exact (List.mergeSort_perm _ _).nodup_iff.mpr (List.Nodup.of_map _ nodup)
  refine ⟨p.eq_of_pairwise (le := fun a b => ¬key b.1 < key a.1) (fun a b ma mb h k => ?_) (strict.imp fun h => lt_asymm h) (ordered _),one,mem'⟩
  have ma := (mem a).mp ma
  have mb := (mem' b).mp mb
  exact one a ma b mb (apart _ (few a ma) _ (few b mb) (le_antisymm (not_lt.mp h) (not_lt.mp k)))

/-- What `leads` needs: the alternates of the Lean linker are `all`, each name has one, and those that took theirs lead somewhere. -/
structure Chained (g : Setting) (all l : List (Nat × Nat)) (s : State) (c : Choosing) : Prop where
  alternates : c.alternates = all.map (spelled g)
  few : ∀ p ∈ all, p.1 < g.names ∧ p.2 < g.names
  one : ∀ p ∈ all, ∀ q ∈ all, p.1 = q.1 → p = q
  same : ∀ x, x ∈ l ↔ x ∈ all
  taken : ∀ id, s.aliased id = true → Leads (there s) (fallbackOf l) id

theorem fallback_iff {l : List (Nat × Nat)} (one : ∀ p ∈ l, ∀ q ∈ l, p.1 = q.1 → p = q) {a b : Nat} : fallbackOf l a = some b ↔ (a,b) ∈ l := by
  unfold fallbackOf
  constructor
  · intro h
    obtain ⟨p,find,rfl⟩ := Option.map_eq_some_iff.mp h
    have e : p.1 = a := by simpa using List.find?_some find
    rw [← e]; exact List.mem_of_find?_eq_some find
  · intro m
    cases find : l.find? (·.1 = a) with
    | none => exact absurd (List.find?_eq_none.mp find _ m) (by simp)
    | some q =>
      have e : q.1 = a := by simpa using List.find?_some find
      rw [one q (List.mem_of_find?_eq_some find) _ m e]; rfl

/-- What the Lean linker finds for a name. -/
theorem Chained.find {g : Setting} {all l : List (Nat × Nat)} {s : State} {c : Choosing} (h : Chained g all l s c)
    (spells : ∀ a < g.names, ∀ b < g.names, g.spell a = g.spell b → a = b) {a : Nat} (small : a < g.names) :
    c.alternates.find? (·.1 == g.spell a) = (fallbackOf l a).map fun b => (g.spell a,g.spell b) := by
  have one : ∀ p ∈ l, ∀ q ∈ l, p.1 = q.1 → p = q := fun p m q n => h.one p ((h.same p).mp m) q ((h.same q).mp n)
  rw [h.alternates,List.find?_map]
  have : (fun x : String × String => x.1 == g.spell a) ∘ spelled g = fun p => decide (g.spell p.1 = g.spell a) := by
    funext p; rw [Bool.eq_iff_iff]; simp [spelled]
  rw [this]
  cases find : all.find? fun p => decide (g.spell p.1 = g.spell a) with
  | some p =>
    have mem := List.mem_of_find?_eq_some find
    have e := spells _ (h.few p mem).1 _ small (by simpa using List.find?_some find)
    rw [(fallback_iff one).mpr ((h.same (a,p.2)).mpr (e ▸ mem))]
    simp [spelled,e]
  | none =>
    cases fb : fallbackOf l a with
    | none => rfl
    | some b =>
      have mem := (h.same _).mp ((fallback_iff one).mp fb)
      exact absurd (List.find?_eq_none.mp find _ mem) (by simp)

/-- **The chains of the Lean linker** lead to the same names. No chain of different names is longer than the list. -/
theorem Chained.leads {g : Setting} {all l : List (Nat × Nat)} {s : State} {c : Choosing} (h : Chained g all l s c)
    (spells : ∀ a < g.names, ∀ b < g.names, g.spell a = g.spell b → a = b) (named : Named g s c.resolved.table c.suppliers) {b : Nat} (small : b < g.names) :
    c.leads (c.alternates.length+1) (g.spell b) = true ↔ Leads (there s) (fallbackOf l) b := by
  have one : ∀ p ∈ l, ∀ q ∈ l, p.1 = q.1 → p = q := fun p m q n => h.one p ((h.same p).mp m) q ((h.same q).mp n)
  have offers : ∀ {n}, n < g.names → c.offers (g.spell n) = (there s n || s.aliased n) := fun sm => by
    rw [named.offers sm]; unfold there State.closed
    cases s.defined _ <;> cases s.aliased _ <;> simp
  have next : ∀ {n m}, fallbackOf l n = some m → m < g.names := fun is => (h.few _ ((h.same _).mp ((fallback_iff one).mp is))).2
  constructor
  · generalize c.alternates.length+1 = fuel
    intro yes
    induction fuel generalizing b with
    | zero => cases yes
    | succ fuel ih =>
      unfold Choosing.leads at yes
      rw [offers small,h.find spells small] at yes
      cases here : there s b with
      | true => exact .here here
      | false =>
        cases al : s.aliased b with
        | true => exact h.taken b al
        | false =>
          rw [here,al] at yes
          cases fb : fallbackOf l b with
          | none => rw [fb] at yes; cases yes
          | some m => rw [fb] at yes; exact .next fb (ih (next fb) (by simpa using yes))
  · intro lead
    have count : ∀ {a n : Nat} {path : List Nat}, Path (there s) (fallbackOf l) a path n → path.Nodup → path.length ≤ all.length := by
      intro a n path way nodup
      have sub : path ⊆ all.map (·.1) := fun x m => by
        obtain ⟨_,y,is,_⟩ := way.steps x m
        exact List.mem_map.mpr ⟨_,(h.same _).mp ((fallback_iff one).mp is),rfl⟩
      simpa using (nodup.subperm sub).length_le
    have go : ∀ {n}, Leads (there s) (fallbackOf l) n → ∀ {path fuel}, Path (there s) (fallbackOf l) b path n → path.Nodup → n < g.names →
        all.length + 1 ≤ path.length + fuel → c.leads fuel (g.spell n) = true := by
      intro n lead
      induction lead with
      | @here n yes =>
        intro path fuel way nodup sm enough
        have := count way nodup
        obtain ⟨k,rfl⟩ : ∃ k, fuel = k+1 := ⟨fuel-1,by omega⟩
        unfold Choosing.leads
        rw [offers sm,yes]; rfl
      | @next n m is rest ih =>
        intro path fuel way nodup sm enough
        have := count way nodup
        obtain ⟨k,rfl⟩ : ∃ k, fuel = k+1 := ⟨fuel-1,by omega⟩
        unfold Choosing.leads
        rw [offers sm,h.find spells sm,is]
        cases here : there s n with
        | true => rfl
        | false =>
          have new : n ∉ path := fun again => way.cycle again (.next is rest)
          have := ih (path := path ++ [n]) (fuel := k) (.snoc way here is) (List.nodup_append.mpr ⟨nodup,by simp,by simp; rintro x m rfl; exact new m⟩) (next is)
            (by simp; omega)
          simp [this]
    exact go lead .nil .nil small (by rw [h.alternates]; simp)

end PeQueueRust
