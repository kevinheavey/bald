import ConditionalEdges
import Drain

/-! Several threads follow the records of the groups at once, in any interleaving of their steps. A thread asks whether
a function is live, and marks what its record keeps. A load can miss the marks that other threads make meanwhile. -/
open bald_gc_mark bald_gc_mark.bald_gc_closure bald_gc_unwind
open ChaseWaiting (Id Added Grew Closed Kept)
open ChaseSteps (Went)
namespace GroupThreads

/-- One thread: the records that it has not asked about, and the function and the targets of the one that it is at. -/
structure Thread where
  records : List (Id × List Id)
  func : Id
  targets : List Id

structure State where
  marked : Set Id
  /-- What the threads newly marked. -/
  found : Multiset Id
  threads : Multiset Thread

/-- One step of some thread. `start` was marked before the threads began, so each of them sees it. -/
inductive Step (start : Set Id) : State → State → Prop
  | live (m l f f' ts rest o) (yes : f ∈ m) : Step start ⟨m,l,⟨(f,ts) :: rest,f',[]⟩ ::ₘ o⟩ ⟨m,l,⟨rest,f,ts⟩ ::ₘ o⟩
  | dead (m l f f' ts rest o) (no : f ∉ start) : Step start ⟨m,l,⟨(f,ts) :: rest,f',[]⟩ ::ₘ o⟩ ⟨m,l,⟨rest,f',[]⟩ ::ₘ o⟩
  | win (m l f t ts rest o) (new : t ∉ m) : Step start ⟨m,l,⟨rest,f,t :: ts⟩ ::ₘ o⟩ ⟨insert t m,t ::ₘ l,⟨rest,f,ts⟩ ::ₘ o⟩
  | lose (m l f t ts rest o) (old : t ∈ m) : Step start ⟨m,l,⟨rest,f,t :: ts⟩ ::ₘ o⟩ ⟨m,l,⟨rest,f,ts⟩ ::ₘ o⟩
  | finish (m l f o) : Step start ⟨m,l,⟨[],f,[]⟩ ::ₘ o⟩ ⟨m,l,o⟩

/-- `b` is a target of a record of `a`. -/
def Keeps (records : List (Id × List Id)) (a b : Id) : Prop := ∃ ts, (a,ts) ∈ records ∧ b ∈ ts

private structure Sound (start : Set Id) (all : List (Id × List Id)) (s : State) : Prop where
  grows : start ⊆ s.marked
  reached : ∀ n ∈ s.marked, ∃ a ∈ start, Relation.ReflTransGen (Keeps all) a n
  found : ∀ n, n ∈ s.found ↔ n ∈ s.marked ∧ n ∉ start
  /-- The threads have only records of the groups, and are at live functions. -/
  known : ∀ t ∈ s.threads, (∀ r ∈ t.records, r ∈ all) ∧ ∀ n ∈ t.targets, t.func ∈ s.marked ∧ Keeps all t.func n
  /-- A target of a function that was live from the start is marked, or a thread will still mark it. -/
  pending : ∀ r ∈ all, r.1 ∈ start → (∃ t ∈ s.threads, r ∈ t.records) ∨ ∀ n ∈ r.2, n ∈ s.marked ∨ ∃ t ∈ s.threads, n ∈ t.targets

private theorem kept {t u : Thread} {o : Multiset Thread} {P : Thread → Prop} (h : ∃ x ∈ t ::ₘ o, P x) (step : P t → P u) :
    ∃ x ∈ u ::ₘ o, P x := by
  obtain ⟨x,mem,p⟩ := h
  rcases Multiset.mem_cons.mp mem with rfl | mem
  · exact ⟨u,Multiset.mem_cons_self _ _,step p⟩
  · exact ⟨x,Multiset.mem_cons_of_mem mem,p⟩

private theorem sound_step {start : Set Id} {all : List (Id × List Id)} {a b : State} (h : Sound start all a) (step : Step start a b) :
    Sound start all b := by
  obtain ⟨grows,reached,found,known,pending⟩ := h
  cases step with
  | live m l f f' ts rest o yes =>
    obtain ⟨own,-⟩ := known _ (Multiset.mem_cons_self _ o)
    have here := own (f,ts) List.mem_cons_self
    refine ⟨grows,reached,found,fun t mem => ?_,fun r mem alive => ?_⟩
    · rcases Multiset.mem_cons.mp mem with rfl | mem
      · exact ⟨fun r h => own r (List.mem_cons_of_mem _ h),fun n h => ⟨yes,ts,here,h⟩⟩
      · exact known t (Multiset.mem_cons_of_mem mem)
    · rcases pending r mem alive with ⟨t,mt,h⟩ | h
      · rcases Multiset.mem_cons.mp mt with rfl | mt
        · rcases List.mem_cons.mp h with rfl | h
          · exact .inr fun n hn => .inr ⟨_,Multiset.mem_cons_self _ _,hn⟩
          · exact .inl ⟨_,Multiset.mem_cons_self _ _,h⟩
        · exact .inl ⟨t,Multiset.mem_cons_of_mem mt,h⟩
      · exact .inr fun n hn => (h n hn).imp_right fun h => kept h fun h => absurd h List.not_mem_nil
  | dead m l f f' ts rest o no =>
    obtain ⟨own,-⟩ := known _ (Multiset.mem_cons_self _ o)
    refine ⟨grows,reached,found,fun t mem => ?_,fun r mem alive => ?_⟩
    · rcases Multiset.mem_cons.mp mem with rfl | mem
      · exact ⟨fun r h => own r (List.mem_cons_of_mem _ h),fun n h => absurd h List.not_mem_nil⟩
      · exact known t (Multiset.mem_cons_of_mem mem)
    · rcases pending r mem alive with h | h
      · refine .inl (kept h fun h => ?_)
        rcases List.mem_cons.mp h with rfl | h
        · exact absurd alive no
        · exact h
      · refine .inr fun n hn => ?_
        rcases h n hn with h | h
        · exact .inl h
        · exact .inr (kept h fun h => absurd h List.not_mem_nil)
  | win m l f t ts rest o new =>
    obtain ⟨own,at_⟩ := known _ (Multiset.mem_cons_self _ o)
    obtain ⟨alive_,edge⟩ := at_ t List.mem_cons_self
    refine ⟨fun n h => .inr (grows h),?_,fun n => ?_,fun u mem => ?_,fun r mem alive => ?_⟩
    · rintro n (rfl | h)
      · obtain ⟨a,ha,path⟩ := reached f alive_
        exact ⟨a,ha,path.tail edge⟩
      · exact reached n h
    · rw [Multiset.mem_cons,found]
      constructor
      · rintro (rfl | h)
        · exact ⟨.inl rfl,fun yes => new (grows yes)⟩
        · exact ⟨.inr h.1,h.2⟩
      · rintro ⟨rfl | h,no⟩
        · exact .inl rfl
        · exact .inr ⟨h,no⟩
    · rcases Multiset.mem_cons.mp mem with rfl | mem
      · exact ⟨own,fun n h => ⟨.inr alive_,(at_ n (List.mem_cons_of_mem _ h)).2⟩⟩
      · obtain ⟨p,q⟩ := known u (Multiset.mem_cons_of_mem mem)
        exact ⟨p,fun n h => ⟨.inr (q n h).1,(q n h).2⟩⟩
    · rcases pending r mem alive with h | h
      · exact .inl (kept h id)
      · refine .inr fun n hn => ?_
        rcases h n hn with h | ⟨u,mu,h⟩
        · exact .inl (.inr h)
        · rcases Multiset.mem_cons.mp mu with rfl | mu
          · rcases List.mem_cons.mp h with rfl | h
            · exact .inl (.inl rfl)
            · exact .inr ⟨_,Multiset.mem_cons_self _ _,h⟩
          · exact .inr ⟨u,Multiset.mem_cons_of_mem mu,h⟩
  | lose m l f t ts rest o old =>
    obtain ⟨own,at_⟩ := known _ (Multiset.mem_cons_self _ o)
    refine ⟨grows,reached,found,fun u mem => ?_,fun r mem alive => ?_⟩
    · rcases Multiset.mem_cons.mp mem with rfl | mem
      · exact ⟨own,fun n h => at_ n (List.mem_cons_of_mem _ h)⟩
      · exact known u (Multiset.mem_cons_of_mem mem)
    · rcases pending r mem alive with h | h
      · exact .inl (kept h id)
      · refine .inr fun n hn => ?_
        rcases h n hn with h | ⟨u,mu,h⟩
        · exact .inl h
        · rcases Multiset.mem_cons.mp mu with rfl | mu
          · rcases List.mem_cons.mp h with rfl | h
            · exact .inl old
            · exact .inr ⟨_,Multiset.mem_cons_self _ _,h⟩
          · exact .inr ⟨u,Multiset.mem_cons_of_mem mu,h⟩
  | finish m l f o =>
    have drop {P : Thread → Prop} (h : ∃ x ∈ (⟨[],f,[]⟩ : Thread) ::ₘ o, P x) (no : ¬P ⟨[],f,[]⟩) : ∃ x ∈ o, P x := by
      obtain ⟨x,mem,p⟩ := h
      rcases Multiset.mem_cons.mp mem with rfl | mem
      · exact absurd p no
      · exact ⟨x,mem,p⟩
    exact ⟨grows,reached,found,fun u mem => known u (Multiset.mem_cons_of_mem mem),fun r mem alive =>
      (pending r mem alive).imp (drop · List.not_mem_nil) fun h n hn => (h n hn).imp_right (drop · List.not_mem_nil)⟩

/-- The records of a group, as a thread reads them. -/
def recordsOf (G : ArmedFdeGroup) : List (Id × List Id) := G.fdes.val.map fun f => (f.func,UnwindPass.of G f)

/-- When every thread is done, they have marked what following the groups one after another does: what `Together` asks. -/
theorem groups_exact (gs : List ArmedFdeGroup) (start final : Set Id) (found : Multiset Id) (idle : Id)
    (run : Relation.ReflTransGen (Step start) ⟨start,0,(gs.map fun G => (⟨recordsOf G,idle,[]⟩ : Thread) : Multiset Thread)⟩ ⟨final,found,0⟩) :
    Added (Kept gs) start final ∧ (∀ n, n ∈ found ↔ n ∈ final ∧ n ∉ start) ∧
      ∀ G ∈ gs, ∀ f ∈ G.fdes.val, f.func ∈ start → ∀ t ∈ UnwindPass.of G f, t ∈ final := by
  have inside {G : ArmedFdeGroup} (h : G ∈ gs) {r : Id × List Id} (hr : r ∈ recordsOf G) : r ∈ gs.flatMap recordsOf :=
    List.mem_flatMap.mpr ⟨G,h,hr⟩
  have sound : Sound start (gs.flatMap recordsOf) ⟨final,found,0⟩ := by
    generalize e : (⟨final,found,0⟩ : State) = last at run
    clear e
    induction run with
    | refl =>
      refine ⟨fun _ h => h,fun n h => ⟨n,h,.refl⟩,fun n => ?_,fun t mem => ?_,fun r mem _ => ?_⟩
      · exact iff_of_false (Multiset.notMem_zero n) fun h => h.2 h.1
      · obtain ⟨G,h,rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp mem)
        exact ⟨fun r hr => inside h hr,fun n hn => absurd hn List.not_mem_nil⟩
      · obtain ⟨G,h,hr⟩ := List.mem_flatMap.mp mem
        exact .inl ⟨_,Multiset.mem_coe.mpr (List.mem_map.mpr ⟨G,h,rfl⟩),hr⟩
    | tail _ step ih => exact sound_step ih step
  have edge : ∀ a b, Keeps (gs.flatMap recordsOf) a b → Kept gs a b := by
    rintro a b ⟨ts,mem,h⟩
    obtain ⟨G,hG,hr⟩ := List.mem_flatMap.mp mem
    obtain ⟨f,hf,eq⟩ := List.mem_map.mp hr
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨G,hG,f,hf,rfl,h⟩
  refine ⟨⟨sound.grows,fun n h => ?_⟩,sound.found,fun G hG f hf alive t ht => ?_⟩
  · obtain ⟨a,ha,path⟩ := sound.reached n h
    exact ⟨a,ha,Relation.ReflTransGen.mono edge _ _ path⟩
  · rcases sound.pending (f.func,UnwindPass.of G f) (inside hG (List.mem_map.mpr ⟨f,hf,rfl⟩)) alive with ⟨_,h,_⟩ | h
    · exact absurd h (Multiset.notMem_zero _)
    · rcases h t ht with h | ⟨_,h,_⟩
      · exact h
      · exact absurd h (Multiset.notMem_zero _)

/-- The same in the terms of `Together`, for a worklist with the sections that the threads found. -/
theorem groups_went {M : Type} (held : M → Set Id) (gs : List ArmedFdeGroup) (m m' : M) (w : List Id) (idle : Id)
    (run : Relation.ReflTransGen (Step (held m)) ⟨held m,0,(gs.map fun G => (⟨recordsOf G,idle,[]⟩ : Thread) : Multiset Thread)⟩ ⟨held m',w,0⟩) :
    Went held (Kept gs) m m' [] w ∧ ∀ G ∈ gs, ∀ f ∈ G.fdes.val, f.func ∈ held m → ∀ t ∈ UnwindPass.of G f, t ∈ held m' := by
  obtain ⟨added,found,once⟩ := groups_exact gs _ _ _ idle run
  refine ⟨⟨⟨added.1,by simp,fun n h => .inr ((found n).mp h),fun n h => ?_⟩,added⟩,once⟩
  by_cases old : n ∈ held m
  · exact .inl old
  · exact .inr ⟨trivial,(found n).mpr ⟨h,old⟩⟩

/-- The drain, in the terms of `Together`. -/
theorem drain_went {M : Type} (held : M → Set Id) (edges : Id → List Id) (m m' : M) (w : List Id) (listed : ∀ a ∈ w, a ∈ held m)
    (owed : ∀ a ∈ held m, a ∈ w ∨ ∀ n ∈ edges a, n ∈ held m)
    (run : Relation.ReflTransGen (Drain.Step edges) ⟨held m,w,0⟩ ⟨held m',0,0⟩) :
    Added (fun a b => b ∈ edges a) (held m) (held m') ∧ Closed (fun a b => b ∈ edges a) (held m') := by
  have is := Drain.closure edges (held m) w listed owed (held m') run
  rw [is]
  refine ⟨⟨fun n h => ⟨n,h,.refl⟩,fun n h => h⟩,?_⟩
  rintro a b e ⟨x,hx,path⟩
  exact ⟨x,hx,path.tail e⟩

#print axioms groups_exact
#print axioms groups_went
#print axioms drain_went
end GroupThreads
