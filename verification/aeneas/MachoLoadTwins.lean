import MachoLoading
import Mathlib.Data.List.Forall2

/-! Two walks load the same archive members although names and members have other numbers in each. The first one goes on after a round of loading. The second one
begins anew with what is loaded by then, and knows only the names that the other members define. -/
open CoreLink
namespace MachoLoadTwins
open MachoLoading (World State Task mark go_step)

/-- The same names, apart from those that the second world doesn't know. -/
def Refers (N : Nat → Nat → Prop) (is js : List Nat) : Prop :=
  ∃ ps : List (Nat × Option Nat), is = ps.map (·.1) ∧ js = ps.filterMap (·.2) ∧ ∀ p ∈ ps, match p.2 with | some j => N p.1 j | none => ∀ j, ¬N p.1 j

/-- `N i j`: name `i` of the first world is name `j` of the second. `M` says that of members. -/
structure Twin (a b : World) (N M : Nat → Nat → Prop) : Prop where
  name : ∀ {i j i' j'}, N i j → N i' j' → (i = i' ↔ j = j')
  member : ∀ {m k m' k'}, M m k → M m' k' → (m = m' ↔ k = k')
  defines : ∀ {m k i j}, M m k → N i j → (i ∈ a.defines m ↔ j ∈ b.defines k)
  refers : ∀ {m k}, M m k → Refers N (a.refers m) (b.refers k)

variable {a b : World} {N M : Nat → Nat → Prop}

/-- Work that is left. Names that are `Old` load nothing any more: they have a definition, or no member. -/
inductive Same (N M : Nat → Nat → Prop) (Old : Nat → Prop) : List Task → List Task → Prop
  | nil : Same N M Old [] []
  | start {m k es fs} (is : M m k) (rest : Same N M Old es fs) : Same N M Old (.start m::es) (.start k::fs)
  | finish {m k es fs} (is : M m k) (rest : Same N M Old es fs) : Same N M Old (.finish m::es) (.finish k::fs)
  | refer {i j es fs} (is : N i j) (rest : Same N M Old es fs) : Same N M Old (.refer i::es) (.refer j::fs)
  | unknown {i es fs} (no : ∀ j, ¬N i j) (rest : Same N M Old es fs) : Same N M Old (.refer i::es) fs
  | register {i j es fs} (is : N i j) (rest : Same N M Old es fs) : Same N M Old (.register i::es) (.register j::fs)
  | again {i j es fs} (is : N i j) (old : Old i) (rest : Same N M Old es fs) : Same N M Old es (.register j::fs)
  | passed {i es fs} (old : Old i) (rest : Same N M Old es fs) : Same N M Old (.register i::es) fs

theorem Same.append {Old : Nat → Prop} {es fs es' fs'} (h : Same N M Old es fs) (h' : Same N M Old es' fs') : Same N M Old (es ++ es') (fs ++ fs') := by
  induction h with
  | nil => exact h'
  | start is _ ih => exact .start is ih
  | finish is _ ih => exact .finish is ih
  | refer is _ ih => exact .refer is ih
  | unknown no _ ih => exact .unknown no ih
  | register is _ ih => exact .register is ih
  | again is old _ ih => exact .again is old ih
  | passed old _ ih => exact .passed old ih

theorem Twin.work (t : Twin a b N M) {Old : Nat → Prop} {m k : Nat} (is : M m k) : Same N M Old (a.work m) (b.work k) := by
  obtain ⟨ps,h1,h2,all⟩ := t.refers is
  unfold World.work
  rw [h1,h2]
  refine .start is (.append ?_ (.finish is .nil))
  clear h1 h2
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    obtain ⟨i,j⟩ := p
    have one := all _ List.mem_cons_self
    have rest := ih fun p hp => all p (List.mem_cons_of_mem _ hp)
    cases j with
    | none => simpa using Same.unknown one rest
    | some j => simpa using Same.refer one rest

/-- What both walks have in common. `x` and `y` were placed before, and `x'` and `y'` read. -/
structure Like (a b : World) (N M : Nat → Nat → Prop) (Old : Nat → Prop) (x y x' y' : List Nat) (s : State) (left : Pool Task) (t : State) (rest : Pool Task) : Prop where
  defined : ∀ {i j}, N i j → s.defined i = t.defined j
  wanted : ∀ {i j}, N i j → s.wanted i = t.wanted j
  /-- Names that lead to no member can be left out. -/
  registered : ∀ {i j}, N i j → s.defined i = true ∨ a.definer i = none ∨ s.registered i = t.registered j
  /-- The same member would be loaded for a name. -/
  definer : ∀ {i j}, N i j → s.defined i = true ∨ (a.definer i = none ∧ b.definer j = none) ∨ ∃ m k, a.definer i = some m ∧ b.definer j = some k ∧ M m k
  /-- A name that the second world doesn't know loads nothing. -/
  unknown : ∀ {i}, (∀ j, ¬N i j) → s.defined i = true ∨ s.registered i = false
  old : ∀ {i}, Old i → s.defined i = true
  pool : ∀ {m k}, M m k → left.work? m = none ∧ rest.work? k = none ∨ left.work? m = some (a.work m) ∧ rest.work? k = some (b.work k)
  placed : ∃ u v, s.placed = x ++ u ∧ t.placed = y ++ v ∧ List.Forall₂ M u v
  loaded : ∃ u v, s.loaded = x' ++ u ∧ t.loaded = y' ++ v ∧ List.Forall₂ M u v

variable {Old : Nat → Prop} {x y x' y' : List Nat} {s t : State} {left rest : Pool Task}

/-- Both load the member that a name leads to, if it is still there. -/
theorem taken (twin : Twin a b N M) (h : Like a b N M Old x y x' y' s left t rest) {i j : Nat} (is : N i j) {es fs : List Task} (same : Same N M Old es fs) :
    left.take (a.asks s i) = (left,[]) ∧ rest.take (b.asks t j) = (rest,[]) ∨ (left.take (a.asks s i)).1.left < left.left ∧
    Same N M Old ((left.take (a.asks s i)).2 ++ es) ((rest.take (b.asks t j)).2 ++ fs) ∧
    ∀ {m k}, M m k → (left.take (a.asks s i)).1.work? m = none ∧ (rest.take (b.asks t j)).1.work? k = none ∨
      (left.take (a.asks s i)).1.work? m = some (a.work m) ∧ (rest.take (b.asks t j)).1.work? k = some (b.work k) := by
  unfold World.asks
  rw [← h.defined is]
  by_cases d : s.defined i = true
  · left; simp [d,Pool.take]
  · simp only [d,Bool.false_eq_true,ite_false]
    rcases (h.definer is).resolve_left d with ⟨e,f⟩ | ⟨m,k,e,f,mk⟩
    · left; simp [e,f,Pool.take]
    · rcases h.pool mk with ⟨p,q⟩ | ⟨p,q⟩
      · left; simp [e,f,Pool.take,p,q]
      · right
        refine ⟨(Pool.take_left (p := left) (is := (a.definer i).toList)).resolve_right (fun h => ?_),?_⟩
        · rw [e] at h; simp [Pool.take,p,World.work] at h
        · simp only [e,f,Option.toList_some,Pool.take,p,q,List.append_nil]
          refine ⟨(twin.work mk).append same,fun {m' k'} is' => ?_⟩
          rw [Pool.work?_taken,Pool.work?_taken]
          by_cases c : m' = m
          · left; rw [ite_eq_left c,ite_eq_left ((twin.member is' mk).mp c)]; exact ⟨rfl,rfl⟩
          · rw [ite_eq_right c,ite_eq_right (fun c' => c ((twin.member is' mk).mpr c'))]; exact h.pool is'

/-- **The two walks go on alike.** -/
theorem twins_go (twin : Twin a b N M) {es fs : List Task} {s t : State} {left rest : Pool Task} (same : Same N M Old es fs) (h : Like a b N M Old x y x' y' s left t rest) {s' left'} (ok : a.walk.go s left es [] = .ok (s',left')) :
    ∃ t' rest', b.walk.go t rest fs [] = .ok (t',rest') ∧ Like a b N M Old x y x' y' s' left' t' rest' := by
  match es, fs, same, ok with
  | _, _, .nil, ok => rw [Walk.go] at ok; cases ok; exact ⟨t,rest,by rw [Walk.go],h⟩
  | _, _, @Same.start _ _ _ m k es fs is same, ok =>
    rw [go_step] at ok ⊢
    refine twins_go (es := es) (fs := fs) twin same ?_ ok
    refine ⟨fun n => ?_,h.wanted,fun n => ?_,fun n => ?_,fun no => (h.unknown no).imp (fun d => by simp [World.step,d]) fun d => d,fun o => by simp [World.step,h.old o],h.pool,h.placed,?_⟩
    · simp only [World.step,h.defined n]; congr 1; exact decide_eq_decide.mpr (twin.defines is n)
    · exact (h.registered n).imp_left fun d => by simp [World.step,d]
    · rcases h.definer n with d | d
      · exact .inl (by simp [World.step,d])
      · exact .inr d
    · obtain ⟨u,v,e,f,all⟩ := h.loaded
      exact ⟨u ++ [m],v ++ [k],by simp [World.step,e],by simp [World.step,f],List.rel_append all (.cons is .nil)⟩
  | _, _, @Same.finish _ _ _ m k es fs is same, ok =>
    rw [go_step] at ok ⊢
    obtain ⟨u,v,e,f,all⟩ := h.placed
    have more : Like a b N M Old x y x' y' (a.step s (.finish m)).1 left (b.step t (.finish k)).1 rest :=
      ⟨h.defined,h.wanted,h.registered,h.definer,h.unknown,h.old,h.pool,⟨u ++ [m],v ++ [k],by simp [World.step,e],by simp [World.step,f],List.rel_append all (.cons is .nil)⟩,h.loaded⟩
    exact twins_go (es := es) (fs := fs) twin same more ok
  | _, _, @Same.refer _ _ _ i j es fs is same, ok =>
    rw [go_step] at ok ⊢
    have more : Like a b N M Old x y x' y' (a.step s (.refer i)).1 left (b.step t (.refer j)).1 rest := by
      refine ⟨h.defined,fun {i' j'} n => ?_,h.registered,h.definer,h.unknown,h.old,h.pool,h.placed,h.loaded⟩
      simp only [World.step,mark,h.wanted n]; congr 1; exact decide_eq_decide.mpr (twin.name n is)
    have asks : (a.step s (.refer i)).2 = a.asks s i ∧ (b.step t (.refer j)).2 = b.asks t j ∨ (a.step s (.refer i)).2 = [] ∧ (b.step t (.refer j)).2 = [] := by
      simp only [World.step]
      rcases h.registered is with d | d | d
      · right; simp [World.asks,d,← h.defined is]
      · by_cases c : s.defined i = true
        · right; simp [World.asks,c,← h.defined is]
        · rcases (h.definer is).resolve_left c with ⟨_,e⟩ | ⟨m,k,e,_⟩
          · right; simp [World.asks,d,e]
          · rw [d] at e; cases e
      · rw [d]; cases t.registered j <;> simp
    rcases asks with ⟨e,f⟩ | ⟨e,f⟩
    · rw [e] at ok; rw [f]
      rcases taken twin h is same with ⟨e,f⟩ | ⟨lt,same',pools⟩
      · rw [e] at ok; rw [f]
        exact twins_go (es := es) (fs := fs) twin same more ok
      · exact twins_go twin same' ⟨more.defined,more.wanted,more.registered,more.definer,more.unknown,more.old,pools,more.placed,more.loaded⟩ ok
    · rw [e] at ok; rw [f]
      exact twins_go (es := es) (fs := fs) twin same more ok
  | _, _, @Same.unknown _ _ _ i es fs no same, ok =>
    rw [go_step] at ok
    have quiet : (a.step s (.refer i)).2 = [] := by rcases h.unknown no with d | d <;> simp [World.step,World.asks,d]
    rw [quiet] at ok
    have more : Like a b N M Old x y x' y' (a.step s (.refer i)).1 left t rest := by
      refine ⟨h.defined,fun {i' j} n => ?_,h.registered,h.definer,h.unknown,h.old,h.pool,h.placed,h.loaded⟩
      have : i' ≠ i := fun e => no j (e ▸ n)
      simp [World.step,mark,this,h.wanted n]
    exact twins_go (es := es) (fs := fs) twin same more ok
  | _, _, @Same.register _ _ _ i j es fs is same, ok =>
    rw [go_step] at ok ⊢
    have more : Like a b N M Old x y x' y' (a.step s (.register i)).1 left (b.step t (.register j)).1 rest := by
      refine ⟨h.defined,h.wanted,fun {i' j'} n => ?_,h.definer,fun {i'} no => (h.unknown no).imp_right fun d => ?_,h.old,h.pool,h.placed,h.loaded⟩
      · refine (h.registered n).imp_right (.imp_right fun d => ?_)
        simp only [World.step,mark,d]; congr 1; exact decide_eq_decide.mpr (twin.name n is)
      · have : i' ≠ i := fun e => no j (e ▸ is)
        simp [World.step,mark,this,d]
    have asks : (a.step s (.register i)).2 = a.asks s i ∧ (b.step t (.register j)).2 = b.asks t j ∨ (a.step s (.register i)).2 = [] ∧ (b.step t (.register j)).2 = [] := by
      simp only [World.step,h.wanted is]
      cases t.wanted j <;> simp
    rcases asks with ⟨e,f⟩ | ⟨e,f⟩
    · rw [e] at ok; rw [f]
      rcases taken twin h is same with ⟨e,f⟩ | ⟨lt,same',pools⟩
      · rw [e] at ok; rw [f]
        exact twins_go (es := es) (fs := fs) twin same more ok
      · exact twins_go twin same' ⟨more.defined,more.wanted,more.registered,more.definer,more.unknown,more.old,pools,more.placed,more.loaded⟩ ok
    · rw [e] at ok; rw [f]
      exact twins_go (es := es) (fs := fs) twin same more ok
  | _, _, @Same.again _ _ _ i j es fs is old same, ok =>
    have d := h.old old
    rw [go_step]
    have quiet : (b.step t (.register j)).2 = [] := by simp [World.step,World.asks,← h.defined is,d]
    rw [quiet]
    have more : Like a b N M Old x y x' y' s left (b.step t (.register j)).1 rest := by
      refine ⟨h.defined,h.wanted,fun {i' j'} n => ?_,h.definer,h.unknown,h.old,h.pool,h.placed,h.loaded⟩
      by_cases e : i' = i
      · exact .inl (e ▸ d)
      · refine (h.registered n).imp_right (.imp_right fun c => ?_)
        have : j' ≠ j := fun e' => e ((twin.name n is).mpr e')
        simp [World.step,mark,this,c]
    exact twins_go (es := es) (fs := fs) twin same more ok
  | _, _, @Same.passed _ _ _ i es fs old same, ok =>
    have d := h.old old
    rw [go_step] at ok
    have silent : (a.step s (.register i)).2 = [] := by simp [World.step,World.asks,d]
    rw [silent] at ok
    have more : Like a b N M Old x y x' y' (a.step s (.register i)).1 left t rest := by
      refine ⟨h.defined,h.wanted,fun {i' j'} n => ?_,h.definer,fun {i'} no => ?_,h.old,h.pool,h.placed,h.loaded⟩
      · by_cases e : i' = i
        · exact .inl (e ▸ d)
        · exact (h.registered n).imp_right (.imp_right fun c => by simp [World.step,mark,e,c])
      · by_cases e : i' = i
        · exact .inl (e ▸ d)
        · exact (h.unknown no).imp_right fun c => by simp [World.step,mark,e,c]
    exact twins_go (es := es) (fs := fs) twin same more ok
termination_by (left.left,es.length+fs.length)
decreasing_by
  all_goals first
    | exact .left _ _ (by assumption)
    | exact .right _ (by simp only [List.length_cons]; omega)

#print axioms twins_go
end MachoLoadTwins
