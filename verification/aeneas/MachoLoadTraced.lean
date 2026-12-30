import MachoLoading
import Mathlib.Data.List.Basic

/-! What a walk leaves, by the work that it did. -/
open CoreLink
namespace MachoLoadTraced
open MachoLoading (World State Task mark go_step take_settled)
variable {w : World} {s t : State} {left rest : Pool Task}

/-- Whatever could be loaded was. -/
def Calm (w : World) (s : State) (left : Pool Task) : Prop := ∀ i, s.registered i = true → s.wanted i = true → ∀ m ∈ w.asks s i, left.work? m = none

theorem take_none (ms : List Nat) {m : Nat} (h : left.work? m = none ∨ m ∈ ms) : (left.take ms).1.work? m = none := by
  obtain ⟨taken,_,which,_,rest⟩ := Pool.take_exact (p := left) (is := ms)
  rw [rest m]; split
  · rfl
  · rename_i no
    rcases h with h | h
    · exact h
    · by_cases some_ : (left.work? m).isSome
      · exact absurd ((which m).mpr ⟨h,some_⟩) no
      · simpa using some_

theorem calm_step (h : Calm w s left) (e : Task) : Calm w (w.step s e).1 (left.take (w.step s e).2).1 := by
  intro i r want m hm
  refine take_none _ ?_
  cases e with
  | start k => exact .inl (h i r want m (MachoLoading.asks_start k i m hm))
  | finish k => exact .inl (h i r want m hm)
  | refer j =>
    have hm : m ∈ w.asks s i := hm
    by_cases e : i = j
    · subst e; right
      have r : s.registered i = true := r
      have : (w.step s (.refer i)).2 = w.asks s i := by simp [World.step,r]
      rw [this]; exact hm
    · exact .inl (h i r (by simpa [World.step,mark,e] using want) m hm)
  | register j =>
    have hm : m ∈ w.asks s i := hm
    by_cases e : i = j
    · subst e; right
      have want : s.wanted i = true := want
      have : (w.step s (.register i)).2 = w.asks s i := by simp [World.step,want]
      rw [this]; exact hm
    · exact .inl (h i (by simpa [World.step,mark,e] using r) want m hm)

theorem calm_go (es : List Task) (s : State) (left : Pool Task) (h : Calm w s left) (ok : w.walk.go s left es [] = .ok (t,rest)) : Calm w t rest := by
  match es with
  | [] => rw [Walk.go] at ok; cases ok; exact h
  | e::es => rw [go_step] at ok; exact calm_go _ _ _ (calm_step h e) ok
termination_by (left.left,es.length)
decreasing_by
  rcases Pool.take_left (p := left) (is := (w.step s e).2) with lt | eq
  · exact .left _ _ lt
  · simp only [eq,List.nil_append]; exact .right _ (by simp)

/-- What the steps `es` did. -/
theorem steps_are {es : List Task} {is : List Nat} (h : w.walk.Steps s es is t) :
    (∀ i, t.defined i = true ↔ s.defined i = true ∨ ∃ m, .start m ∈ es ∧ i ∈ w.defines m) ∧ (∀ i, t.wanted i = true ↔ s.wanted i = true ∨ .refer i ∈ es) ∧
    (∀ i, t.registered i = true ↔ s.registered i = true ∨ .register i ∈ es) ∧ (∀ m, m ∈ t.placed ↔ m ∈ s.placed ∨ .finish m ∈ es) ∧
    ∀ m, m ∈ t.loaded ↔ m ∈ s.loaded ∨ .start m ∈ es := by
  induction h with
  | none => simp
  | @more s t u e es is js step _ ih =>
    have step : w.step s e = (t,is) := by have : Except.ok (w.step s e) = Except.ok (t,is) := step; exact Except.ok.inj this
    have now : t = (w.step s e).1 := by rw [step]
    obtain ⟨d,wa,r,p,l⟩ := ih
    simp only [d,wa,r,p,l,now,List.mem_cons]
    cases e with
    | start k =>
      refine ⟨fun i => ?_,by simp [World.step],by simp [World.step],by simp [World.step],fun m => by simp [World.step,or_assoc]⟩
      simp only [World.step,Bool.or_eq_true,decide_eq_true_eq,Task.start.injEq]
      constructor
      · rintro ((h | h) | ⟨m,h,h'⟩)
        · exact .inr ⟨k,.inl rfl,h⟩
        · exact .inl h
        · exact .inr ⟨m,.inr h,h'⟩
      · rintro (h | ⟨m,rfl | h,h'⟩)
        · exact .inl (.inr h)
        · exact .inl (.inl h')
        · exact .inr ⟨m,h,h'⟩
    | finish k => refine ⟨by simp [World.step],by simp [World.step],by simp [World.step],fun m => by simp [World.step,or_assoc],by simp [World.step]⟩
    | refer k => refine ⟨by simp [World.step],fun i => ?_,by simp [World.step],by simp [World.step],by simp [World.step]⟩; simp [World.step,mark,or_assoc,or_left_comm]
    | register k => refine ⟨by simp [World.step],by simp [World.step],fun i => ?_,by simp [World.step],by simp [World.step]⟩; simp [World.step,mark,or_assoc,or_left_comm]

/-- Only registered names ask for members. -/
theorem steps_ask {es : List Task} {is : List Nat} (h : w.walk.Steps s es is t) : ∀ m ∈ is, ∃ i, t.registered i = true ∧ w.definer i = some m := by
  induction h with
  | none => simp
  | @more s t u e es is js step rest ih =>
    have step : w.step s e = (t,is) := by have : Except.ok (w.step s e) = Except.ok (t,is) := step; exact Except.ok.inj this
    intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · have later := (steps_are rest).2.2.1
      have asks {i : Nat} (h : m ∈ w.asks s i) : w.definer i = some m := by
        unfold World.asks at h; split at h
        · cases h
        · simpa using h
      cases e with
      | start k => cases step; cases hm
      | finish k => cases step; cases hm
      | refer k =>
        cases step
        change m ∈ (if s.registered k then w.asks s k else []) at hm
        split at hm
        · rename_i r; exact ⟨k,(later k).mpr (.inl r),asks hm⟩
        · simp at hm
      | register k =>
        cases step
        change m ∈ (if s.wanted k then w.asks s k else []) at hm
        split at hm
        · exact ⟨k,(later k).mpr (.inl (by simp [mark])),asks hm⟩
        · simp at hm
    · exact ih m hm

/-- **What a round leaves.** It read the files `files`, which are no members, for the names `wants`, and registered `names_`. -/
structure Left (w : World) (count : Nat) (files wants names_ : List Nat) (s : State) (left : Pool Task) : Prop where
  members : ∀ m, m ∈ s.placed ↔ m ∈ files ∨ m < count ∧ m ∈ s.placed
  own : ∀ m ∈ files, m ∈ s.placed
  read : ∀ m, m ∈ s.loaded ↔ m ∈ s.placed
  defined : ∀ i, s.defined i = true ↔ ∃ m ∈ s.placed, i ∈ w.defines m
  wanted : ∀ i, s.wanted i = true ↔ i ∈ wants ∨ ∃ m ∈ s.placed, i ∈ w.refers m
  registered : ∀ i, s.registered i = true ↔ i ∈ names_
  pool : ∀ m < count, left.work? m = if m ∈ s.placed then none else some (w.work m)
  few : ∀ m, m < count → m ∈ s.placed → ∃ i ∈ names_, w.definer i = some m
  calm : Calm w s left

theorem round_leaves {count : Nat} {files wants names_ : List Nat} {work : List Task} (apart : ∀ m ∈ files, count ≤ m)
    (refers : ∀ i, .refer i ∈ work ↔ i ∈ wants ∨ ∃ m ∈ files, i ∈ w.refers m) (starts : ∀ m, .start m ∈ work ↔ m ∈ files) (ends : ∀ m, .finish m ∈ work ↔ m ∈ files)
    (registers : ∀ i, .register i ∈ work ↔ i ∈ names_) (ok : w.walk.go {} (w.pool count) work [] = .ok (s,left)) : Left w count files wants names_ s left := by
  have calm := calm_go _ _ _ (fun i r => by cases r) ok
  obtain ⟨loaded,⟨es,asked,steps,perm,which⟩,once,rest⟩ := Walk.run_exact (x := w.walk) ok
  have pool_work (m : Nat) : (w.pool count).work? m = if m < count then some (w.work m) else none := by
    unfold World.pool Pool.work?; by_cases lt : m < count <;> simp [lt]
  have inside : ∀ m ∈ loaded, m < count := fun m hm => by
    have := ((which m).mp hm).2; rw [pool_work] at this; by_contra no; rw [ite_eq_right no] at this; cases this
  have did (e : Task) : e ∈ es ↔ e ∈ work ∨ ∃ m ∈ loaded, e ∈ w.work m := by
    have more : (∃ m ∈ loaded, e ∈ ((w.pool count).work? m).getD []) ↔ ∃ m ∈ loaded, e ∈ w.work m :=
      exists_congr fun m => and_congr_right fun hm => by rw [pool_work,ite_eq_left (inside m hm)]; rfl
    rw [perm.mem_iff,List.mem_append,List.mem_flatMap,more]
  obtain ⟨d,wa,r,p,l⟩ := steps_are steps
  have placed (m : Nat) : m ∈ s.placed ↔ m ∈ files ∨ m ∈ loaded := by
    rw [p m,did,ends]
    simp [World.work]
  refine ⟨fun m => ?_,fun m hm => (placed m).mpr (.inl hm),fun m => ?_,fun i => ?_,fun i => ?_,fun i => ?_,fun m lt => ?_,fun m lt hm => ?_,calm⟩
  · rw [placed m]
    constructor
    · rintro (h | h)
      · exact .inl h
      · exact .inr ⟨inside m h,.inr h⟩
    · rintro (h | ⟨_,h⟩)
      · exact .inl h
      · exact h
  · rw [placed m,l m,did,starts]
    simp [World.work]
  · rw [d i]
    simp only [did,starts,placed]
    simp [World.work]
  · rw [wa i,did,refers]
    simp only [placed]
    simp only [World.work,List.mem_cons,List.mem_append,List.mem_map,Task.refer.injEq,exists_eq_right,List.not_mem_nil,or_false,reduceCtorEq,false_or,Bool.false_eq_true]
    constructor
    · rintro ((h | ⟨m,h,k⟩) | ⟨m,h,k⟩)
      · exact .inl h
      · exact .inr ⟨m,.inl h,k⟩
      · exact .inr ⟨m,.inr h,k⟩
    · rintro (h | ⟨m,h | h,k⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr ⟨m,h,k⟩)
      · exact .inr ⟨m,h,k⟩
  · rw [r i,did,registers]
    simp [World.work]
  · rw [rest m,pool_work,ite_eq_left lt]
    have : m ∈ loaded ↔ m ∈ s.placed := by
      rw [placed m]; exact ⟨.inr,fun h => h.resolve_left fun h => absurd (apart m h) (by omega)⟩
    simp only [this]
  · have hm : m ∈ loaded := ((placed m).mp hm).resolve_left fun h => absurd (apart m h) (by omega)
    obtain ⟨i,ri,di⟩ := steps_ask steps m ((which m).mp hm).1
    rw [r i,did,registers] at ri
    refine ⟨i,?_,di⟩
    simpa [World.work] using ri

#print axioms calm_go
#print axioms steps_are
#print axioms round_leaves
end MachoLoadTraced
