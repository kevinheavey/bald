import CoreLinkTable

/-! Load archive members in the order in which names ask for them, as LLD
does. A format divides its inputs into small pieces of work, such as one file
or one symbol. Doing a piece can ask for members of a pool, and each member is
more work, which is done at most once. `CoreLinkSearch` is the other
way to search, where the order of the archive decides. -/
namespace CoreLink
open Std

/-- The members that can still be loaded. Each is the work that loading it takes. -/
abbrev Pool (ε : Type) := Array (Option (List ε))

namespace Pool
variable {ε : Type}

/-- The work of a member that is still there. -/
def work? (p : Pool ε) (i : Nat) : Option (List ε) := p[i]?.join

theorem same_work {f g : Nat → List ε} {is : List Nat} (h : ∀ i ∈ is, f i = g i) :
    is.flatMap f = is.flatMap g := by
  rw [List.flatMap_def,List.flatMap_def,List.map_congr_left h]

/-- Take members out, and give the work of those that were still there. -/
def take (p : Pool ε) : List Nat → Pool ε × List ε
  | [] => (p,[])
  | i::is =>
    match p.work? i with
    | some new => let (q,more) := take (p.setIfInBounds i none) is; (q,new ++ more)
    | none => take p is

def left (p : Pool ε) : Nat := p.countP (·.isSome)

theorem work?_taken {p : Pool ε} {i j : Nat} :
    work? (p.setIfInBounds i none) j = if j = i then none else p.work? j := by
  unfold work?
  by_cases e : j = i
  · subst e
    rw [ite_eq_left rfl,Array.getElem?_setIfInBounds_self]
    split <;> rfl
  · rw [ite_eq_right e,Array.getElem?_setIfInBounds_ne (Ne.symm e)]

private theorem left_taken {p : Pool ε} {i : Nat} {new : List ε} (h : p.work? i = some new) :
    left (p.setIfInBounds i none) < p.left := by
  obtain ⟨lt,e⟩ := Array.getElem?_eq_some_iff.mp (Option.join_eq_some_iff.mp h)
  have pos : 0 < p.left := Array.countP_pos_iff.mpr ⟨_,Array.getElem_mem lt,by rw [e]; rfl⟩
  unfold left at pos ⊢
  rw [Array.setIfInBounds_def,dite_eq_left lt,Array.countP_set]
  simp only [e,Option.isSome_some,Option.isSome_none,ite_true]
  simp only [Bool.false_eq_true,ite_false]
  omega

/-- Taking members leaves fewer, unless there was nothing to take. -/
theorem take_left {p : Pool ε} {is : List Nat} : (p.take is).1.left < p.left ∨ p.take is = (p,[]) := by
  induction is generalizing p with
  | nil => exact .inr rfl
  | cons i is ih =>
    unfold take
    split
    · rename_i h
      have := left_taken h
      rcases ih (p := p.setIfInBounds i none) with lt | eq
      · exact .inl (by simp only; omega)
      · exact .inl (by simp only [eq]; omega)
    · exact ih

/-- Which members `take` gives: those asked for that were still there, once each. -/
theorem take_exact {p : Pool ε} {is : List Nat} : ∃ taken : List Nat,
    taken.Nodup ∧ (∀ i, i ∈ taken ↔ i ∈ is ∧ (p.work? i).isSome) ∧
    (p.take is).2 = taken.flatMap (fun i => (p.work? i).getD []) ∧
    ∀ i, (p.take is).1.work? i = if i ∈ taken then none else p.work? i := by
  induction is generalizing p with
  | nil => exact ⟨[],.nil,by simp,rfl,by simp [take]⟩
  | cons i is ih =>
    unfold take
    split
    · rename_i new h
      obtain ⟨taken,nodup,which,work,rest⟩ := ih (p := p.setIfInBounds i none)
      simp only [work?_taken] at which work rest
      have fresh : i ∉ taken := fun m => by simpa using (which i).mp m
      refine ⟨i::taken,List.nodup_cons.mpr ⟨fresh,nodup⟩,fun j => ?_,?_,fun j => ?_⟩
      · rw [List.mem_cons,which j,List.mem_cons]
        by_cases e : j = i
        · subst e; simp [h]
        · simp [e]
      · simp only [work,List.flatMap_cons,h,Option.getD_some]
        congr 1
        refine same_work fun j m => ?_
        rw [ite_eq_right (fun e : j = i => fresh (e ▸ m))]
      · simp only [rest j,List.mem_cons]
        by_cases e : j = i
        · subst e; simp
        · simp [e]
    · rename_i h
      obtain ⟨taken,nodup,which,work,rest⟩ := ih (p := p)
      refine ⟨taken,nodup,fun j => ?_,work,rest⟩
      rw [which j,List.mem_cons]
      constructor
      · exact fun ⟨a,b⟩ => ⟨.inr a,b⟩
      · rintro ⟨rfl | a,b⟩
        · simp [h] at b
        · exact ⟨a,b⟩

end Pool

structure Walk (σ ε : Type) where
  /-- Do one piece of work and name the members that it asks for. -/
  step : σ → ε → Result (σ × List Nat)
  /-- Whether a member that is asked for is loaded at once, in the middle of
  the file that asks. Otherwise it waits until all earlier work is done. -/
  deep : Bool

namespace Walk
variable {σ ε : Type} (x : Walk σ ε)

/-- Do the work in `front`, and then that in `back`, which is last to first. -/
def go (s : σ) (pool : Pool ε) (front back : List ε) : Result (σ × Pool ε) :=
  match front with
  | [] =>
    match back with
    | [] => .ok (s,pool)
    | e::es => go s pool (e::es).reverse []
  | e::front =>
    match x.step s e with
    | .error e => .error e
    | .ok (t,asked) =>
      let r := pool.take asked
      if x.deep then go t r.1 (r.2 ++ front) back else go t r.1 front (r.2.reverse ++ back)
termination_by (pool.left,front.length+back.length,back.length)
decreasing_by
  · simp only [List.length_reverse,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_zero]
    exact .right _ (.right _ (by omega))
  all_goals
    rcases Pool.take_left (p := pool) (is := asked) with lt | eq
    · exact .left _ _ lt
    · simp only [eq,List.reverse_nil,List.nil_append,List.length_cons]
      exact .right _ (.left _ _ (by omega))

def run (s : σ) (pool : Pool ε) (work : List ε) : Result (σ × Pool ε) := x.go s pool work []

/-- The work `es` was done in this order, and asked for the members `is`. -/
inductive Steps : σ → List ε → List Nat → σ → Prop
  | none (s : σ) : Steps s [] [] s
  | more {s t u : σ} {e : ε} {es : List ε} {is js : List Nat} (step : x.step s e = .ok (t,is))
      (rest : Steps t es js u) : Steps s (e::es) (is++js) u

variable {x}

/-- What holds at the start and survives each step holds at the end. -/
theorem Steps.keep {P : σ → Prop} {s t : σ} {es : List ε} {is : List Nat} (h : x.Steps s es is t)
    (step : ∀ s e t is, P s → x.step s e = .ok (t,is) → P t) (start : P s) : P t := by
  induction h with
  | none => exact start
  | more ok _ ih => exact ih (step _ _ _ _ start ok)

/-- The given work was done, and that of members which it or other members
asked for. Each member asked for was loaded once if it was in the pool, and
no other left it. -/
structure Done (x : Walk σ ε) (s : σ) (pool : Pool ε) (work : List ε) (t : σ) (rest : Pool ε) (loaded : List Nat) : Prop where
  steps : ∃ es asked, x.Steps s es asked t ∧ es.Perm (work ++ loaded.flatMap fun i => (pool.work? i).getD []) ∧
    ∀ i, i ∈ loaded ↔ i ∈ asked ∧ (pool.work? i).isSome
  once : loaded.Nodup
  rest : ∀ i, rest.work? i = if i ∈ loaded then none else pool.work? i

private theorem Done.step {s t u : σ} {pool rest : Pool ε} {e : ε} {asked : List Nat} {work next : List ε} {loaded : List Nat}
    (ok : x.step s e = .ok (t,asked)) (h : Done x t (pool.take asked).1 next u rest loaded)
    (same : next.Perm ((pool.take asked).2 ++ work)) : ∃ all, Done x s pool (e::work) u rest all := by
  obtain ⟨taken,nodup,which,new,left⟩ := Pool.take_exact (p := pool) (is := asked)
  obtain ⟨⟨es,more,steps,perm,loads⟩,once,others⟩ := h
  have apart : ∀ i ∈ loaded, i ∉ taken := fun i m n => by
    have := ((loads i).mp m).2
    simp [left,n] at this
  have still : loaded.flatMap (fun i => ((pool.take asked).1.work? i).getD []) =
      loaded.flatMap fun i => (pool.work? i).getD [] :=
    Pool.same_work fun i m => by rw [left,ite_eq_right (apart i m)]
  refine ⟨taken++loaded,⟨e::es,asked++more,.more ok steps,?_,fun i => ?_⟩,?_,fun i => ?_⟩
  · rw [still] at perm
    refine (perm.trans ?_).cons e
    rw [List.flatMap_append,← new]
    refine ((same.trans List.perm_append_comm).append_right _).trans ?_
    rw [List.append_assoc]
    exact .refl _
  · rw [List.mem_append,which i,loads i,left i,List.mem_append]
    by_cases m : i ∈ taken
    · have := (which i).mp m
      simp [m,this.1,this.2]
    · rw [ite_eq_right m]
      constructor
      · rintro (a | a)
        · exact ⟨.inl a.1,a.2⟩
        · exact ⟨.inr a.1,a.2⟩
      · rintro ⟨a | a,b⟩
        · exact .inl ⟨a,b⟩
        · exact .inr ⟨a,b⟩
  · exact List.nodup_append.mpr ⟨nodup,once,fun a ha b hb e => apart b hb (e ▸ ha)⟩
  · simp only [others i,left i,List.mem_append]
    by_cases m : i ∈ taken <;> by_cases n : i ∈ loaded <;> simp [m,n]

private theorem go_exact {s t : σ} {pool rest : Pool ε} {front back : List ε} (ok : x.go s pool front back = .ok (t,rest)) :
    ∃ loaded, Done x s pool (front ++ back.reverse) t rest loaded := by
  fun_induction go x s pool front back with
  | case1 s pool => cases ok; exact ⟨[],⟨[],[],.none _,by simp,by simp⟩,.nil,by simp⟩
  | case2 s pool e es ih => simpa using ih ok
  | case3 => cases ok
  | case4 s pool back e front t asked step r deep ih =>
    obtain ⟨loaded,h⟩ := ih ok
    exact h.step step (.of_eq (List.append_assoc ..))
  | case5 s pool back e front t asked step r deep ih =>
    obtain ⟨loaded,h⟩ := ih ok
    refine h.step step ?_
    rw [List.reverse_append,List.reverse_reverse,← List.append_assoc]
    exact List.perm_append_comm

theorem run_exact {s t : σ} {pool rest : Pool ε} {work : List ε} (ok : x.run s pool work = .ok (t,rest)) :
    ∃ loaded, Done x s pool work t rest loaded := by
  simpa using go_exact ok

theorem run_keep {P : σ → Prop} {s t : σ} {pool rest : Pool ε} {work : List ε} (ok : x.run s pool work = .ok (t,rest))
    (step : ∀ s e t is, P s → x.step s e = .ok (t,is) → P t) (start : P s) : P t := by
  obtain ⟨_,⟨_,_,steps,_,_⟩,_,_⟩ := run_exact ok
  exact steps.keep step start

end Walk

/-! Which member of a pool supplies a name. -/

/-- The first member that offered each name. -/
abbrev Suppliers := HashMap String Nat

namespace Table
variable {δ : Type}

def missing (t : Table δ) (name : String) : Bool := (t.find? name).any Global.missing

/-- The member that has to be loaded for a name, if one should be. -/
def supplier (t : Table δ) (by_ : Suppliers) (name : String) : List Nat :=
  if t.missing name then by_[name]?.toList else []

/-- A member offers names. It has to be loaded if one of them is missing and
no earlier member offered it. -/
def offer (t : Table δ) (by_ : Suppliers) (rows : List (String × Nat)) : Suppliers × List Nat :=
  let r := rows.foldl (init := (by_,[])) fun (by_,asked) (name,member) =>
    if by_.contains name then (by_,asked)
    else (by_.insert name member,if t.missing name then member::asked else asked)
  (r.1,r.2.reverse)

end Table
end CoreLink
