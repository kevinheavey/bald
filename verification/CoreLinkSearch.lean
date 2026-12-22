import CoreLink

/-! Decide which files of a command line take part. A pool is a list of
candidates that are looked through together: the members of an archive, or a
single file. A group is a list of pools searched until none has anything
more to give, as between `--start-group` and `--end-group`. A format says
when it wants a candidate and what loading one does. A file that must be
linked is simply always wanted. -/
namespace CoreLink

structure Search (σ μ : Type) where
  wants : σ → μ → Bool
  load : σ → μ → Result σ

namespace Search
variable {σ μ : Type} (x : Search σ μ)

/-- Look at each candidate once, in order. `left` holds those passed over,
last first. -/
def sweep (s : σ) : List μ → List μ → Result (σ × List μ)
  | [], left => .ok (s,left.reverse)
  | m::ms, left =>
    if x.wants s m then
      match x.load s m with
      | .ok s => sweep s ms left
      | .error e => .error e
    else sweep s ms (m::left)

theorem sweep_length {s t : σ} {ms left rest : List μ} (ok : x.sweep s ms left = .ok (t,rest)) :
    rest.length ≤ ms.length+left.length := by
  induction ms generalizing s left with
  | nil => simp only [sweep,Except.ok.injEq,Prod.mk.injEq] at ok; simp [← ok.2]
  | cons m ms ih =>
    unfold sweep at ok
    split at ok
    · split at ok
      · have := ih ok; simp only [List.length_cons]; omega
      · cases ok
    · have := ih ok; simp only [List.length_cons] at this ⊢; omega

/-- Look through one pool until a whole pass loads nothing. -/
def exhaust (s : σ) (pool : List μ) : Result (σ × List μ) :=
  match x.sweep s pool [] with
  | .error e => .error e
  | .ok (t,rest) => if rest.length < pool.length then exhaust t rest else .ok (t,rest)
termination_by pool.length

/-- Exhaust each pool in turn. -/
def round (s : σ) : List (List μ) → Result (σ × List (List μ))
  | [] => .ok (s,[])
  | pool::pools =>
    match x.exhaust s pool with
    | .error e => .error e
    | .ok (s,rest) =>
      match round s pools with
      | .error e => .error e
      | .ok (s,pools) => .ok (s,rest::pools)

def count (pools : List (List μ)) : Nat := (pools.map List.length).sum

/-- Repeat rounds until one loads nothing. -/
def settle (s : σ) (pools : List (List μ)) : Result (σ × List (List μ)) :=
  match x.round s pools with
  | .error e => .error e
  | .ok (t,rest) => if count rest < count pools then settle t rest else .ok (t,rest)
termination_by count pools

/-- Groups are settled in order, and never searched again. -/
def run (s : σ) (groups : List (List (List μ))) : Result σ :=
  groups.foldlM (fun s pools => do return (← x.settle s pools).1) s

/-- `ms` were loaded one after another, each when it was wanted. -/
inductive Loads : σ → List μ → σ → Prop
  | none (s : σ) : Loads s [] s
  | more {s t u : σ} {m : μ} {ms : List μ} (wanted : x.wants s m = true) (loaded : x.load s m = .ok t)
      (rest : Loads t ms u) : Loads s (m::ms) u

variable {x}

theorem Loads.trans {s t u : σ} {ms ns : List μ} (a : x.Loads s ms t) (b : x.Loads t ns u) :
    x.Loads s (ms++ns) u := by
  induction a with
  | none => exact b
  | more w l _ ih => exact .more w l (ih b)

/-- What a finished search has done: loaded some candidates, each because it
was wanted, and left the others. Nothing is lost or loaded twice. -/
def Splits (x : Search σ μ) (s : σ) (ms : List μ) (t : σ) (rest : List μ) : Prop :=
  ∃ loaded, x.Loads s loaded t ∧ (loaded++rest).Perm ms

theorem Splits.trans {s t u : σ} {ms rest rest' : List μ} (a : x.Splits s ms t rest) (b : x.Splits t rest u rest') :
    x.Splits s ms u rest' := by
  obtain ⟨ks,la,pa⟩ := a
  obtain ⟨ls,lb,pb⟩ := b
  exact ⟨ks++ls,la.trans lb,by rw [List.append_assoc]; exact (pb.append_left ks).trans pa⟩

theorem Splits.still {s t : σ} {ms rest : List μ} (h : x.Splits s ms t rest) (same : ms.length ≤ rest.length) :
    t = s := by
  obtain ⟨loaded,l,p⟩ := h
  have := p.length_eq
  rw [List.length_append] at this
  have none : loaded = [] := List.length_eq_zero_iff.mp (by omega)
  subst none
  cases l
  rfl

private theorem sweep_splits {s t : σ} {ms left rest : List μ} (ok : x.sweep s ms left = .ok (t,rest)) :
    x.Splits s (left.reverse++ms) t rest := by
  induction ms generalizing s left with
  | nil =>
    simp only [sweep,Except.ok.injEq,Prod.mk.injEq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact ⟨[],.none _,by simp⟩
  | cons m ms ih =>
    unfold sweep at ok
    split at ok
    · rename_i w
      split at ok
      · rename_i l
        obtain ⟨loaded,ls,p⟩ := ih ok
        refine ⟨m::loaded,.more w l ls,?_⟩
        exact (p.cons m).trans List.perm_middle.symm
      · cases ok
    · have := ih ok
      rwa [List.reverse_cons,List.append_assoc] at this

/-- A pass that loads nothing found nothing it wanted. -/
private theorem sweep_quiet {s t : σ} {ms left rest : List μ} (ok : x.sweep s ms left = .ok (t,rest))
    (same : ms.length+left.length ≤ rest.length) : ∀ m ∈ ms, x.wants s m = false := by
  induction ms generalizing s left with
  | nil => simp
  | cons m ms ih =>
    unfold sweep at ok
    split at ok
    · split at ok
      · have := sweep_length x ok
        simp only [List.length_cons] at same
        omega
      · cases ok
    · rename_i no
      intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · simpa using no
      · exact ih ok (by simp only [List.length_cons] at same ⊢; omega) n hn

theorem exhaust_exact {s t : σ} {pool rest : List μ} (ok : x.exhaust s pool = .ok (t,rest)) :
    x.Splits s pool t rest ∧ ∀ m ∈ rest, x.wants t m = false := by
  unfold exhaust at ok
  split at ok
  · cases ok
  · rename_i u left swept
    have first : x.Splits s pool u left := by simpa using sweep_splits swept
    split at ok
    · obtain ⟨more,quiet⟩ := exhaust_exact ok
      exact ⟨first.trans more,quiet⟩
    · rename_i same
      simp only [Except.ok.injEq,Prod.mk.injEq] at ok
      obtain ⟨rfl,rfl⟩ := ok
      have same : pool.length ≤ left.length := by omega
      refine ⟨first,fun m hm => ?_⟩
      rw [first.still same]
      obtain ⟨loaded,_,p⟩ := first
      exact sweep_quiet swept (by simpa using same) m (p.subset (List.mem_append_right _ hm))
termination_by pool.length

private theorem perm_swap (a b c d : List μ) : ((a++b)++(c++d)).Perm ((a++c)++(b++d)) := by
  simp only [List.append_assoc]
  refine List.Perm.append_left a ?_
  rw [← List.append_assoc,← List.append_assoc c]
  exact List.perm_append_comm.append_right d

private theorem round_exact {s t : σ} {pools rest : List (List μ)} (ok : x.round s pools = .ok (t,rest)) :
    x.Splits s pools.flatten t rest.flatten ∧
      (count pools ≤ count rest → t = s ∧ ∀ m ∈ rest.flatten, x.wants t m = false) := by
  induction pools generalizing s t rest with
  | nil =>
    simp only [round,Except.ok.injEq,Prod.mk.injEq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact ⟨⟨[],.none _,by simp⟩,by simp⟩
  | cons pool pools ih =>
    unfold round at ok
    split at ok
    · cases ok
    rename_i u left one
    split at ok
    · cases ok
    rename_i v lefts others
    simp only [Except.ok.injEq,Prod.mk.injEq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    obtain ⟨a,quiet⟩ := exhaust_exact one
    obtain ⟨b,still⟩ := ih others
    obtain ⟨ks,la,pa⟩ := a
    obtain ⟨ls,lb,pb⟩ := b
    refine ⟨⟨ks++ls,la.trans lb,?_⟩,fun same => ?_⟩
    · simp only [List.flatten_cons]
      exact (perm_swap ks ls left lefts.flatten).trans (pa.append pb)
    · have la' := pa.length_eq
      have lb' := pb.length_eq
      simp only [List.length_append,List.length_flatten] at la' lb'
      simp only [count,List.map_cons,List.sum_cons] at same
      obtain ⟨rfl,rest⟩ := still (by simp only [count]; omega)
      refine ⟨Splits.still ⟨ks,la,pa⟩ (by omega),fun m hm => ?_⟩
      rcases List.mem_append.mp (by simpa only [List.flatten_cons] using hm) with hm | hm
      · exact quiet m hm
      · exact rest m hm

/-- When a group is settled, nothing left in it is wanted. The others were
loaded once each, and each was wanted when its turn came. -/
theorem settle_exact {s t : σ} {pools rest : List (List μ)} (ok : x.settle s pools = .ok (t,rest)) :
    x.Splits s pools.flatten t rest.flatten ∧ ∀ m ∈ rest.flatten, x.wants t m = false := by
  unfold settle at ok
  split at ok
  · cases ok
  · rename_i u left one
    obtain ⟨first,still⟩ := round_exact one
    split at ok
    · obtain ⟨more,quiet⟩ := settle_exact ok
      exact ⟨first.trans more,quiet⟩
    · simp only [Except.ok.injEq,Prod.mk.injEq] at ok
      obtain ⟨rfl,rfl⟩ := ok
      exact ⟨first,(still (by omega)).2⟩
termination_by count pools

/-- Every file in the link comes from the command line and was wanted. -/
theorem run_exact {s t : σ} {groups : List (List (List μ))} (ok : x.run s groups = .ok t) :
    ∃ loaded rest, x.Loads s loaded t ∧ (loaded++rest).Perm (groups.map List.flatten).flatten := by
  induction groups generalizing s with
  | nil => cases ok; exact ⟨[],[],.none _,.nil⟩
  | cons pools groups ih =>
    simp only [run,List.foldlM_cons,bind_ok,pure,Except.pure,Except.ok.injEq] at ok
    obtain ⟨_,⟨⟨u,left⟩,one,rfl⟩,ok⟩ := ok
    obtain ⟨⟨ks,la,pa⟩,_⟩ := settle_exact one
    obtain ⟨ls,rest,lb,pb⟩ := ih ok
    exact ⟨ks++ls,left.flatten++rest,la.trans lb,by
      simpa using (perm_swap ks ls left.flatten rest).trans (pa.append pb)⟩

end Search
end CoreLink
