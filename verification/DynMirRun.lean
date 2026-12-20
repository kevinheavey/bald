import DynMirLoop

namespace Relr.Dynamic.MirExec
open Rust

def returned : Result Frame → Option (List Nat)
  | .stopped f => match f 0 with
    | .ids out => some out
    | _ => none
  | _ => none

def step (ids : List Nat) (used : Nat → Bool) (acc : List Nat) (i : Nat) :=
  if used i && !seen ids (ids.getD i 0) acc then acc ++ [i] else acc

theorem next {ids used n i acc f} (r : Ready ids used n i acc f)
    (lt : i < n) (fits : i < 2^32) (present : i < ids.length)
    (valid : ∀ j ∈ acc, j < ids.length) :
    ∃ k g, k ≤ 12 ∧ runFrom k 3 f = .pending 3 g ∧
      Ready ids used n (i+1) (step ids used acc i) g := by
  obtain ⟨g,go,rg,key,id,flag⟩ := enter r lt fits (List.getElem?_eq_getElem present)
  cases u : used i
  · refine ⟨5+1,g,by decide,?_,by simpa [step,u] using rg⟩
    unfold runFrom at *
    rw [compose,go]
    exact skip_unused g (by rwa [u] at flag)
  · obtain ⟨h,test,rh,d,b⟩ := test_used rg key id (by rwa [u] at flag) valid
    have prefixRun : runFrom (5+4) 3 f = .pending 14 h := by
      unfold runFrom at *
      rw [compose,go]
      exact test
    have get : ids.getD i 0 = ids[i] := by simp [List.getD,List.getElem?_eq_getElem present]
    cases a : seen ids ids[i] acc
    · obtain ⟨j,added,rj⟩ := push rh d (by rwa [a] at b)
      refine ⟨(5+4)+3,j,by decide,?_,by simpa [step,u,get,a,List.getElem?_eq_getElem present] using rj⟩
      unfold runFrom at *
      rw [compose,prefixRun]
      exact added
    · refine ⟨(5+4)+1,h,by decide,?_,by simpa [step,u,get,a,List.getElem?_eq_getElem present] using rh⟩
      unfold runFrom at *
      rw [compose,prefixRun]
      exact skip_seen h (by rwa [a] at b)

private theorem dead (k : Nat) :
    steps vm retain k .fault = .fault := by
  induction k <;> simp [steps,tick, *]

theorem loop {ids used n} (fits : n ≤ 2^32) (remaining : Nat)
    (i : Nat) (bound : i ≤ ids.length) (pos : i + remaining = n) {acc : List Nat} {f : Frame}
    (r : Ready ids used n i acc f) (valid : ∀ j ∈ acc, j < ids.length)
    (fuel : Nat) (enough : 12*remaining+3 ≤ fuel) :
    returned (runFrom fuel 3 f) =
      if n ≤ ids.length then some ((List.range' i remaining).foldl (step ids used) acc)
      else none := by
  induction remaining generalizing i acc f fuel with
  | zero =>
    simp only [Nat.add_zero] at pos
    subst i
    obtain ⟨g,go,out⟩ := finish r
    rw [show runFrom fuel 3 f = .stopped g from stable go (by omega)]
    simp [returned,out,bound]
  | succ k ih =>
    by_cases h : i < ids.length
    · obtain ⟨cost,g,small,go,rg⟩ := next r (by omega) (by omega) h valid
      have valid' : ∀ j ∈ step ids used acc i, j < ids.length := by
        intro j hj
        unfold step at hj
        split at hj
        · rcases List.mem_append.mp hj with hj|hj
          · exact valid _ hj
          · simp at hj; omega
        · exact valid _ hj
      obtain ⟨extra,e⟩ := Nat.exists_eq_add_of_le (show cost ≤ fuel by omega)
      unfold runFrom at *
      rw [e,compose,go,List.range'_succ,List.foldl_cons]
      exact ih (i+1) (by omega) (by omega) rg valid' extra (by omega)
    · have go := exhausted r (by omega) (by omega)
      obtain ⟨extra,e⟩ := Nat.exists_eq_add_of_le (show 3 ≤ fuel by omega)
      unfold runFrom at *
      rw [e,compose,go,dead,ite_eq_right (by omega)]
      rfl

theorem total (n : Nat) (used : Nat → Bool) (ids : List Nat) (fits : n ≤ 2^32) :
    run retain prior n used ids =
      if n ≤ ids.length then some ((List.range n).foldl (step ids used) []) else none := by
  have h := begin_loop ids used n
  change returned (runFrom (3+(12*n+3)) 0 (start n used ids)) = _
  unfold runFrom at *
  rw [compose,h.1]
  simpa [List.range_eq_range'] using
    loop fits n 0 (Nat.zero_le _) (Nat.zero_add _) h.2 (by simp) _ (Nat.le_refl _)

theorem exact_text {src : String} (checked : validate src) (n : Nat)
    (used : Nat → Bool) (ids : List Nat) (fits : n ≤ 2^32) :
    execute src n used ids =
      if n ≤ ids.length then some ((List.range n).foldl (step ids used) []) else none := by
  simp only [validate,Bool.and_eq_true,beq_iff_eq] at checked
  simp [execute,checked.1,checked.2,total n used ids fits]

theorem failure {src : String} (checked : validate src) (n : Nat)
    (used : Nat → Bool) (ids : List Nat) (fits : n ≤ 2^32) :
    execute src n used ids = none ↔ ids.length < n := by
  rw [exact_text checked n used ids fits]
  split <;> simp_all <;> omega

end Relr.Dynamic.MirExec
