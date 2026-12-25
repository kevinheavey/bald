import ParModel

/-! What threads leave in a table that they share. Each thread writes its rows in its own order, and the writes of all threads happen in some interleaving. If no two
threads write to the same slot, the interleaving does not matter: a slot has what its thread left there, and a slot without a thread keeps its value. This is what the models
with `bald_par.settled` assume. It remains assumed that a program whose threads never access one slot at a time in conflict behaves like some interleaving, as the memory model of Rust says, and
that the join makes all writes visible. -/
open Aeneas Aeneas.Std Result
namespace SharedWrites
variable {V : Type}

/-- Writes in this order: each one is a slot and its new value. -/
def run (m : List V) (ws : List (Nat × V)) : List V := ws.foldl (fun m w => m.set w.1 w.2) m

/-- `ws` has the writes of all threads, those of each thread in its own order. -/
inductive Interleaves : List (List (Nat × V)) → List (Nat × V) → Prop
  | done {ts} : (∀ t ∈ ts, t = []) → Interleaves ts []
  | next {before w rest after ws} : Interleaves (before ++ rest :: after) ws → Interleaves (before ++ (w :: rest) :: after) (w :: ws)

/-- No two threads write to one slot. -/
def Apart (ts : List (List (Nat × V))) : Prop := ts.Pairwise fun t u => ∀ w ∈ t, ∀ x ∈ u, w.1 ≠ x.1

theorem run_length : ∀ (ws : List (Nat × V)) (m : List V), (run m ws).length = m.length
  | [], _ => rfl
  | w :: ws, m => (run_length ws (m.set w.1 w.2)).trans (by simp)

/-- Only the writes to a slot matter for it. -/
theorem run_slot (a : Nat) : ∀ (ws : List (Nat × V)) (m n : List V), m.length = n.length → m[a]? = n[a]? → (run m ws)[a]? = (run n (ws.filter (·.1 == a)))[a]?
  | [], _, _, _, h => h
  | w :: ws, m, n, len, h => by
    rw [List.filter_cons]
    split
    · rename_i same
      have same : w.1 = a := by simpa using same
      exact run_slot a ws _ _ (by simp [len]) (by simp [List.getElem?_set,same,len])
    · rename_i other
      have other : w.1 ≠ a := by simpa using other
      exact run_slot a ws _ _ (by simp [len]) (by rw [List.getElem?_set_ne other]; exact h)

/-- The writes to a slot are those of the only thread that has any. -/
theorem slot_of {ts : List (List (Nat × V))} {ws : List (Nat × V)} (h : Interleaves ts ws) (a : Nat) : ∀ i (lt : i < ts.length),
    (∀ j (lt : j < ts.length), j ≠ i → ∀ w ∈ ts[j], w.1 ≠ a) → ws.filter (·.1 == a) = ts[i].filter (·.1 == a) := by
  induction h with
  | done none_ => intro i lt _; rw [none_ _ (List.getElem_mem lt)]
  | @next before w rest after ws _ ih =>
    intro i lt only_
    have len : (before ++ rest :: after).length = (before ++ (w :: rest) :: after).length := by simp
    have same (j) (ne : j ≠ before.length) (lt : j < (before ++ rest :: after).length) : (before ++ rest :: after)[j] = (before ++ (w :: rest) :: after)[j]'(len ▸ lt) := by
      rcases Nat.lt_or_gt_of_ne ne with l | g
      · rw [List.getElem_append_left l,List.getElem_append_left l]
      · obtain ⟨k,hk⟩ : ∃ k, j-before.length = k+1 := ⟨j-before.length-1,by omega⟩
        rw [List.getElem_append_right (by omega),List.getElem_append_right (by omega)]
        simp only [hk,List.getElem_cons_succ]
    have own : (before ++ rest :: after)[before.length]'(by simp) = rest := by simp
    have own' : (before ++ (w :: rest) :: after)[before.length]'(by simp) = w :: rest := by simp
    have others : ∀ j (lt : j < (before ++ rest :: after).length), j ≠ i → ∀ x ∈ (before ++ rest :: after)[j], x.1 ≠ a := by
      intro j lt' ne x m
      by_cases e : j = before.length
      · subst e
        rw [own] at m
        exact only_ _ (len ▸ lt') ne x (by rw [own']; exact List.mem_cons_of_mem _ m)
      · rw [same j e lt'] at m
        exact only_ j (len ▸ lt') ne x m
    have rest_ := ih i (len ▸ lt) others
    by_cases e : i = before.length
    · subst e
      rw [own] at rest_
      rw [own',List.filter_cons,List.filter_cons,rest_]
    · rw [same i e (len ▸ lt)] at rest_
      have off : w.1 ≠ a := only_ before.length (by simp) (Ne.symm e) w (by rw [own']; exact List.mem_cons_self)
      rw [List.filter_cons,ite_eq_right (by simpa using off),rest_]

theorem nowhere {ts : List (List (Nat × V))} {ws : List (Nat × V)} (h : Interleaves ts ws) : ∀ w ∈ ws, ∃ t ∈ ts, w ∈ t := by
  induction h with
  | done => simp
  | @next before w rest after ws _ ih =>
    intro x m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨x :: rest,by simp,List.mem_cons_self⟩
    · obtain ⟨t,mt,mx⟩ := ih x m
      simp only [List.mem_append,List.mem_cons] at mt
      rcases mt with b | rfl | c
      · exact ⟨t,by simp [b],mx⟩
      · exact ⟨w :: t,by simp,List.mem_cons_of_mem _ mx⟩
      · exact ⟨t,by simp [c],mx⟩

/-- **Every interleaving leaves the same table.** A slot that thread `i` writes has the value that the thread alone would leave there, and any other slot keeps its own. -/
theorem settles {ts : List (List (Nat × V))} (apart : Apart ts) {ws : List (Nat × V)} (h : Interleaves ts ws) (m : List V) : (run m ws).length = m.length ∧
    (∀ t ∈ ts, ∀ w ∈ t, (run m ws)[w.1]? = (run m t)[w.1]?) ∧ ∀ a, (∀ t ∈ ts, ∀ w ∈ t, w.1 ≠ a) → (run m ws)[a]? = m[a]? := by
  refine ⟨run_length ws m,fun t mt w mw => ?_,fun a free => ?_⟩
  · obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mt
    have pairs := List.pairwise_iff_getElem.mp apart
    have one := slot_of h w.1 i lt fun j lt' ne x mx same => by
      rcases Nat.lt_or_gt_of_ne ne with l | g
      · exact pairs j i lt' lt l x mx w mw same
      · exact pairs i j lt lt' g w mw x mx same.symm
    rw [run_slot w.1 ws m m rfl rfl,one,← run_slot w.1 _ m m rfl rfl]
  · have none_ : ws.filter (·.1 == a) = [] := List.filter_eq_nil_iff.mpr fun w mw => by
      obtain ⟨t,mt,mx⟩ := nowhere h w mw
      simpa using free t mt w mx
    rw [run_slot a ws m m rfl rfl,none_]; rfl

/-- Threads that run one after another are an interleaving. -/
theorem in_turn : ∀ ts : List (List (Nat × V)), Interleaves ts ts.flatten
  | [] => .done (by simp)
  | [] :: ts => by
    have lead : ∀ {us ws}, Interleaves (V := V) us ws → Interleaves ([] :: us) ws := by
      intro us ws h
      induction h with
      | done none_ => exact .done fun t m => (List.mem_cons.mp m).elim id (none_ t)
      | @next before w rest after ws _ ih => exact .next (before := [] :: before) ih
    simpa using lead (in_turn ts)
  | (w :: t) :: ts => .next (before := []) (in_turn (t :: ts))
termination_by ts => ts.length+ts.flatten.length

/-- What the threads leave, as a model says it: each slot with a writer has its thread's value. -/
def Left (ts : List (List (Nat × V))) (m n : List V) : Prop := n.length = m.length ∧ ∀ t ∈ ts, ∀ w ∈ t, n[w.1]? = (run m t)[w.1]?

/-- **`settled` stands for the real table**: every interleaving fits what the threads did, so what follows from that fact holds for the real table. -/
theorem fits {ts : List (List (Nat × V))} (apart : Apart ts) {ws : List (Nat × V)} (h : Interleaves ts ws) (m : List V) {P : List V → Prop}
    (follows : ∀ n, Left ts m n → P n) : P (run m ws) :=
  have all := settles apart h m
  follows _ ⟨all.1,all.2.1⟩

/-- If the model also says that the other slots stay, it returns the real table. -/
theorem settled_exact {ts : List (List (Nat × V))} (apart : Apart ts) {ws : List (Nat × V)} (h : Interleaves ts ws) (m : List V) :
    bald_par.settled (fun n => Left ts m n ∧ ∀ a, (∀ t ∈ ts, ∀ w ∈ t, w.1 ≠ a) → n[a]? = m[a]?) = ok (run m ws) := by
  have all := settles apart h m
  have real : ∃ n, Left ts m n ∧ ∀ a, (∀ t ∈ ts, ∀ w ∈ t, w.1 ≠ a) → n[a]? = m[a]? := ⟨_,⟨all.1,all.2.1⟩,all.2.2⟩
  unfold bald_par.settled
  rw [dite_eq_left real]
  obtain ⟨left,free⟩ := real.choose_spec
  refine congrArg ok (List.ext_getElem? fun a => ?_)
  by_cases some_ : ∃ t ∈ ts, ∃ w ∈ t, w.1 = a
  · obtain ⟨t,mt,w,mw,rfl⟩ := some_
    rw [left.2 t mt w mw,all.2.1 t mt w mw]
  · have none_ : ∀ t ∈ ts, ∀ w ∈ t, w.1 ≠ a := fun t mt w mw e => some_ ⟨t,mt,w,mw,e⟩
    rw [free a none_,all.2.2 a none_]

#print axioms settles
#print axioms in_turn
#print axioms fits
#print axioms settled_exact
end SharedWrites
