import DriverTwicePairModel

/-! A strict regular walk cannot finish cleanly on the ordered offers
of a permissive duplicate selection. File indices count occurrences. -/
namespace LinkReference.Equivalence.DriverTwiceBind
open CoreLink DriverTwicePair LinkBinding.Mir

private def Recorded (p : Nat × Nat) (s : Walk) : Prop :=
  s.collision = true ∨ (s.rank = .strong ∧ s.winner = some p)

private theorem record (n : String) (i j : Nat) (s : Walk) :
    Recorded (i,j) (visit false n i s ⟨n,j,.regular false⟩) := by
  cases s with
  | mk rank w c => cases rank <;> simp [Recorded,visit,select]

private theorem preserve {p : Nat × Nat} (n : String) (i : Nat)
    (s : Walk) (o : Offer SystemLink.Claim) (h : Recorded p s) :
    Recorded p (visit false n i s o) := by
  obtain ⟨m,j,claim⟩ := o
  cases claim with
  | regular weak =>
    by_cases eq : m = n
    · subst m
      rcases h with c | ⟨rank,w⟩
      · simp [Recorded,visit,c]
      · cases weak <;> simp [Recorded,visit,rank,w,select]
    · simpa [visit,eq] using h
  | _ => exact h

private theorem through {α : Type} {p : Nat × Nat} {f : Walk → α → Walk}
    (step : ∀ s x, Recorded p s → Recorded p (f s x))
    (xs : List α) (s : Walk) (h : Recorded p s) :
    Recorded p (xs.foldl f s) := by
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih => exact ih _ (step s x h)

private theorem after {α : Type} {p : Nat × Nat} {f : Walk → α → Walk}
    (step : ∀ s x, Recorded p s → Recorded p (f s x))
    {x : α} {xs : List α} (mem : x ∈ xs)
    (hit : ∀ s, Recorded p (f s x)) (s : Walk) :
    Recorded p (xs.foldl f s) := by
  obtain ⟨before,rest,rfl⟩ := List.mem_iff_append.mp mem
  rw [List.foldl_append,List.foldl_cons]
  exact through step rest _ (hit _)

theorem owner {rs : Rows} (ok : clean rs (walk false rs) = true)
    {i j : Nat} {os : List (Offer SystemLink.Claim)} {n : String}
    (atRow : rs[i]? = some os) (offered : ⟨n,j,.regular false⟩ ∈ os) :
    (walk false rs n).winner = some (i,j) := by
  have seen : Recorded (i,j) (walk false rs n) := by
    unfold walk
    have mem : (os,i) ∈ rs.zipIdx := List.mem_zipIdx_iff_getElem?.mpr atRow
    refine after ?_ mem ?_ {}
    · exact fun s r => through (preserve n r.2) r.1 s
    · exact after (preserve n i) offered (record n i j)
  have clear := List.all_eq_true.mp (List.all_eq_true.mp ok os
    (List.mem_of_getElem? atRow)) _ offered
  change (!(walk false rs n).collision) = true at clear
  exact (seen.resolve_left (by simpa using clear)).2

def ordered (c : SystemLink.Choosing) : Rows :=
  (DriverAuditRefusal.rows c).map Array.toList

theorem dirty {c : SystemLink.Choosing} (dup : c.Twice) :
    clean (ordered c) (walk false (ordered c)) = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  refine (DriverAuditRefusal.owns_iff c).mp ?_ dup
  refine ⟨fun n => (walk false (ordered c) n).winner,?_⟩
  intro i os atRow n j offered
  exact owner ok (os := os.toList) (by simp [ordered,atRow])
    (Array.mem_toList_iff.mpr offered)

#print axioms owner
#print axioms dirty
end LinkReference.Equivalence.DriverTwiceBind
