import DriverBindRegionsMir

/-! Both mutable split loops. G labels positions in the allocation, independent
of the uninitialized bytes. Even an empty suffix produces one slice per row. -/
open Aeneas Aeneas.Std Result LinkReference.Keys KeyNumbers.bald_resolve_names
namespace DriverBindRegions
set_option maxHeartbeats 1200000
variable {G : Type} {rs : List Row}

def part (rs : List Row) (buf : List G) (i : Nat) (r : Row) :=
  (buf.drop (before rs i)).take (width r)

structure Cuts (rs : List Row) (buf : List G) (pieces : List (List G)) : Prop where
  length : pieces.length = rs.length
  each : ∀ i r, rs[i]? = some r → pieces[i]? = some (part rs buf i r)

theorem cuts (sections : Bool) (buf : List G)
    (size : buf.length = sum rs ∨ sections = true ∧ buf = []) :
    ∃ pieces, split sections rs buf = some pieces ∧ Cuts rs buf pieces := by
  induction rs generalizing buf with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | cons r rs ih =>
    let len := if sections && buf.isEmpty then 0 else width r
    have total : sum (r :: rs) = width r + sum rs := by simp [sum]
    have props : len ≤ buf.length ∧ buf.take len = buf.take (width r) ∧
        buf.drop len = buf.drop (width r) ∧
        ((buf.drop len).length = sum rs ∨ sections = true ∧ buf.drop len = []) := by
      rcases size with h | ⟨e,h⟩
      · have same : len = width r := by
          unfold len
          split
          · rename_i emp
            have zero : buf = [] := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp emp).2
            rw [zero,List.length_nil] at h
            omega
          · rfl
        rw [same,List.length_drop]
        exact ⟨by omega,rfl,rfl,.inl (by omega)⟩
      · simp [h,e,len]
    obtain ⟨ps,run,tail⟩ := ih _ props.2.2.2
    refine ⟨buf.take len :: ps,?_,by simp [tail.length],?_⟩
    · rw [split]
      change (do guard (len ≤ buf.length); let xs ← split sections rs (buf.drop len)
                 pure (buf.take len :: xs)) = _
      simp [guard,props.1,run]
    intro i row hit
    cases i with
    | zero =>
      simp at hit
      subst row
      simp [part,before,sum,props.2.1]
    | succ i =>
      rw [List.getElem?_cons_succ,tail.each i row hit]
      simp [part,props.2.2.1,before,sum]

theorem workAt {gs : List (List G)} {ss : List (List Std.U32)} {buf : List G} {secs}
    (g : Cuts rs buf gs) (s : Cuts rs secs ss) {i r} (hit : rs[i]? = some r) :
    (work rs gs ss)[i]? = some (((r,part rs buf i r),part rs secs i r),i) := by
  have get : ((rs.zip gs).zip ss)[i]? = some ((r,part rs buf i r),part rs secs i r) := by
    rw [List.getElem?_zip_eq_some,List.getElem?_zip_eq_some]
    exact ⟨⟨hit,g.each i r hit⟩,s.each i r hit⟩
  rw [work,List.getElem?_zipIdx,get]
  simp

theorem mapCalls {A B : Type} {xs : List A} (f : A → Option B)
    (good : ∀ (i : Nat) x, xs[i]? = some x → ∃ b, f x = some b) :
    ∃ ys, xs.mapM f = some ys ∧ ys.length = xs.length ∧
      ∀ (i : Nat) x, xs[i]? = some x → ys[i]? = f x := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | cons a xs ih =>
    obtain ⟨b,h⟩ := good 0 a rfl
    obtain ⟨ys,run,size,each⟩ := ih (fun i => good (i+1))
    refine ⟨b :: ys,by simp [List.mapM_cons,h,run],by simp [size],?_⟩
    intro i x hit
    cases i with
    | zero => simp at hit; subst x; exact h.symm
    | succ i => exact each i x hit

#print axioms cuts
#print axioms workAt
#print axioms mapCalls
end DriverBindRegions
