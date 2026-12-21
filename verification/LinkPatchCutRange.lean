import LinkPatchCutLoop

/-! The input slice of a cursor copy is exactly a contiguous slice
of the compacted list at the destination offset. No contents of
relocations or alignment padding are used in this equality. -/
namespace LinkPatch.Relax.Cursor
open Relr.Store

def Span.write (base : Nat) (xs : List Nat) (s : Span) : Write :=
  ⟨base+s.dest,(xs.drop s.start).take (s.stop-s.start)⟩

variable {xs : List Nat} {ds spent rest : Cuts} {lo hi : Nat}

private theorem slice (order : lo ≤ hi) (fit : hi ≤ xs.length)
    (shifted : ∀ i, lo ≤ i → i ≤ hi → rank ds i + total spent = i)
    (plain : ∀ i, lo ≤ i → i < hi → protectedAt ds i = false) :
    ((thin ds xs).drop (rank ds lo)).take (rank ds hi-rank ds lo) =
      (xs.drop lo).take (hi-lo) := by
  have a := shifted lo (Nat.le_refl _) order
  have b := shifted hi order (Nat.le_refl _)
  have c := mono ds fit
  apply List.ext_getElem
  · simp only [List.length_take,List.length_drop,length]
    omega
  intro k left right
  simp only [List.length_take,List.length_drop] at right
  have top : lo+k < hi := by omega
  have ll := Nat.le_add_right lo k
  have idx := shifted (lo+k) ll (Nat.le_of_lt top)
  have it := kept (plain _ ll top) (xs := xs) (by omega)
  have hit := strict (plain _ ll top) (Nat.lt_of_lt_of_le top fit)
  rw [List.getElem?_eq_getElem (by rw [length]; exact hit),Option.some.injEq] at it
  simp only [List.getElem_take,List.getElem_drop]
  rw [← it]
  congr 1
  omega

theorem projected (base : Nat) (sorted : valid xs.length 0 ds)
    (split : ds = spent ++ rest) (prev : ∀ d ∈ spent, d.stop ≤ lo)
    (next : ∀ d ∈ rest, hi ≤ d.start) (order : lo ≤ hi) (fit : hi ≤ xs.length) :
    total spent ≤ lo ∧
      (emit lo hi (total spent)).map (Span.write base xs) =
        gap base (thin ds xs) (rank ds lo) (rank ds hi) := by
  have shifted : ∀ i, lo ≤ i → i ≤ hi → rank ds i + total spent = i := fun _ l h =>
    border sorted split (fun d m => Nat.le_trans (prev d m) l) (fun d m => Nat.le_trans h (next d m))
  have plain : ∀ i, lo ≤ i → i < hi → protectedAt ds i = false := by
    intro i a b
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨d,m,inside⟩ := List.any_eq_true.mp hit
    have h := of_decide_eq_true inside
    rw [split,List.mem_append] at m
    rcases m with left | right
    · have := prev d left
      omega
    · have := next d right
      omega
  have a := shifted lo (Nat.le_refl _) order
  have b := shifted hi order (Nat.le_refl _)
  refine ⟨by omega,?_⟩
  have eq := slice order fit shifted plain
  have lt : rank ds lo < rank ds hi ↔ lo < hi := by omega
  simp [gap,emit,lt,eq,show lo-total spent = rank ds lo by omega]
  split <;> rfl

end LinkPatch.Relax.Cursor
