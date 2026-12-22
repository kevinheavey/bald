import LinkReferenceStartup

/-! Account for the order of startup instructions on disk. Two NOBITS
contributions can have the same file offset. Separate loads can have
different translations from virtual addresses to file offsets. -/
namespace LinkReference.Startup
open LinkObjects Packing

private def ordered (a b : Region) := a = b ∨ a.Separated b

private theorem regions_ordered (j : Job) :
    (slots j).Pairwise fun a b => ordered a.output.region b.output.region := by
  have bySection : (outputs j).Pairwise fun a b => ordered a.region b.region := by
    rw [outputs,List.pairwise_flatMap]
    constructor
    · intro r _
      rw [Region.outputs,List.pairwise_map]
      exact List.pairwise_of_forall_mem_list fun _ _ _ _ => Or.inl rfl
    apply List.Pairwise.imp _ (show (regions j).Pairwise Region.Separated from separate ..)
    intro r t h x mx y my
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp my
    exact Or.inr h
  rw [← List.indexed_map_snd (outputs j),List.pairwise_map] at bySection
  rw [slots,List.pairwise_flatMap]
  constructor
  · intro _ _
    rw [members,List.pairwise_map]
    exact List.pairwise_of_forall_mem_list fun _ _ _ _ => Or.inl rfl
  apply List.Pairwise.imp _ bySection
  intro a b h s ms t mt
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ms
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mt
  exact h

theorem file_order (j : Job) :
    (slots j).Pairwise fun a b => a.fileStop ≤ b.file := by
  apply List.Pairwise.imp_of_mem _ ((separated j).and (regions_ordered j))
  intro a b am bm pair
  obtain ⟨_,_,al,_,abase⟩ := slot_span am
  obtain ⟨_,_,bl,_,bbase⟩ := slot_span bm
  obtain ⟨before,same | follows⟩ := pair
  · rw [same] at al abase
    unfold Slot.fileStop fileSize Slot.part
    unfold Region.fileStop Piece.stop Slot.part at abase bbase
    unfold Piece.stop at before
    cases x : a.piece.part.zeroFill <;> cases y : b.piece.part.zeroFill <;>
      simp only [x,y,Bool.false_eq_true,ite_true,ite_false] at abase bbase ⊢ <;> omega
  · have next := follows.2.1
    unfold Slot.fileStop fileSize Slot.part
    unfold Region.fileStop at next
    unfold Region.fileStop Piece.stop Slot.part at abase bbase
    cases x : a.piece.part.zeroFill <;> cases y : b.piece.part.zeroFill <;>
      simp only [x,y,Bool.false_eq_true,ite_true,ite_false] at abase bbase ⊢ <;> omega

private theorem within {a b : Slot} {c : Cell} (mem : c ∈ gap a b) :
    a.fileStop ≤ c.pos ∧ c.stop ≤ b.file := by
  unfold gap at mem
  split at mem
  · obtain ⟨k,h,rfl⟩ := List.mem_map.mp mem
    replace h := List.mem_range.mp h
    simp only [Cell.stop]
    omega
  · contradiction

private theorem ordered_gap (a b : Slot) : (gap a b).Pairwise Cell.follows := by
  unfold gap
  split
  · rw [List.pairwise_map]
    apply List.Pairwise.imp _ List.pairwise_lt_range
    intro i k h
    simp only [Cell.follows,Cell.stop]
    omega
  · exact .nil

private theorem intervals {hi : Nat} {xs : List Slot} {lo : Nat}
    (order : xs.Pairwise fun a b => a.fileStop ≤ b.file)
    (inside : ∀ a ∈ xs, lo ≤ a.file ∧ a.fileStop ≤ hi) :
    (∀ c ∈ padding xs, lo ≤ c.pos ∧ c.stop ≤ hi ∧
      ∀ a ∈ xs, a.fileStop ≤ c.pos ∨ c.stop ≤ a.file) ∧
    (padding xs).Pairwise Cell.follows := by
  induction xs generalizing lo with
  | nil => simp [padding]
  | cons a rest ih =>
    cases rest with
    | nil => simp [padding]
    | cons b bs =>
      obtain ⟨first,more⟩ := List.pairwise_cons.mp order
      obtain ⟨left,tail⟩ := List.forall_mem_cons.mp inside
      have bc := tail b (by simp)
      have mont (s : Slot) : s.file ≤ s.fileStop := Nat.le_add_right ..
      have after (s) (m : s ∈ b :: bs) : b.file ≤ s.file := by
        rcases List.mem_cons.mp m with rfl | live
        · exact Nat.le_refl _
        exact Nat.le_trans (mont b) ((List.pairwise_cons.mp more).1 _ live)
      obtain ⟨bounds,sort⟩ := ih more (lo := b.file)
        (fun s m => ⟨after s m,(tail s m).2⟩)
      rw [show padding (a :: b :: bs) = gap a b ++ padding (b :: bs) by rfl]
      refine ⟨?_,List.pairwise_append.mpr ⟨ordered_gap ..,sort,?_⟩⟩
      · intro c m
        rcases List.mem_append.mp m with h | h
        · obtain ⟨x,y⟩ := within h
          refine ⟨Nat.le_trans left.1 (Nat.le_trans (mont a) x),
            Nat.le_trans y (Nat.le_trans (mont b) bc.2),List.forall_mem_cons.mpr
              ⟨.inl x,fun s sm => .inr (Nat.le_trans y (after s sm))⟩⟩
        · obtain ⟨x,y,clear⟩ := bounds c h
          exact ⟨Nat.le_trans bc.1 x,y,List.forall_mem_cons.mpr
            ⟨.inl (Nat.le_trans (first b (by simp)) x),clear⟩⟩
      · intro c m d n
        exact Nat.le_trans (within m).2 (bounds d n).1

theorem protected_padding (j : Job) :
    (∀ c ∈ padding (slots j), beginAt j ≤ c.pos ∧ c.stop ≤ fileEnd j ∧
      ∀ a ∈ slots j, a.fileStop ≤ c.pos ∨ c.stop ≤ a.file) ∧
    (padding (slots j)).Pairwise Cell.follows :=
  intervals (file_order j) (fun _ m => file_exact m)

end LinkReference.Startup
