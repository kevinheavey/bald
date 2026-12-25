import MergeReady

/-! The shards of one name fit in 64 bits together, wherever they start. `countable` counts every fragment once,
but the alignment of a shard's region also counts once for each shard that has a fragment. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open bald_layout_bin_merge_core bald_layout_bin_merge_names bald_layout_bin_merge_shard
variable {σ : Type} [Foreign σ]

private theorem sum_add {B : Type} (f h : B → Nat) : ∀ l : List B, (l.map fun b => f b + h b).sum = (l.map f).sum + (l.map h).sum
  | [] => by simp
  | b :: l => by simp only [List.map_cons,List.sum_cons,sum_add f h l]; omega

theorem sum_swap {A B : Type} (f : A → B → Nat) (ys : List B) : ∀ xs : List A,
    (xs.map fun a => (ys.map (f a)).sum).sum = (ys.map fun b => (xs.map fun a => f a b).sum).sum
  | [] => by simp
  | a :: xs => by simp only [List.map_cons,List.sum_cons,sum_swap f ys xs,sum_add (f a)]

private theorem once (at_ most : Nat) : ∀ n, ((List.range n).map fun s => if at_ = s then most else 0).sum = if at_ < n then most else 0
  | 0 => by simp
  | n+1 => by
    rw [List.range_succ,List.map_append,List.sum_append,once at_ most n]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    split <;> split <;> split <;> omega

/-- Every fragment is in at most one shard. -/
theorem parts_all (g w : FragStage → Nat) (st : List FragStage) (count : Nat) :
    ((List.range count).map (partOf g w st)).sum ≤ (st.map w).sum := by
  unfold partOf
  rw [sum_swap (fun s f => if g f = s then w f else 0) st (List.range count)]
  induction st with
  | nil => simp
  | cons f st ih =>
    simp only [List.map_cons,List.sum_cons,once] at ih ⊢
    split <;> omega

theorem start_all : ∀ (st : List FragStage) (p : Nat), (st.map fun f => f.len.val + p).sum = startOf st st.length + st.length * p := by
  intro st p
  have go : ∀ m ≤ st.length, ((st.take m).map fun f => f.len.val + p).sum = startOf st m + m * p := by
    intro m
    induction m with
    | zero => simp [startOf]
    | succ m ih =>
      intro le
      have at_ : st[m]? = some st[m] := List.getElem?_eq_getElem le
      rw [List.take_add_one,at_,start_step at_,Nat.succ_mul]
      simp only [Option.toList,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,ih (by omega)]
      omega
  simpa using go st.length (le_refl _)

theorem sum_spare {f h : Nat → Nat} {m : Nat} : ∀ {l : List Nat}, (∀ j ∈ l, f j ≤ h j) → (∀ j ∈ l, 0 < f j → f j + m ≤ h j) → 0 < (l.map f).sum →
    (l.map f).sum + m ≤ (l.map h).sum
  | [], _, _, some_ => by simp at some_
  | a :: l, le, more, some_ => by
    have rest := sum_most (l := l) fun j mj => le j (List.mem_cons_of_mem _ mj)
    simp only [List.map_cons,List.sum_cons] at some_ ⊢
    rcases Nat.eq_zero_or_pos (f a) with zero | pos
    · have := sum_spare (l := l) (fun j mj => le j (List.mem_cons_of_mem _ mj)) (fun j mj => more j (List.mem_cons_of_mem _ mj)) (by omega)
      have := le a (List.mem_cons_self ..)
      omega
    · have := more a (List.mem_cons_self ..) pos
      omega

/-- What the shards may take together, each with one more alignment. A shard without fragments takes nothing. -/
theorem budgeted {n : Std.Usize} {i : ShardInputs n} {g : FragStage → Nat} {data : Nat → Slice Std.U8} {fragments bytes most : Nat}
    (w : Within i g data fragments bytes most) {count : Nat} (wide : n.val = count + 1) :
    ∃ budget : Nat → Nat, ((List.range count).map budget).sum < 3 * 2^62 ∧ ∀ sh : Std.Usize, sh.val < count → ∀ share : Nat → Share,
      (∀ j < i.tables.val.length, Takes i sh j (share j)) → 0 < ((List.range i.tables.val.length).map (costs share)).sum →
      ((List.range i.tables.val.length).map (costs share)).sum + most ≤ budget sh.val := by
  have stages (j : Nat) : ∃ st : List FragStage, ∀ id, i.tables.val[j]? = some id → ∃ sec align, i.scans.val[place id]? = some sec ∧ GoodScan sec st g ∧
      (∀ f ∈ st, 0 < f.len.val) ∧ startOf st st.length ≤ (data (place id)).val.length ∧ i.aligns.val[place id]? = some align ∧ align.val ≤ most := by
    cases h : i.tables.val[j]? with
    | none => exact ⟨[],fun _ no => by cases no⟩
    | some id =>
      obtain ⟨sec,st,align,h1,h2,h3,h4,h5,_,h6⟩ := w.each id (List.mem_of_getElem? h)
      exact ⟨st,fun id' eq => by cases eq; exact ⟨sec,align,h1,h2,h3,h4,h5,h6⟩⟩
  choose st stages using stages
  refine ⟨fun sh => ((List.range i.tables.val.length).map fun j => partOf g (fun f => f.len.val + 2 * most) (st j) sh).sum,?_,fun sh lt share takes some_ => ?_⟩
  · rw [sum_swap (fun sh j => partOf g (fun f => f.len.val + 2 * most) (st j) sh) (List.range i.tables.val.length) (List.range count)]
    have each : ((List.range i.tables.val.length).map fun j => ((List.range count).map fun sh => partOf g (fun f => f.len.val + 2 * most) (st j) sh).sum).sum ≤
        (i.tables.val.map fun id => (data (place id)).val.length + slotsOf i.scans.val id * (2 * most)).sum := by
      rw [← sum_places i.tables.val (fun id => (data (place id)).val.length + slotsOf i.scans.val id * (2 * most))
        (fun j => (i.tables.val[j]?.map fun id => (data (place id)).val.length + slotsOf i.scans.val id * (2 * most)).getD 0) fun j x at_ => by simp [at_]]
      refine sum_most fun j mj => ?_
      have at_ := List.getElem?_eq_getElem (List.mem_range.mp mj)
      obtain ⟨sec,align,h1,h2,_,h4,_⟩ := stages j _ at_
      refine (parts_all g _ (st j) count).trans ?_
      rw [start_all,at_]
      have : slotsOf i.scans.val (i.tables.val[j]'(List.mem_range.mp mj)) = (st j).length := by simp [slotsOf,h1,h2.records]
      simp only [Option.map_some,Option.getD_some,this]
      omega
    have split (l : List MergeInputId) : (l.map fun id => (data (place id)).val.length + slotsOf i.scans.val id * (2 * most)).sum =
        (l.map fun id => (data (place id)).val.length).sum + (l.map (slotsOf i.scans.val)).sum * (2 * most) := by
      induction l with
      | nil => simp
      | cons a l ih => simp only [List.map_cons,List.sum_cons,ih,Nat.add_mul]; omega
    rw [split] at each
    have := Nat.mul_le_mul_right (2 * most) w.records
    have twice : fragments * (2 * most) = 2 * (fragments * most) := by rw [Nat.mul_left_comm]
    have := w.bounded.gaps
    have := w.bounded.bytes
    have := w.spans
    omega
  · have one (j : Nat) (mj : j ∈ List.range i.tables.val.length) : costs share j + (share j).own.val.length * most ≤ partOf g (fun f => f.len.val + 2 * most) (st j) sh.val := by
      obtain ⟨id,first,offset,ni,h1,h2,h3,h4,h5,h6,h7,h8⟩ := takes j (List.mem_range.mp mj)
      obtain ⟨sec,align,s1,good,filled,whole,s2,le⟩ := stages j id h1
      obtain ⟨s',a,b,p1,p2,p3,up,inside,own,long,_⟩ := shard_part_sound _ _ _ _ h3
      dsimp only at own long
      rw [h2,s1] at p1; cases p1
      rw [h2,s2] at h8; cases h8
      obtain ⟨a',b',ha,hb,sum,top⟩ := good.runs sh.val (by omega)
      rw [p2] at ha; cases ha
      rw [p3] at hb; cases hb
      have size : b.val - a.val = before g (st j) sh.val (st j).length := by omega
      have spans := (run_records good filled p2 (st j).length (le_refl _)).2.2 (2 * most)
      rw [size] at own
      rw [← own,← long,List.take_length] at spans
      have len : (share j).own.val.length = before g (st j) sh.val (st j).length := by
        rw [own,List.length_take,List.length_drop]; omega
      have := left_over_most (size := spanOf (share j).long) le (share j).own.val
      rw [← len,Nat.mul_left_comm] at spans
      unfold costs
      omega
    refine sum_spare (fun j mj => by have := one j mj; omega) (fun j mj pos => ?_) some_
    have := one j mj
    have : 0 < (share j).own.val.length := by
      rcases List.eq_nil_or_concat (share j).own.val with none_ | ⟨_,_,eq⟩
      · simp [costs,left_over,none_] at pos
      · rw [eq]; simp
    have := Nat.le_mul_of_pos_left most this
    omega

#print axioms budgeted
end bald_layout_bin_merge_dedup
