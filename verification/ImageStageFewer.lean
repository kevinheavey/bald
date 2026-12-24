import ImageStageProofs

/-! Bald can keep sections that no program needs, for example `.stapsdt.base` for the notes of debuggers, as GNU ld does, or data with a name that a dropped
library defines too. A layout that is right for these too is right for the others alone. -/
namespace SystemLink.Stages

theorem LayoutImage.pairs_apart {l : List (Nat × Nat)} (h : l.Pairwise fun s t => s.1+s.2 ≤ t.1 ∨ t.1+t.2 ≤ s.1 ∨ s.2 = 0 ∨ t.2 = 0) : apart l = true := by
  have step : ∀ m : List (Nat × Nat), m.Pairwise (fun s t => s.1+s.2 ≤ t.1) → ((m.zip (m.drop 1)).all fun (s,t) => s.1+s.2 ≤ t.1) = true := by
    intro m
    induction m with
    | nil => simp
    | cons a m ih =>
      cases m with
      | nil => simp
      | cons b m =>
        intro all
        have := List.pairwise_cons.mp all
        simp only [List.drop_succ_cons,List.drop_zero,List.zip_cons_cons,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ih ⊢
        exact ⟨this.1 b (by simp),by simpa using ih this.2⟩
  refine step _ ?_
  have kept : ((l.filter (·.2 != 0)).mergeSort fun s t => s.1 ≤ t.1).Pairwise fun s t => s.1+s.2 ≤ t.1 ∨ t.1+t.2 ≤ s.1 ∨ s.2 = 0 ∨ t.2 = 0 :=
    (List.Perm.pairwise_iff (fun h => by rcases h with h|h|h|h <;> simp [h]) (List.mergeSort_perm _ _)).mpr (h.sublist List.filter_sublist)
  have sorted := List.pairwise_mergeSort (le := fun s t : Nat × Nat => decide (s.1 ≤ t.1)) (fun a b c h k => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true,decide_eq_true_eq]; omega) (l.filter (·.2 != 0))
  refine (kept.and sorted).imp_of_mem fun {s t} ms mt h => ?_
  have some_ {s} (m : s ∈ (l.filter (·.2 != 0)).mergeSort fun s t => s.1 ≤ t.1) : s.2 ≠ 0 := by
    have := (List.mem_filter.mp ((List.mergeSort_perm _ _).subset m)).2
    simpa using this
  have a := some_ ms; have b := some_ mt
  have le := of_decide_eq_true h.2
  omega

namespace LayoutRooms

/-- The program and its startup code don't look for a part by this name. -/
def unnamed (p : LayoutPart) : Bool := !spoken (outputName p.name) && ![".preinit_array",".init_array",".fini_array",".init",".fini"].contains (outputName p.name) &&
  ![".tm_clone_table",".ctors",".dtors",".jcr"].contains p.name

variable {rooms : Array LayoutRoom} {ps rest : List Piece}

theorem own (name : String) (no : ∀ p ∈ rest, outputName p.name ≠ name) :
    (ps++rest).filter (fun p => p.size != 0 && outputName p.name == name) = ps.filter fun p => p.size != 0 && outputName p.name == name := by
  have : rest.filter (fun p => p.size != 0 && outputName p.name == name) = [] := List.filter_eq_nil_iff.mpr fun p mem => by simp [no p mem]
  rw [List.filter_append,this,List.append_nil]

/-- A room with one name has none of the others. -/
theorem whole_fewer {name : String} {holds : List Piece → LayoutRoom → Bool} (no : ∀ p ∈ rest, outputName p.name ≠ name)
    (h : whole rooms (ps++rest) name holds = true) : whole rooms ps name holds = true := by
  unfold whole at h ⊢
  simp only [own name no] at h
  generalize is : ps.filter (fun p => p.size != 0 && outputName p.name == name) = l at h ⊢
  cases l with
  | nil => rfl
  | cons p l =>
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨h.1,?_⟩
    obtain ⟨r,at_,found⟩ := (Option.any_eq_true _ _).mp h.2
    simp only [Bool.and_eq_true,beq_iff_eq] at found
    have same : row ps p.room = row (ps++rest) p.room := by
      have most : (p::l).length ≤ (ps.filter fun s => s.room == p.room && s.size != 0).length := by
        rw [← is]
        refine List.Sublist.length_le ?_
        have : ps.filter (fun s => s.size != 0 && outputName s.name == name) =
            (ps.filter fun s => s.room == p.room && s.size != 0).filter fun s => s.size != 0 && outputName s.name == name := by
          rw [List.filter_filter]
          refine List.filter_congr fun s mem => ?_
          cases t : (s.size != 0 && outputName s.name == name) with
          | false => simp
          | true =>
            have r := List.all_eq_true.mp h.1.1 s (by rw [← is]; exact List.mem_filter.mpr ⟨mem,t⟩)
            simp only [Bool.and_eq_true] at t
            simp [beq_iff_eq.mp r,t.1]
        rw [this]; exact List.filter_sublist
      have count := found.2.1
      unfold row at count ⊢
      rw [List.length_mergeSort,List.filter_append,List.length_append] at count
      rw [List.filter_append,List.eq_nil_of_length_eq_zero (l := rest.filter _) (by omega),List.append_nil]
    refine (Option.any_eq_true _ _).mpr ⟨r,at_,?_⟩
    simp only [Bool.and_eq_true,beq_iff_eq,same]
    exact found

theorem whole_same {name : String} {holds holds' : List Piece → LayoutRoom → Bool} (same : ∀ k r, holds (row ps k) r = holds' (row ps k) r) :
    whole rooms ps name holds = whole rooms ps name holds' := by
  unfold whole
  cases ps.filter fun p => p.size != 0 && outputName p.name == name with
  | nil => rfl
  | cons p l => simp only [same]

theorem separate_fewer {es : List (Extra × Nat × Nat)} (h : separate rooms (ps++rest) es = true) : separate rooms ps es = true := by
  unfold separate at h ⊢
  refine List.all_eq_true.mpr fun k mem => LayoutImage.pairs_apart ?_
  have all := LayoutImage.apart_pairs (List.all_eq_true.mp h k mem)
  rw [List.pairwise_append] at all ⊢
  have sub : (ps.filter fun p => p.room == k && p.size != 0).Sublist ((ps++rest).filter fun p => p.room == k && p.size != 0) := by
    rw [List.filter_append]; exact List.sublist_append_left _ _
  have p₁ := List.mergeSort_perm (ps.filter fun p => p.room == k && p.size != 0) fun p s => p.offset ≤ s.offset
  have p₂ := List.mergeSort_perm ((ps++rest).filter fun p => p.room == k && p.size != 0) fun p s => p.offset ≤ s.offset
  have sym {s t : Nat × Nat} (h : s.1+s.2 ≤ t.1 ∨ t.1+t.2 ≤ s.1 ∨ s.2 = 0 ∨ t.2 = 0) : t.1+t.2 ≤ s.1 ∨ s.1+s.2 ≤ t.1 ∨ t.2 = 0 ∨ s.2 = 0 := by
    rcases h with h|h|h|h <;> simp [h]
  refine ⟨?_,all.2.1,fun a ma => all.2.2 a ?_⟩
  · exact (List.Perm.pairwise_iff sym (p₁.map _)).mpr (((List.Perm.pairwise_iff sym (p₂.map _)).mp all.1).sublist (sub.map _))
  · obtain ⟨p,mp,rfl⟩ := List.mem_map.mp ma
    exact List.mem_map_of_mem (p₂.symm.subset (sub.subset (p₁.subset mp)))

end LayoutRooms

open LayoutRooms

/-- The parts of the program alone, if nothing looks for the others, neither by name nor because it describes one of them, and if they don't make
constants of the program writable. -/
theorem LayoutResult.Serves.fewer {x : LayoutInput} {l : LayoutResult} {first more : List LayoutPart} (parts : x.parts = first++more)
    (free : ∀ p ∈ more, unnamed p = true) (still : ∀ p ∈ more, p.writes = true → ∀ s ∈ first, outputName s.name = outputName p.name → s.writes = true) (own : ∀ s ∈ first, ∀ t ∈ more, t.file = s.file → s.owner ≠ some t.index) (h : l.Serves x) :
    ({l with pieces := l.pieces.take first.length} : LayoutResult).Serves {x with parts := first} := by
  have all_ := h _ (by unfold LayoutResult.conditions; exact List.mem_cons_self)
  simp only [Bool.and_eq_true,beq_iff_eq,parts] at all_
  obtain ⟨contents,seats⟩ := all_
  have front : (l.pieces.take first.length).map (·.toLayoutPart) = first := by rw [List.map_take,contents,List.take_left']; rfl
  have back : (l.pieces.drop first.length).map (·.toLayoutPart) = more := by rw [List.map_drop,contents,List.drop_left']; rfl
  have split := (List.take_append_drop first.length l.pieces).symm
  have mem₁ {s : Piece} (m : s ∈ l.pieces.take first.length) : s.toLayoutPart ∈ first := front ▸ List.mem_map_of_mem m
  have mem₂ {s : Piece} (m : s ∈ l.pieces.drop first.length) : s.toLayoutPart ∈ more := back ▸ List.mem_map_of_mem m
  generalize l.pieces.take first.length = ps at *
  generalize l.pieces.drop first.length = rest at *
  have names {s : Piece} (m : s ∈ rest) := free _ (mem₂ m)
  simp only [unnamed,Bool.and_eq_true,Bool.not_eq_true'] at names
  have room (y) (m : y ∈ LayoutRooms.parts x.setting l.rooms l.pieces (x.extras.zip l.seats)) : y.2 = true :=
    h y (by unfold LayoutResult.conditions; exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))))
  simp only [LayoutRooms.parts,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at room
  rw [split] at room
  obtain ⟨r1,r2,r3,r4,r5,r6,r7⟩ := room
  have ranges : l.ranges = true := h ("section ranges",l.ranges) (by unfold LayoutResult.conditions; simp)
  -- A part describes the same section as before.
  have owner (s : Piece) (m : s ∈ ps) : LayoutResult.owner {l with pieces := ps} s = l.owner s := by
    unfold LayoutResult.owner
    cases e : s.owner with
    | none => rfl
    | some n =>
      simp only [Option.bind_some]
      rw [split,List.find?_append]
      have : rest.find? (fun t => t.file == s.file && t.index == n) = none := by
        rw [List.find?_eq_none]
        intro t mt both
        simp only [Bool.and_eq_true,beq_iff_eq] at both
        exact own _ (mem₁ m) _ (mem₂ mt) both.1 (by rw [e,both.2])
      rw [this,Option.or_none]
      rfl
  have only {name : String} (says : spoken name = true ∨ [".preinit_array",".init_array",".fini_array",".init",".fini"].contains name = true) :
      ∀ p ∈ rest, outputName p.name ≠ name := by
    rintro p m rfl
    have := names m
    rcases says with a|a
    · rw [this.1.1] at a; cases a
    · rw [this.1.2] at a; cases a
  intro y mem
  unfold LayoutResult.conditions at mem
  simp only [List.cons_append,List.mem_cons,List.mem_append] at mem
  rcases mem with rfl|rfl|rfl|mem|mem
  · simp [front,seats]
  · exact h ("names of the linker",l.named x) (by unfold LayoutResult.conditions; simp)
  · unfold LayoutResult.ranges at ranges ⊢
    rw [Bool.and_eq_true] at ranges ⊢
    constructor
    · have same : (l.pieces.map (outputName ·.name)).filter spoken = (ps.map (outputName ·.name)).filter spoken := by
        have : (rest.map (outputName ·.name)).filter spoken = [] := List.filter_eq_nil_iff.mpr fun n mn => by
          obtain ⟨p,mp,rfl⟩ := List.mem_map.mp mn
          simp [(names mp).1.1]
        rw [split,List.map_append,List.filter_append,this,List.append_nil]
      have old := ranges.1
      rw [same] at old
      refine List.all_eq_true.mpr fun name mn => ?_
      have says : spoken name = true := by
        have := List.mem_eraseDups.mp mn
        exact (List.mem_filter.mp this).2
      have now := whole_fewer (only (.inl says)) (by rw [← split]; exact List.all_eq_true.mp old name mn)
      refine (whole_same fun k r => ?_).symm.trans now
      have inside : ∀ s ∈ row ps k, LayoutResult.owner {l with pieces := ps} s = l.owner s := fun s m =>
        owner s (List.mem_filter.mp ((List.mergeSort_perm _ _).subset m)).1
      generalize row ps k = parts at inside
      have some_ : (parts.any fun s => (LayoutResult.owner {l with pieces := ps} s).isSome) = parts.any fun s => (l.owner s).isSome :=
        Bool.eq_iff_iff.mpr (by simp only [List.any_eq_true]; exact exists_congr fun s => and_congr_right fun m => by rw [inside s m])
      have turn : ((parts.zip (parts.drop 1)).all fun (s,t) => (LayoutResult.owner {l with pieces := ps} s).getD 0 ≤ (LayoutResult.owner {l with pieces := ps} t).getD (2^64)) =
          (parts.zip (parts.drop 1)).all fun (s,t) => (l.owner s).getD 0 ≤ (l.owner t).getD (2^64) :=
        Bool.eq_iff_iff.mpr (by
          simp only [List.all_eq_true]
          refine forall_congr' fun z => forall_congr' fun m => ?_
          rw [inside _ (List.of_mem_zip m).1,inside _ (List.mem_of_mem_drop (List.of_mem_zip m).2)])
      rw [some_,turn]
    · refine List.all_eq_true.mpr fun z mz => ?_
      have := List.all_eq_true.mp ranges.2 z mz
      simp only [Bool.or_eq_true] at this ⊢
      rcases this with a|a
      · exact .inl a
      · by_cases says : spoken z.1.name = true
        · refine .inr ?_
          rw [split,List.any_append,Bool.or_eq_true] at a
          rcases a with a|a
          · exact a
          · obtain ⟨p,mp,e⟩ := List.any_eq_true.mp a
            simp only [Bool.and_eq_true,beq_iff_eq] at e
            exact absurd e.2 (only (.inl says) p mp)
        · exact .inl (.inr (by simpa using says))
  · simp only [LayoutRooms.parts,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact List.all_eq_true.mpr fun p m => List.all_eq_true.mp r1 p (List.mem_append_left _ m)
    · refine List.all_eq_true.mpr fun p m => ?_
      have := List.all_eq_true.mp r2 p (List.mem_append_left _ m)
      have same (r : LayoutRoom) : drawn (ps++rest) p r = drawn ps p r := by
        unfold drawn
        cases w : p.writes with
        | true => simp
        | false =>
          have : (rest.any fun s => s.room == p.room && outputName s.name == outputName p.name && s.writes && change s.toLayoutPart == r.change) = false :=
            List.any_eq_false.mpr fun s ms e => by
              simp only [Bool.and_eq_true,beq_iff_eq] at e
              have := still _ (mem₂ ms) e.1.2 _ (mem₁ m) e.1.1.2.symm
              rw [w] at this; cases this
          rw [List.any_append,this,Bool.or_false]
      simp only [same] at this
      exact this
    · exact r3
    · exact separate_fewer r4
    · exact List.all_eq_true.mpr fun n m => whole_fewer (only (.inr (by revert m; simp; rintro (rfl|rfl|rfl) <;> simp))) (List.all_eq_true.mp r5 n m)
    · exact List.all_eq_true.mpr fun n m => whole_fewer (only (.inr (by revert m; simp; rintro (rfl|rfl) <;> simp))) (List.all_eq_true.mp r6 n m)
    · refine List.all_eq_true.mpr fun n m => ?_
      have := List.all_eq_true.mp r7 n m
      have none_ : rest.filter (·.name == n) = [] := List.filter_eq_nil_iff.mpr fun p mp e => by
        have := (names mp).2
        rw [beq_iff_eq.mp e,List.contains_iff_mem.mpr m] at this; cases this
      rw [List.filter_append,none_,List.append_nil] at this
      exact this
  · exact h y (by unfold LayoutResult.conditions; exact List.mem_append_right _ mem)

#print axioms LayoutResult.Serves.fewer

end SystemLink.Stages
