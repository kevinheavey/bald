import ImageStageJoin

/-! What the layout gives for the condition `startup routines` of the claim: the pieces of `.init` and `.fini` are in the order of the inputs, and none overlaps the next.
The no-ops between them are in `aeneas/CodeFillRoutines`. -/
namespace SystemLink.Stages
open SystemLink.Meaning LinkReference Relr Std

variable {c : Case} {kept : Section → Bool} {x : LayoutInput} {l : LayoutResult} {more : List (Nat × Nat)}

/-- Only these names lead to an output section that no family of names has. -/
theorem outputName_only {t : String} (mem : t ∈ [".init",".fini"]) (n : String) : outputName n = t ↔ n = t := by
  constructor
  · have which : t = ".init" ∨ t = ".fini" := by simpa using mem
    clear mem
    unfold outputName
    dsimp only
    generalize fams : ([_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_] : List String) = families
    generalize links : ([_,_,_,_,_,_,_,_,_] : List (String × String)) = once
    have apart : ∀ f ∈ families, f ≠ t := by subst fams; rcases which with rfl|rfl <;> decide +kernel
    have apart' : ∀ p ∈ once, p.2 ≠ t := by subst links; rcases which with rfl|rfl <;> decide +kernel
    have others : ".init_array" ≠ t ∧ ".fini_array" ≠ t ∧ ".data.rel.ro" ≠ t := by rcases which with rfl|rfl <;> decide +kernel
    clear fams links
    cases a : families.find? fun f => n == f || n.startsWith (f++".") with
    | some f =>
      intro h
      dsimp only at h
      split at h
      · exact absurd h others.1
      · exact absurd h others.2.1
      · exact absurd h others.2.2
      · exact absurd h (apart f (List.mem_of_find?_eq_some a))
    | none =>
      cases b : once.find? fun p => n.startsWith p.1 with
      | some p =>
        intro h
        dsimp only [Option.map_some,Option.getD_some] at h
        split at h
        · exact absurd h others.1
        · exact absurd h others.2.1
        · exact absurd h others.2.2
        · exact absurd h (apart' p (List.mem_of_find?_eq_some b))
      | none =>
        intro h
        dsimp only [Option.map_none,Option.getD_none] at h
        split at h
        · exact absurd h others.1
        · exact absurd h others.2.1
        · exact absurd h others.2.2
        · exact h
  · rintro rfl
    revert n; decide +kernel

/-- **`.init` and `.fini` are in order**, for every kind of output. -/
theorem routine_parts (h : Laid c kept x l more) {t : String} (mem : t ∈ [".init",".fini"])
    (all : ∀ i < c.program.atoms.size, c.program.atoms[i]!.data.size ≠ 0 → c.program.atoms[i]!.data.name = t → i ∈ placed c.program kept)
    (orderly : ∀ i j, i < c.program.atoms.size → j < c.program.atoms.size → c.program.atoms[i]!.file = c.program.atoms[j]!.file →
      (i < j ↔ c.program.atoms[i]!.data.index < c.program.atoms[j]!.data.index)) :
    ∃ ps, c.parts (·.name == t) = some ps ∧ Case.inTurn c.ordered ps = true ∧ ∀ y ∈ ps.zip (ps.drop 1), y.1.2+(c.data y.1.1).size ≤ y.2.2 := by
  have names : (fun d : Contribution => d.name == t) = fun d => outputName d.name == t := by
    funext d
    rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq,outputName_only mem]
  rw [names]
  have all' : ∀ i < c.program.atoms.size, c.program.atoms[i]!.data.size ≠ 0 → outputName c.program.atoms[i]!.data.name = t → i ∈ placed c.program kept :=
    fun i lt size nm => all i lt size ((outputName_only mem _).mp nm)
  have one := List.all_eq_true.mp (h.rooms ("startup routines",LayoutRooms.routines l.rooms l.pieces) (by simp [LayoutRooms.parts])) t mem
  cases own : (l.pairs c.program kept).filter (member t) with
  | nil =>
    refine ⟨[],?_,rfl,by simp⟩
    rw [h.parts_of t (k := 0) all' (fun z mz k => by
      have : z ∈ (l.pairs c.program kept).filter (member t) := List.mem_filter.mpr ⟨mz,k⟩
      rw [own] at this; cases this),own]
    simp [ordered]
  | cons z zs =>
    have mz := List.mem_filter.mp (show z ∈ (l.pairs c.program kept).filter (member t) by rw [own]; simp)
    have kz := mz.2
    unfold member at kz
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at kz
    obtain ⟨r,p,ir,ip,nr,al,le,home,count,holds,-⟩ := h.home one (h.pair mz.1).2.2.1 kz.1 kz.2
    have member_ : ∀ y ∈ l.pairs c.program kept, member t y = true → y.2.room = z.2.room := fun y my k => home y.2 (h.pair my).2.2.1 k
    refine ⟨_,h.parts_of t all' member_,?_,?_⟩
    · rw [h.row_of (fun s ms k => home s ms k) count] at holds
      have inside : ∀ y ∈ ordered ((l.pairs c.program kept).filter (member t)), y ∈ l.pairs c.program kept := fun y my =>
        (List.mem_filter.mp ((List.mergeSort_perm _ _).mem_iff.mp my)).1
      exact turns _ (fun a ma b mb => h.turned orderly (inside a ma) (inside b mb)) holds
    · -- Pieces of a room don't share bytes, and they are sorted.
      have sorted : (ordered ((l.pairs c.program kept).filter (member t))).Pairwise fun a b => decide (a.2.offset ≤ b.2.offset) = true :=
        List.pairwise_mergeSort (le := fun a b : Nat × Piece => decide (a.2.offset ≤ b.2.offset))
          (fun _ _ _ a b => decide_eq_true (Nat.le_trans (of_decide_eq_true a) (of_decide_eq_true b)))
          (fun a b => by simp only [Bool.or_eq_true,decide_eq_true_eq]; exact Nat.le_total ..) _
      have once : ((l.pairs c.program kept).filter (member t)).Pairwise fun a b => a.2.offset+a.2.size ≤ b.2.offset ∨ b.2.offset+b.2.size ≤ a.2.offset := by
        rw [List.pairwise_filter,List.pairwise_iff_getElem]
        intro m n hm hn lt am an
        have pm : l.pieces[m]? = some (l.pairs c.program kept)[m].2 := by
          have := List.getElem?_eq_getElem hm
          unfold LayoutResult.pairs at this ⊢
          exact (List.getElem?_zip_eq_some.mp this).2
        have pn : l.pieces[n]? = some (l.pairs c.program kept)[n].2 := by
          have := List.getElem?_eq_getElem hn
          unfold LayoutResult.pairs at this ⊢
          exact (List.getElem?_zip_eq_some.mp this).2
        have fm := am; have fn := an
        unfold member at fm fn
        simp only [Bool.and_eq_true,bne_iff_ne] at fm fn
        exact h.pieces_apart lt pm pn fm.1 fn.1 ((member_ _ (List.getElem_mem hm) am).trans (member_ _ (List.getElem_mem hn) an).symm)
      have once := (List.Perm.pairwise_iff (fun h => h.symm) (List.mergeSort_perm _ fun a b => decide (a.2.offset ≤ b.2.offset))).mpr once
      change (ordered _).Pairwise _ at once
      have inside : ∀ y ∈ ordered ((l.pairs c.program kept).filter (member t)), y ∈ l.pairs c.program kept ∧ member t y = true := fun y my =>
        List.mem_filter.mp ((List.mergeSort_perm _ _).mem_iff.mp my)
      generalize ordered ((l.pairs c.program kept).filter (member t)) = ys at sorted once inside
      rintro ⟨u,v⟩ mu
      rw [← List.map_drop,List.zip_map] at mu
      obtain ⟨⟨a,b⟩,mab,e⟩ := List.mem_map.mp mu
      cases e
      obtain ⟨n,at_⟩ := List.mem_iff_getElem?.mp mab
      rw [List.getElem?_zip_eq_some,List.getElem?_drop] at at_
      obtain ⟨ha,ea⟩ := List.getElem?_eq_some_iff.mp at_.1
      obtain ⟨hb,eb⟩ := List.getElem?_eq_some_iff.mp at_.2
      have s := List.pairwise_iff_getElem.mp sorted n (1+n) ha hb (by omega)
      have o := List.pairwise_iff_getElem.mp once n (1+n) ha hb (by omega)
      rw [ea,eb] at s o
      have ia := inside a (by have := List.getElem_mem ha; rwa [ea] at this)
      have ib := inside b (by have := List.getElem_mem hb; rwa [eb] at this)
      have pa := h.pair_place ia.1 (member_ a ia.1 ia.2) ir ip al
      have pb := h.pair_place ib.1 (member_ b ib.1 ib.2) ir ip al
      have full := ib.2
      unfold member at full
      simp only [Bool.and_eq_true,bne_iff_ne] at full
      have s := of_decide_eq_true s
      dsimp only at s
      dsimp only [Prod.map]
      dsimp only at o full
      rw [pa.1,pb.1,← pa.2.2.1]
      omega

#print axioms routine_parts
end SystemLink.Stages
