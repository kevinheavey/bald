import BinDelivers
import ArrayRows

/-! Fields of `Delivered` from the proved steps after binning: constructors of one array meet in one section and keep
the order of the proved sort, and what a step appends goes behind the inputs. -/
open LinkReference
namespace DeliverSteps
open StoreInput BinDelivers
open BaldStage (Cargo slotted cargo)

/-! ## Constructors -/

/-- The names that belong to an array: its own, or one with a suffix. -/
theorem family_names {n : List Nat} {f : LinkArrays.Family} (h : LinkArrays.family n = some f) :
    n = f.name ∨ (f = .init ∧ (n = LinkReserved.ascii ".ctors" ∨ (LinkReserved.ascii ".init_array.").isPrefixOf n = true ∨
      (LinkReserved.ascii ".ctors.").isPrefixOf n = true)) ∨
    (f = .fini ∧ (n = LinkReserved.ascii ".dtors" ∨ (LinkReserved.ascii ".fini_array.").isPrefixOf n = true ∨
      (LinkReserved.ascii ".dtors.").isPrefixOf n = true)) := by
  obtain ⟨⟨k,x⟩,found,rfl⟩ := Option.map_eq_some_iff.mp h
  clear h
  unfold LinkArrays.classify at found
  have either : LinkArrays.modern n = some (k,x) ∨ LinkArrays.legacy n = some (k,x) := by
    cases hm : LinkArrays.modern n with
    | none => rw [hm] at found; exact .inr found
    | some y => rw [hm] at found; exact .inl found
  rcases either with h | h
  · unfold LinkArrays.modern at h
    simp only [guard] at h
    split at h
    · obtain ⟨f,mf,h⟩ := List.exists_of_findSome?_eq_some h
      split at h
      · rename_i same; cases h; exact .inl (beq_iff_eq.mp same)
      · split at h
        · rename_i dotted
          obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨y,_,h⟩ := Option.bind_eq_some_iff.mp h
          cases h
          simp only [Bool.and_eq_true] at dotted
          simp only [List.mem_cons,List.not_mem_nil,or_false] at mf
          rcases mf with rfl | rfl | rfl
          · exact absurd dotted.1 (by decide)
          · exact .inr (.inl ⟨rfl,.inr (.inl dotted.2)⟩)
          · exact .inr (.inr ⟨rfl,.inr (.inl dotted.2)⟩)
        · cases h
    · cases h
  · unfold LinkArrays.legacy at h
    simp only [guard] at h
    split at h
    · obtain ⟨⟨f,base⟩,mf,h⟩ := List.exists_of_findSome?_eq_some h
      dsimp only at h
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mf
      split at h
      · rename_i same; cases h
        rcases mf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact .inr (.inl ⟨rfl,.inl (beq_iff_eq.mp same)⟩)
        · exact .inr (.inr ⟨rfl,.inl (beq_iff_eq.mp same)⟩)
      · split at h
        · rename_i dotted
          obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨y,_,h⟩ := Option.bind_eq_some_iff.mp h
          cases h
          rcases mf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact .inr (.inl ⟨rfl,.inr (.inr dotted)⟩)
          · exact .inr (.inr ⟨rfl,.inr (.inr dotted)⟩)
        · cases h
    · cases h

/-- GNU ld's script collects each family in the section of its name. -/
theorem family_output {n : List Nat} {f : LinkArrays.Family} (h : LinkArrays.family n = some f) : Named.outputName n = f.name := by
  have far (w : String) (n : List Nat) (h : (LinkReserved.ascii w).isPrefixOf n = true) : ∃ r, n = LinkReserved.ascii w ++ r := by
    obtain ⟨r,rfl⟩ := List.isPrefixOf_iff_prefix.mp h; exact ⟨r,rfl⟩
  rcases family_names h with rfl | ⟨rfl,rfl | h | h⟩ | ⟨rfl,rfl | h | h⟩
  · cases f <;> decide +kernel
  · decide +kernel
  · obtain ⟨r,rfl⟩ := far _ _ h
    simp [Named.outputName,Named.collector,Named.collected,LinkReserved.ascii,LinkArrays.Family.name]
  · obtain ⟨r,rfl⟩ := far _ _ h
    simp [Named.outputName,Named.collector,Named.collected,LinkReserved.ascii,LinkArrays.Family.name]
  · decide +kernel
  · obtain ⟨r,rfl⟩ := far _ _ h
    simp [Named.outputName,Named.collector,Named.collected,LinkReserved.ascii,LinkArrays.Family.name]
  · obtain ⟨r,rfl⟩ := far _ _ h
    simp [Named.outputName,Named.collector,Named.collected,LinkReserved.ascii,LinkArrays.Family.name]

theorem family_together {p q : Part} (some_ : (LinkArrays.family p.name).isSome) (same : LinkArrays.family q.name = LinkArrays.family p.name) :
    Named.together p q = true := by
  obtain ⟨f,hf⟩ := Option.isSome_iff_exists.mp some_
  have hp := family_output hf
  have hq := family_output (same.trans hf)
  have mixed : Named.mixed p.name = true := by
    unfold Named.mixed; rw [hp]; cases f <;> decide +kernel
  simp [Named.together,hp,hq,mixed]

/-- **The field `arrays` of `Delivered`.** Bald sorts the inputs of an array with `ConstructorSort.sort_exact`, by
the file and the number of each input if the names do not decide. -/
theorem arrays_delivered {named : List Nat} {ps : List Part} {out : Nat → Nat} {meant : Place → Part} {mine : Nat → List Place}
    {tail : Nat → List Tail} {spot : Part → Nat × Nat}
    (meets : ∀ p ∈ ps, ∀ q ∈ ps, out q.block.id = out p.block.id ↔ Named.together p q = true)
    (held : ∀ p ∈ ps, (LinkArrays.family p.name).isSome → ∃ a ∈ mine (out p.block.id), meant a = p)
    (sorted : ∀ p ∈ ps, (LinkArrays.family p.name).isSome →
      ((mine (out p.block.id)).map fun a => ArrayRows.entry spot (meant a)).Pairwise fun x y => ¬ConstructorOrder.Below y x)
    (spots : ∀ p ∈ ps, ∀ q ∈ ps, (LinkArrays.family p.name).isSome → (LinkArrays.family q.name).isSome → Order.before named p q →
      ConstructorOrder.earlier (spot p) (spot q)) :
    ∀ p ∈ ps, (LinkArrays.family p.name).isSome → ∀ q ∈ ps, LinkArrays.family q.name = LinkArrays.family p.name →
      Order.first named p q → out p.block.id = out q.block.id ∧
        ∃ i j : Nat, i < j ∧ (pieces meant (mine (out p.block.id)) (tail (out p.block.id)))[i]? = some (cargo p) ∧
          (pieces meant (mine (out p.block.id)) (tail (out p.block.id)))[j]? = some (cargo q) := by
  intro p mp some_ q mq same first
  have meet := (meets p mp q mq).mpr (family_together some_ same)
  refine ⟨meet.symm,?_⟩
  obtain ⟨a,ma,ha⟩ := held p mp some_
  obtain ⟨c,mc,hc⟩ := held q mq (by rw [same]; exact some_)
  rw [meet] at mc
  have order := sorted p mp some_
  rw [show (fun a => ArrayRows.entry spot (meant a)) = ArrayRows.entry spot ∘ meant from rfl,← List.map_map] at order
  obtain ⟨i,j,lt,hi,hj⟩ := ArrayRows.sorted_index order (List.mem_map.mpr ⟨a,ma,ha⟩) (List.mem_map.mpr ⟨c,mc,hc⟩) some_ same
    (spots p mp q mq some_ (same ▸ some_)) first
  have at_ {i : Nat} {r : Part} (h : ((mine (out p.block.id)).map meant)[i]? = some r) :
      (pieces meant (mine (out p.block.id)) (tail (out p.block.id)))[i]? = some (cargo r) := by
    have low := (List.getElem?_eq_some_iff.mp h).1
    unfold pieces
    rw [List.getElem?_append_left (by simpa using low)]
    rw [show (fun a => cargo (meant a)) = cargo ∘ meant from rfl,← List.map_map,List.getElem?_map,h]
    rfl
  exact ⟨i,j,lt,at_ hi,at_ hj⟩

/-! ## What goes behind the inputs -/

/-- A step that packs more pieces from the end of a section packs the section with them. -/
theorem room_appended (meant : Place → Part) (mine : List Place) (first rest : List Tail) {size stop : Nat}
    (before_ : size = (RunPacking.pack 0 ((pieces meant mine first).map Prod.snd)).2)
    (step : stop = (RunPacking.pack size ((rest.map Tail.cargo).map Prod.snd)).2) :
    stop = (RunPacking.pack 0 ((pieces meant mine (first ++ rest)).map Prod.snd)).2 := by
  have split : pieces meant mine (first ++ rest) = pieces meant mine first ++ rest.map Tail.cargo := by
    unfold pieces; rw [List.map_append,List.append_assoc]
  rw [split,List.map_append,RunPacking.pack_append,step,before_]

/-- It leaves the places of the earlier pieces. -/
theorem places_appended (xs ys : List Cargo) : ∀ e ∈ slotted xs, e ∈ slotted (xs ++ ys) := by
  intro e me
  unfold slotted at me ⊢
  rw [List.map_append,RunPacking.pack_append,List.zip_append (by rw [RunPacking.pack_length,List.length_map])]
  exact List.mem_append_left _ me

#print axioms family_together
#print axioms arrays_delivered
#print axioms room_appended
#print axioms places_appended
end DeliverSteps
