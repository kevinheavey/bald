import OutputWitness
import BaldStageFields
import CommandOrder
import FrameStages
import LiveExtra
import LiveTables

/-! Theorems about the stages of a static link, for the link of `OutputWitness`: two objects with code, data, `.bss`, a COMMON symbol and calls by name. -/
open Aeneas Aeneas.Std Result
namespace StageExamples
noncomputable section
open LinkObjects LinkReference LinkPlan BaldStage LinkShared SharedObjects ArrangeWitness PlacedWitness OutputWitness
open LinkResolve hiding Common Demand
open bald_output_apply_types
set_option maxRecDepth 100000

/-- Bald's tables have rows for sections with contents and for the COMMON symbol only. -/
theorem rowed_ : Rowed sections match_ binding files [first,second] decoded.1 decoded.2.1 := by
  refine ⟨fun file sec p row => ?_,fun file sec p row _ => ?_,fun n k off v spelt mem known spells => ?_⟩
  · simp only [sections] at row
    split at row <;> first | decide | cases row
  · obtain ⟨r0,r1,r2,r3,r4,r5⟩ := real
    have found {k j : Nat} {q : Part} (r : Real k j q) (file : k < 2) (low : j < 2^32) := (r.spot low) ▸ (r.stands file low).real
    simp only [sections] at row
    split at row
    · exact found r0 (by decide) (by decide)
    · exact found r1 (by decide) (by decide)
    · exact found r2 (by decide) (by decide)
    · exact found r3 (by decide) (by decide)
    · exact found r4 (by decide) (by decide)
    · exact found r5 (by decide) (by decide)
    · cases row
  · simp only [sections,List.mem_singleton,Prod.mk.injEq] at mem
    obtain ⟨rfl,rfl,rfl⟩ := mem
    obtain rfl : _ = v := Option.some.inj known
    have spells : (ok (letters "c") : Result _) = ok spelt := spells
    simp only [Result.ok.injEq] at spells
    subst spells
    obtain ⟨d,found,id,v,z⟩ := winner names.2.1
    exact ⟨8#u64,8#u64,d,found,v,z,by rw [id]; decide +kernel,part 5,List.getElem_mem _,p5.1.trans id.symm,p5.2.2.2.1,p5.2.2.2.2.2.1,by rw [p5.2.2.2.2.1]; rfl⟩

/-- **Each section has one row** in Bald's tables. -/
theorem rows_numbered : Numbered sections match_ binding decoded.1 := by
  obtain ⟨t,knows,scanned,every⟩ := known
  have := ArrangeClaims.numbered (o := sections) knows fun opt i ps offers read => by
    obtain ⟨rfl,rfl⟩ := one_reading offers read; exact rowed_
  rwa [(program knows.selects).2.2] at this

/-- **Stage 83 holds for this link**: some plan has all that the stage asks for. -/
theorem stage_met : ∃ (t : Target) (stored joined : List Nat) (place : Nat → Nat × Nat), Selects demand t ∧ Mixes t stored ∧ ∀ g : Plan, g.stored = stored →
    (∀ id, ¬g.divided id → g.place id = place id ∧ (id ∈ g.joined ↔ id ∈ joined)) → Merged sections match_ binding t g → Arranged demand [] sections match_ binding t g := by
  obtain ⟨t,knows,scanned,every⟩ := known
  obtain ⟨a,b,c,h⟩ := ArrangeClaims.whole understood knows scanned (ran knows.selects)
  exact ⟨t,a,b,c,knows.selects,h⟩

/-- The code of the first file is part of the program, and not thread-local. -/
theorem code_selected : ∃ t, Selects demand t ∧ part 0 ∈ t.job.parts ∧ isTls (part 0).flags = false := by
  obtain ⟨t,knows,scanned,every⟩ := known
  have mem : part 0 ∈ t.job.parts := every _ (List.getElem_mem _)
  exact ⟨t,knows.selects,mem,Selects.unthreaded knows.selects _ mem⟩

/-- Bald's tables have the code of the first file at the start of output section 0, and the COMMON symbol at offset 8 of output section 2. -/
theorem spots_found : (∃ p o, sections.placements 0 1 = some p ∧ p.out_sec.output_section = .ok (some o) ∧ (0,0) = (o.val,p.offset.val)) ∧
    ∃ n v spelt t, (n,2,8) ∈ sections.commons ∧ binding.globals[n.val]? = some v ∧ bald_resolve_types.Global.impl.name v = .ok spelt ∧
      oracle decoded.1 (key (spelt.val.map (·.val))) = some t ∧ t.sectionId = (part 5).block.id := by
  obtain ⟨t,knows,scanned,every⟩ := known
  have a := arranged knows scanned every
  have m := merged knows scanned every
  have cut := (cut_ knows scanned every).2.1
  have input := (program knows.selects).2.2
  obtain ⟨s0,_,_,_,_,s5⟩ := seats knows scanned every
  have spot (n : Nat) (low : n < 6) : Spot sections match_ binding decoded.1 (plan t).entries (part n low).block.id (seat (part n low).block.id) := by
    have := a.spots (part n low) (by rw [cut]; exact every _ (List.getElem_mem _)) (undivided t _)
    rwa [input] at this
  constructor
  · have h := spot 0 (by decide)
    rw [p0.1] at h
    exact Spot.of_section (s0 ▸ h) rows_numbered same_files.distinct (fun _ h => absurd h List.not_mem_nil) (by decide) (by decide) (by decide)
  · have h := spot 5 (by decide)
    have big : 2^32 ≤ (part 5).block.id % LinkIndex.stride := by rw [p5.1]; decide
    rw [show seat (part 5).block.id = (2,8) by rw [p5.1]; exact s5] at h
    exact Spot.of_common h rows_numbered (fun _ h => absurd h List.not_mem_nil) big

/-- **The bytes of the first file's code and data lie apart** in the output, and the load map suits the reader of unwind sections. -/
theorem layout_found : ∃ t, (4096 ≤ 8192 ∧ (4096+0+(part 0).size ≤ 8192+0 ∨ 8192+0+(part 1).size ≤ 4096+0)) ∧
    (∃ q ∈ (PlacedWitness.plan t).parts t, q.block.id = 2) ∧ FrameMap.Planned image := by
  obtain ⟨t,knows,scanned,every⟩ := known
  have a := arranged knows scanned every
  have placed := addressed knows scanned every
  obtain ⟨cut,parts,_⟩ := cut_ knows scanned every
  obtain ⟨s0,s1,_⟩ := seats knows scanned every
  have mem (n : Nat) (low : n < 6) : part n low ∈ t.job.parts := every _ (List.getElem_mem _)
  have place0 : (PlacedWitness.plan t).place (part 0).block.id = (0,0) := by rw [p0.1]; exact s0
  have place1 : (PlacedWitness.plan t).place (part 1).block.id = (1,0) := by rw [p1.1]; exact s1
  have size0 : (part 0).size = 1 := p0.2.2.2.1
  have size1 : (part 1).size = 1 := p1.2.2.2.1
  have whole : ∀ e ∈ (PlacedWitness.plan t).entries, e.owner ≠ (part 1).block.id := fun _ no => absurd no List.not_mem_nil
  have big : image.size = 8194 := file_size _
  refine ⟨t,⟨by decide,?_⟩,?_,?_⟩
  · have := BaldStage.places_apart a placed (p := part 0) (q := part 1) (by rw [cut]; exact mem 0 _) (by rw [cut]; exact mem 1 _) (by rw [p0.1,p1.1]; decide) (undivided t _) (undivided t _)
      (by rw [size0]; decide) (by rw [size1]; decide) (o := outputs_[0]) (o' := outputs_[1]) (by rw [place0]; rfl) (by rw [place1]; rfl) (by decide) (by decide)
      (by rw [place0,size0]; decide) (by rw [place1,size1]; decide)
    rw [place0,place1] at this
    exact this
  · obtain ⟨q,mq,id⟩ := whole_part (g := PlacedWitness.plan t) (List.mem_append_left _ (mem 1 (by decide))) whole
    exact ⟨q,mq,id.trans p1.1⟩
  · exact FrameStages.planned placed (headed (PlacedWitness.plan t) t).table (by rw [big]; decide) (by rw [big]; decide)

/-- **The code of the first file comes before that of the second**, as in the command. -/
theorem files_in_order : ¬Order.before demand.named (part 3) (part 0) := by
  obtain ⟨r0,_,_,r3,_⟩ := real
  have one := r0.stands (by decide) (by decide)
  have two := r3.stands (by decide) (by decide)
  refine in_order same_files (ps := decoded.2.1) ⟨⟨[],decoded.2.2,rfl,decodes⟩⟩ one two ?_
  rw [r0.spot (by decide),r3.spot (by decide)]
  unfold ConstructorOrder.earlier
  decide

/-- **What the reference keeps has its owner kept, too**, and no input has a table that Bald reads another way than the reference. -/
theorem owners_kept : (∃ start, (winners decoded.1).find (key demand.request.options.start.bytes) = some start ∧ Owned false demand.request.options decoded.1 decoded.2.1 start) ∧ Fixed [first,second] := by
  constructor
  · obtain ⟨_,_,_,_,start,win,_⟩ := selects
    obtain ⟨j,made⟩ : ∃ j, selectParts false demand.request.options .reference decoded.1 decoded.2.1 decoded.2.2 = .ok j := by
      have h := chosen
      unfold reached at h
      split at h
      · rename_i j made; exact ⟨j,made⟩
      · cases h
    exact ⟨start,win,owned_of_select made win⟩
  · exact Linking.fixed (x := settings) (d := demand) (us := files) (m := match_) (b := binding) (opt := demand.request.options) (i := decoded.1) (ps := decoded.2.1)
      ⟨same_files,both_read,rfl,⟨⟨[],decoded.2.2,rfl,decodes⟩⟩,bound⟩

#print axioms owners_kept
#print axioms rows_numbered
#print axioms stage_met
#print axioms code_selected
#print axioms spots_found
#print axioms layout_found
#print axioms files_in_order
end
end StageExamples
