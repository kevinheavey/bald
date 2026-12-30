import SectionSortExample
import OrderNotes

/-! The sort and the moves of notes for the sections of `SampleSections`. -/
open Aeneas Aeneas.Std Result bald_layout_builtin_order
open bald_layout_builtin_step (relro.in_relro_for relro.has_lazy_header)
set_option maxRecDepth 100000
namespace NoteOrderExample
open NameTests Sample LoadStage SectionSortExample OrderNotes
open OrderStage (sorted)
open bald_layout_merge_types (OutputSectionId)

def secs' : Slice OrderNotes.Placed := .from ((ranked.map sorted).map moved) (by simp [ranked]; scalar_tac)

/-- The ranks that a script gives to its input sections: none. -/
def noted : core.ops.function.FnOnce Unit Unit (alloc.vec.Vec Std.Usize) := ⟨fun _ _ => ok (alloc.vec.Vec.new Std.Usize)⟩

theorem example_arranged (shared : Bool) : ∃ mid out, sort (σ := World) false secs order none 62#u16 = ok mid ∧ bald_layout_gnu_notes.place noted secs' mid shared () = ok out ∧
    out.val.Perm order.val ∧ RankFits.Placed secs out.val ∧ Behind secs out.val ∧ Phases.Phased (SortLevels.Live secs) (SortLevels.Fits secs) 20 out.val ∧
    Convex (Code secs) out.val ∧ SectionOrder.Final secs out.val := by
  obtain ⟨T,-,tests⟩ := RelroTests.tests false
  have kinds : ∀ s ∈ ranked, (s.sh_type = 7#u32 → s.flags &&& 1#u64 = 0#u64 ∧ s.flags &&& 4#u64 = 0#u64) := by decide +kernel
  have plain_ : ∀ s ∈ ranked, NameTests.bytes s.name ≠ Relr.Dynamic.Merge.str ".rodata" := fun s m => by
    obtain ⟨t,mt,r,rfl⟩ := base s m
    obtain ⟨a,b,c,d,e⟩ := names
    exact each (P := fun t => NameTests.bytes t.name ≠ _) (by rw [a]; decide) (by rw [b]; decide) (by rw [c]; decide) (by rw [d]; decide) (by rw [e]; decide) t mt
  have calm (i : OutputSectionId) (mv : NotePlaces.moves secs' i = true) (s : OrderStage.Sorted) (f : secs.val[i.val]? = some s) : s.flags &&& 1#u64 = 0#u64 ∧ s.flags &&& 4#u64 = 0#u64 := by
    obtain ⟨u,h,-,ty⟩ := NotePlaces.moves_noted mv
    have f' : (ranked.map sorted)[i.val]? = some s := f
    have h : ((ranked.map sorted).map moved)[i.val]? = some u := h
    rw [List.getElem?_map,f'] at h
    obtain ⟨t,rfl,g⟩ := all kinds f
    exact g (by cases h; exact ty)
  obtain ⟨mid,out,run,go,perm,final,pairs,behind,phased,convex⟩ := OrderNotes.arranged total (rules := rules) rfl tests secs secs' rfl order ready ordinary_
    (fun i _ mv s f => (calm i mv s f).1) (each_ (P := fun s => SectionKeys.memory s → NameTests.bytes s.name = _ → _) fun s m _ no => absurd no (plain_ s m))
    (each_ fun s m => (fine s m).2.2.2.2.2.2) (fun i _ mv s f => (calm i mv s f).2) noted () ⟨_,rfl⟩ shared
  exact ⟨mid,out,run,go,perm,pairs,behind,phased,convex,final⟩

/-- RELRO starts behind all that it doesn't protect, in the order that this gives. -/
theorem example_ahead : ∃ (out : List OutputSectionId) (ss : List Step.Section) (b : Option Std.Usize) (T : Step.Section → bald_layout_builtin_step.plain.Traits),
    out.map (fun i => secs.val[i.val]?) = ss.map (fun s => some (sorted s)) ∧ ss.length = 5 ∧ RelroPlace.Ahead {rules with bss := b} T ss ss := by
  obtain ⟨T,-,tests⟩ := RelroTests.tests false
  obtain ⟨-,out,-,-,perm,pairs,-,-,-,-⟩ := example_arranged false
  obtain ⟨ss,row,inside⟩ := listed perm
  have len : out.val.length = 5 := perm.length_eq
  let outsecs : Slice Step.Section := .from ranked (by simp [ranked]; scalar_tac)
  let numbers : Slice LoadBody.Id := .from out.val (by rw [len]; scalar_tac)
  obtain ⟨b,run,-⟩ := PaddedBss.found outsecs 8#u64
  have small : ∀ s ∈ ranked, s.flags.val.testBit 10 = true → bytes s.name ≠ Relr.Dynamic.Merge.str ".bss" := fun s m => by
    obtain ⟨t,mt,r,rfl⟩ := base s m
    obtain ⟨a,b,c,d,e⟩ := names
    exact each (P := fun t => t.flags.val.testBit 10 = true → bytes t.name ≠ _) (fun _ => by rw [a]; decide) (fun _ => by rw [b]; decide) (fun _ => by rw [c]; decide)
      (fun _ => by rw [d]; decide) (fun h => absurd h (by decide)) t mt
  refine ⟨out.val,ss,b,T,row,by simpa [len] using (congrArg List.length row).symm,OrderNotes.ahead (rules := {rules with bss := b}) rfl tests secs out.val ordinary_ pairs row (one inside)
    (numbers := numbers) (fun i s s' f f' _ => by cases f.symm.trans f'; rfl) (outsecs := outsecs) (word := 8#u64) ?_ run
    fun s m h => Bool.eq_false_iff.mpr fun no => small s (inside s m) no h⟩
  · have num : numbers.val = out.val := Slice.from_val _ _
    have nodup : out.val.Nodup := perm.nodup_iff.mpr (by decide)
    refine ⟨?_,List.Nodup.map (fun a b h => UScalar.eq_of_val_eq h) (num ▸ nodup)⟩
    have back : ∀ s t : Step.Section, sorted s = sorted t → s = t := fun s t h => by cases s; cases t; simpa [sorted] using h
    refine List.map_injective_iff.mpr (Option.map_injective (fun s t h => back s t h)) ?_
    rw [List.map_map,List.map_map,num]
    refine Eq.trans ?_ row
    refine List.map_congr_left fun i _ => ?_
    exact (List.getElem?_map ..).symm

/-- With an explicit text address too, the sections keep an order that can be used. -/
theorem example_property : ∃ (mid : alloc.vec.Vec OutputSectionId) (out : _), bald_layout_gnu_notes.move_property_after_text secs' mid.slice = ok out ∧ out.val.Perm order.val ∧ NotePlaces.Final secs' out.val := by
  obtain ⟨-,mid,-,-,perm,-,-,-,-,final⟩ := example_arranged false
  obtain ⟨out,run,perm',final'⟩ := NotePlaces.property_exact secs' mid.slice (fun i m => by
    obtain ⟨s,f,-⟩ := ready i (perm.subset m)
    have := (List.getElem?_eq_some_iff.mp f).1
    have same : secs'.val.length = secs.val.length := rfl
    rw [same]; exact this) ((final_iff rfl _).mp final)
  exact ⟨mid,out,run,perm'.trans perm,final'⟩

#print axioms example_arranged
#print axioms example_ahead
#print axioms example_property
end NoteOrderExample
