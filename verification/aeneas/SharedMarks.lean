import ConditionalEdges
import GcExpand

/-! The shipped atomic marks give the answers that `Marking` and `Asks` ask for, in a memory that holds exactly the marks
so far. That the memory then keeps a new mark is what an atomic operation does; the translation does not show it. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure bald_gc_unwind
open ChaseWaiting (Id Marking Grew)
open LiveMark (place Valid Views)
open GcExpand (leads Ready Known fresh)
namespace SharedMarks

/-- The places of the marked sections. -/
def places (live : bald_gc_state.Live) (s : Set Id) : Set Nat := place live '' s

theorem place_exact (live : bald_gc_state.Live) (s : Set Id) (t : Id) (apart : ∀ a ∈ s, place live a = place live t → a = t) :
    place live t ∈ places live s ↔ t ∈ s :=
  ⟨fun ⟨a,ha,eq⟩ => apart a ha eq ▸ ha,fun h => ⟨t,h,rfl⟩⟩

variable {σ : Type} [Foreign σ]

theorem answers_live (a : Activation (σ := σ)) (s : Set Id) (t : Id) (valid : Valid a.live t) (apart : ∀ b ∈ s, place a.live b = place a.live t → b = t)
    (v : Views a.live (places a.live s) (places a.live s)) :
    ∃ b, Activation.Insts.Bald_gc_unwindMarks.live a t = ok b ∧ (b = true ↔ t ∈ s) := by
  obtain ⟨b,run,is⟩ := LiveMark.get_sees a.live t valid _ _ v
  exact ⟨b,run,is.trans (place_exact a.live s t apart)⟩

theorem answers_mark (a : Activation (σ := σ)) (s : Set Id) (source t : Id) (kt : Known a.live t) (ks : Known a.live source)
    (apart : ∀ b ∈ s, place a.live b = place a.live t → b = t) (v : Views a.live (places a.live s) (places a.live s)) :
    ∃ b, Activation.Insts.Bald_gc_unwindMarks.mark a source t = ok (b,a) ∧ (b = true ↔ t ∉ s) := by
  obtain ⟨b,run,is⟩ := GcExpand.mark_from_wins a.live t source kt.valid ks.valid kt.tracks ks.tracks _ _ v subset_rfl
  refine ⟨b,?_,is.trans (not_congr (place_exact a.live s t apart))⟩
  simp [Activation.Insts.Bald_gc_unwindMarks.mark,run]

open Classical in
/-- On a stored section, `expand` lists the targets of its ordinary edges that are not marked. If two edges have one target, the
second finds the mark of the first, so in a real run it is there once. -/
theorem answers_expand [Calls σ] (a : Activation (σ := σ)) (s : Set Id) (t : Id) (ready : Ready a.graph.stored a.live t)
    (stored : (a.graph.stored.files.val[t.file.val]'ready.listed.file).borrows (UScalar.cast .Usize t.section) = ok false)
    (apart : ∀ u ∈ leads a.graph.stored t, ∀ b ∈ s, place a.live b = place a.live u → b = u) (v : Views a.live (places a.live s) (places a.live s))
    (w : alloc.vec.Vec Id) (room : w.val.length + (leads a.graph.stored t).length ≤ Std.Usize.max) :
    ∃ w', Activation.Insts.Bald_gc_unwindMarks.expand a t w = ok (a,w') ∧
      ∀ n, n ∈ w'.val ↔ n ∈ w.val ∨ n ∈ leads a.graph.stored t ∧ n ∉ s := by
  obtain ⟨w',run,is⟩ := GcExpand.expand_exact a.graph.stored a.live t ready.listed ready.known ready.leads _ _ v subset_rfl w room
  obtain ⟨_,atFile,rfl⟩ := Straight.result (Slice.index_usize_spec a.graph.stored.files
    (UScalar.cast .Usize t.file) (by simpa using ready.listed.file))
  have step : MarkGraph.expand a.graph a.live t w = ok w' := by
    unfold MarkGraph.expand
    simp only [bald_input_types.InputSectionId.impl.file,bald_input_types.InputSectionId.impl.section,
      bald_input_types.SectionId.index,bald_input_types.FileId.index,bind_ok,atFile]
    simp only [show (UScalar.cast .Usize t.file : Std.Usize).val = t.file.val by simp,stored,bind_ok,Bool.false_eq_true,ite_false,run]
  refine ⟨w',by simp [Activation.Insts.Bald_gc_unwindMarks.expand,step],fun n => ?_⟩
  simp only [is,List.mem_append,fresh,List.mem_filter,decide_eq_true_eq]
  refine or_congr_right (and_congr_right fun h => not_congr (place_exact a.live s n (apart n h)))

open Classical in
/-- The same answers from marks that are a set: a memory without other threads. -/
noncomputable def memory (edges : Id → List Id) : Marks (Set Id) where
  live := fun m a => ok (decide (a ∈ m))
  mark := fun m _ b => ok (decide (b ∉ m),insert b m)
  expand := fun m a w => if room : (w.val ++ (edges a).filter fun t => decide (t ∉ m)).length ≤ Std.Usize.max
    then ok (m ∪ {n | n ∈ edges a},.from _ room) else fail .panic

/-- So the assumptions about the marks hold for such a memory. -/
theorem memory_exact (edges : Id → List Id) : Marking (memory edges) id (fun a b => b ∈ edges a) ∧ ChaseSteps.Asks (memory edges) id := by
  refine ⟨⟨fun m a b new m' run => ?_,fun m a w m' w' run => ?_⟩,fun m a b run => ?_⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective run)
    simp
  · unfold memory at run
    dsimp only at run
    split at run
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective run)
      refine ⟨⟨Set.subset_union_left,fun n h => by simp [h],fun n h => ?_,fun n h => ?_⟩,fun n h => .inr h⟩
      · simp only [alloc.vec.Vec.from_val,List.mem_append,List.mem_filter,decide_eq_true_eq] at h
        exact h.imp_right fun h => ⟨.inr h.1,h.2⟩
      · by_cases old : n ∈ m
        · exact .inl old
        · have edge : n ∈ edges a := h.resolve_left old
          exact .inr ⟨edge,by simp [edge,old]⟩
    · simp at run
  · rw [← ok_injective run]; simp

#print axioms answers_live
#print axioms answers_mark
#print axioms answers_expand
#print axioms memory_exact
end SharedMarks
