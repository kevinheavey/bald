import GcMark
import PartialLoop

/-! The sections that the names in a link's options keep. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure
open bald_input_types (InputSectionId)
open bald_gc_unwind.roots
open PartialLoop
namespace NamedRoots

theorem extended {v : alloc.vec.Vec InputSectionId} {s : Slice InputSectionId} :
    Gives (alloc.vec.Vec.extend_from_slice bald_input_types.InputSectionId.Insts.CoreCloneClone v s) fun w => w.val = v.val ++ s.val := by
  intro w ran
  by_cases room : v.val.length + s.val.length ≤ Std.Usize.max
  · obtain ⟨w',ran',is⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec bald_input_types.InputSectionId.Insts.CoreCloneClone v s (fun _ _ => rfl) room)
    rw [ran] at ran'
    exact ok_injective ran' ▸ is
  · unfold alloc.vec.Vec.extend_from_slice at ran
    rw [dite_eq_right room] at ran
    simp at ran

variable {N : Type}

/-- What the link answers for one word: a section that defines the symbol, and what a marker of this word selects. -/
structure Answers (link : Named N) (named : N) (defined : List Std.U8 → Option InputSectionId) (selected : List Std.U8 → List InputSectionId) : Prop where
  defined : ∀ word o, link.defined named word = ok o → o = defined word.val
  selected : ∀ word s, link.selected named word = ok s → s.val = selected word.val

/-- The roots of one word. -/
def rootsOf (defined : List Std.U8 → Option InputSectionId) (selected : List Std.U8 → List InputSectionId) (word : List Std.U8) : List InputSectionId :=
  (defined word).toList ++ selected word

private theorem one {link : Named N} {named : N} {defined selected} (answers : Answers link named defined selected) (word : Slice Std.U8)
    (roots : alloc.vec.Vec InputSectionId) : Gives (named_root link word named roots) fun w => w.val = roots.val ++ rootsOf defined selected word.val := by
  unfold named_root
  refine .step fun o found => .step fun w one => .step fun s marked => fun w' ran => ?_
  rw [extended w' ran,answers.selected _ _ marked]
  obtain rfl := answers.defined _ _ found
  cases h : defined word.val with
  | none => rw [h] at one; simp [rootsOf,h,← ok_injective one]
  | some x => rw [h] at one; simp [rootsOf,h,pushed w one]

/-- The names add their roots in order, and nothing else. -/
theorem names_exact {link : Named N} {named : N} {defined selected} (answers : Answers link named defined selected)
    (names : Slice (Slice Std.U8)) (roots : alloc.vec.Vec InputSectionId) :
    Gives (named_roots link names named roots) fun w => w.val = roots.val ++ names.val.flatMap fun n => rootsOf defined selected n.val := by
  unfold named_roots named_roots_loop
  refine .step fun it fresh => ?_
  obtain rfl : (⟨names,0⟩ : core.slice.iter.Iter _) = it := ok_injective fresh
  refine .loops (fun x => x.1.slice = names ∧ x.2.val = roots.val ++ (names.val.take x.1.i).flatMap fun n => rootsOf defined selected n.val)
    (fun x here => ?_) ⟨rfl,by simp⟩
  obtain ⟨it,w⟩ := x
  obtain ⟨same,so_far⟩ := here
  dsimp only at same so_far
  unfold named_roots_loop.body
  refine .step fun r next => ?_
  obtain ⟨o,it1⟩ := r
  obtain ⟨keeps,ends,goes⟩ := next_element _ next
  dsimp only at keeps ends goes
  cases o with
  | none =>
    refine .ret ?_
    have := (ends rfl).1
    rw [same] at this
    simpa [List.take_of_length_le this] using so_far
  | some n =>
    obtain ⟨there,on⟩ := goes n rfl
    rw [same] at there
    refine .step fun w1 more => .ret ⟨keeps.trans same,?_⟩
    dsimp only
    rw [one answers n w w1 more,so_far,on,List.take_add_one,there,List.flatMap_append]
    simp

#print axioms names_exact
end NamedRoots
