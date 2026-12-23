import BaldStageOutput

/-! The writer of unwind records changes the image only through slices of its output sections, so it leaves the rest alone. -/
open bald_output_apply_types BaldStage
namespace FrameTouches
variable {σ : Type} [Foreign σ]

/-- A slice of a stored output section that belongs to stage 88: file positions from `lo` up to `hi`. -/
structure Within (s : Sections) (a : Addresses) (lo hi : Nat) : Prop where
  owned : ∃ k ∈ s.frames, ∃ o, a.outputs[k]? = some o ∧ o.sh_type.val ≠ 8 ∧ o.flags.val &&& 2 ≠ 0 ∧
    o.offset.val ≤ lo ∧ hi ≤ o.offset.val+o.size.val

/-- A write through a slice of the image changes nothing outside the slice. -/
def Through (lo hi : Nat) (old new : ByteArray) : Prop := Touches (fun i => lo ≤ i ∧ i < hi) old new

/-- Writes one after another, each through such a slice. -/
inductive Writes (s : Sections) (a : Addresses) : ByteArray → ByteArray → Prop
  | done (b) : Writes s a b b
  | next {lo hi old mid new} : Within s a lo hi → Through lo hi old mid → Writes s a mid new → Writes s a old new

/-- The slice that `write_eh_frame` cuts for the records: it checks that they fit into the output section. -/
theorem records_within {s : Sections} {a : Addresses} {k : Nat} {o : bald_layout_merge_types.OutputSection} (own : k ∈ s.frames)
    (at_ : a.outputs[k]? = some o) (stored : o.sh_type.val ≠ 8) (loaded : o.flags.val &&& 2 ≠ 0) (base size : Nat)
    (checked : base+size ≤ o.size.val) : Within s a (o.offset.val+base) (o.offset.val+base+size) :=
  ⟨k,own,o,at_,stored,loaded,by omega,by omega⟩

/-- **The field `touches` of `Unwound`.** -/
theorem touches {s : Sections} {a : Addresses} {old new : ByteArray} (writes : Writes s a old new) :
    Touches (fun i => frameZone s a i ∨ tail a i) old new := by
  induction writes with
  | done b => exact ⟨rfl,fun _ _ => rfl⟩
  | next within through _ rest =>
    refine ⟨rest.1.trans through.1,fun i out => (rest.2 i out).trans (through.2 i fun inside => out (.inl ?_))⟩
    obtain ⟨k,own,o,at_,stored,loaded,low,high⟩ := within.owned
    exact ⟨k,own,o,at_,stored,loaded,by omega,by omega⟩

#print axioms records_within
#print axioms touches
end FrameTouches
