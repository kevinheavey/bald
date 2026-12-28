import DriverWriterSeparation
import DriverExtentExamples

/-! Load ends at 136 including a translated zero room. Three unloaded
bytes precede five bytes of alignment. Table payloads test geometry only. -/
namespace DriverWriters.Separation.Examples
open DriverExtent.Examples LinkRoutes

def plan : Plan := ⟨rooms,image 136,fun _ _ => .inputs,144,272⟩
def tail : Tail := ⟨zeros 48,⟨#[0,102,111,0]⟩,⟨#[0,46,97,98,0]⟩,zeros 64⟩
def inputs : Pieces := [(120,zeros 8),(127,⟨#[0x90]⟩),(136,zeros 3)]
def writers := jobs plan tail inputs [] [] [] (zeros 64) (zeros 56)

theorem witness : plan.Facts writers := by
  have files : plan.image.files plan.rooms = true := by
    apply Bool.and_eq_true_iff.mpr
    exact ⟨SystemLink.Stages.LayoutImage.pairs_apart (by decide),
      SystemLink.Stages.LayoutImage.pairs_apart (by decide)⟩
  refine facts (u := 3) valid files (by decide) (by decide) ?_ ?_ ?_ ?_ rfl rfl
  · intro q m
    simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl
    · exact .inl ⟨text,⟨0x400078,120,8⟩,List.mem_cons_self,rfl,rfl,by decide,by decide⟩
    · exact .inl ⟨text,⟨0x400078,120,8⟩,List.mem_cons_self,rfl,rfl,by decide,by decide⟩
    · exact .inr ⟨rfl,by decide,by decide⟩
  all_goals intro q m; contradiction

theorem apart : Apart [stores inputs,[],[],[],stores (tail.pieces 144),
    stores [(0,zeros 64),(64,zeros 56)]] := witness.apart

example : (∃ v, (144,v) ∈ writers .tables) ∧ ∃ v, (192,v) ∈ writers .tables :=
  tail.nonempty (base := 144) (by decide) (by decide)

private theorem tableLast : (271,0) ∈ writers .tables := by
  change (271,0) ∈ stores (tail.pieces 144)
  exact List.mem_flatMap.mpr ⟨(208,tail.sections),
    .tail _ (.tail _ (.tail _ List.mem_cons_self)),by decide⟩

private theorem headerLast : (119,0) ∈ writers .headers := by
  change (119,0) ∈ stores [(0,zeros 64),(64,zeros 56)]
  exact List.mem_flatMap.mpr ⟨(64,zeros 56),.tail _ List.mem_cons_self,by decide⟩

example : (271,0) ∈ writers .tables := tableLast
example : (119,0) ∈ writers .headers := headerLast
example : (120,0) ∈ writers .inputs := List.mem_cons_self

/-- Dropping the last byte loses a real store, even though it is zero. -/
theorem short : ¬ ({plan with size := 271} : Plan).Facts writers := by
  intro h
  have bad := h.fits .tables (271,0) tableLast
  exact (Nat.lt_irrefl 271) bad

/-- Moving symtab onto the final loaded text byte breaks Apart itself. -/
theorem collision : ¬ Apart [writers .inputs,stores (tail.pieces 127)] := by
  intro h
  obtain ⟨v,m⟩ := (tail.nonempty (base := 127) (by decide) (by decide)).1
  exact (List.pairwise_cons.mp h).1 _ List.mem_cons_self (127,0x90) (by decide) (127,v) m rfl

theorem headerCollision : ¬ Apart [stores (tail.pieces 119),writers .headers] := by
  intro h
  obtain ⟨v,m⟩ := (tail.nonempty (base := 119) (by decide) (by decide)).1
  exact (List.pairwise_cons.mp h).1 _ List.mem_cons_self (119,v) m (119,0) headerLast rfl

#print axioms apart
#print axioms short
#print axioms collision
#print axioms headerCollision
end DriverWriters.Separation.Examples
