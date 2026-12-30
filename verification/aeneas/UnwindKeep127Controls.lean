import UnwindKeep127Whole

/-! Change only the placement lookup of the local section symbol. Check the
translated decision in both directions and rule out a live FDE after the drop. -/
open Aeneas Aeneas.Std Result
open FrameRightsWitness (source function record)
open bald_eh_frame (Source)
namespace UnwindKeep127.Example

def dropped : Source (σ := FrameWitness.Modeled) :=
  { source with file_placements := .from [⟨0#u32,0#u64⟩,⟨bald_eh_frame.bald_layout_placement.DROPPED,0#u64⟩,
      ⟨bald_eh_frame.bald_layout_placement.EH_FRAME_SEC,0#u64⟩] (by scalar_tac) }

def decision (s : Source (σ := FrameWitness.Modeled)) :=
  bald_eh_frame_runs.live.keeps
    (FrameParsed.targets (FrameSource.input Source.Insts.Bald_eh_frame_collectWalkInputCieKey).bald_eh_frame_runsliveTargetsInst)
    s 1#u32 s.obj.first_global false

theorem decision_eq (s : Source (σ := FrameWitness.Modeled)) (obj : s.obj = FrameWitness.object) :
    decision s = ok (FrameLive.stays (FrameAny.here s fun _ => 1) (fun _ => none) (fun _ => false) s.obj.first_global.val false 1#u32) := by
  apply FrameLive.keeps_exact
  exact ⟨fun _ => FrameSource.owns (s := s) (home := fun _ => 1) (n := 1#u32) (by rw [obj]; exact FrameWitness.named),
    fun le => absurd le (by rw [obj]; decide)⟩

theorem decisions : decision source = ok true ∧ decision dropped = ok false := by
  rw [decision_eq source rfl,decision_eq dropped rfl]
  constructor <;> apply congrArg Result.ok <;> decide +kernel

theorem no_live (a b : Std.Usize) (o : Std.U32) (h : bald_eh_frame_collect.CachedCie) :
    ¬ FrameFile.Tells dropped.data FrameWitness.reads FrameWitness.gnu.pic
      (FrameLive.stays (FrameAny.here dropped fun _ => 1) (fun _ => none) (fun _ => false) dropped.obj.first_global.val false)
      (FrameAny.Is dropped) record (.fde a b o h true) := by
  intro t
  obtain ⟨_,_,_,_,_,eq,_,_,_,_,x,s,subject,sym,kept,_⟩ := t
  cases eq
  obtain rfl : {offset := 32, code := 2, symbol := 1, addend := 0} = x := by
    simpa [SystemLink.Frames.Record.subject,record] using subject
  obtain rfl : s = 1#u32 := UScalar.eq_of_val_eq sym
  have no := decisions.2
  rw [decision_eq dropped rfl,kept rfl] at no
  simp only [ok.injEq, Bool.true_eq_false] at no

theorem duplicate : SystemLink.Stages.separate [function,function] = false := by
  simp only [SystemLink.Stages.separate,List.mergeSort_pair]
  decide +kernel

private def half (off : Int) : SystemLink.Stages.Described :=
  { function with offset := off, size := 8 }

/-- Two adjacent functions in the same section. The writer gives them
opposite order to the input list. Moving the second back one byte fails. -/
theorem reversed :
    SystemLink.Stages.Disjoint [⟨0x1000,8,0x2018⟩,⟨0x1008,8,0x2030⟩] ∧
    SystemLink.Stages.separate [half 7,half 0] = false := by
  obtain ⟨f,_⟩ := FrameRightsWitness.opens
  have inside : Bounds (FrameRightsWitness.link f) [half 8,half 0] := by
    constructor
    · intro d m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl | rfl <;> change 0 ≤ (_ : Int) ∧ (_ : Int) ≤ (16 : Int) <;> decide
    · intro d m a h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl | rfl <;> exact (bounds f).low function List.mem_cons_self a h
    · intro d m e n ne
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m n
      rcases m with rfl | rfl <;> rcases n with rfl | rfl <;> exact absurd rfl ne
  have here (o : Int) : SystemLink.Stages.Listing.codeOf (FrameRightsWitness.link f) (half o) =
      some ((0x1000 : Int)+o).toNat := by
    unfold SystemLink.Stages.Listing.codeOf
    rw [show (half o).code = function.code by rfl,FrameWholeWitness.base_ f]
    rfl
  refine ⟨(separated (by simp only [SystemLink.Stages.separate,List.mergeSort_pair]; decide +kernel : SystemLink.Stages.separate [half 8,half 0] = true) inside
    ?_ (ss := [⟨0x1000,8,0x2018⟩,⟨0x1008,8,0x2030⟩]) ?_ (by decide)).1,by simp only [SystemLink.Stages.separate,List.mergeSort_pair]; decide +kernel⟩
  · intro d m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl <;> decide
  · intro d m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,here 8,rfl⟩
    · exact ⟨_,List.mem_cons_self,here 0,rfl⟩

/-- The loader has the section at 256 in the file and not at 257. -/
theorem shifted : ∃ f, SystemLink.Meaning.File.open FrameRightsWitness.bytes (some (0,0)) = .ok f ∧
    ¬ FrameFilled.Mapped (FrameRightsWitness.link f) 0x2000 257 52 0x2040 320 1 := by
  obtain ⟨f,opened,facts,_,own⟩ := FrameRightsWitness.opens
  refine ⟨f,opened,fun bad => ?_⟩
  have near := bad.near 0 52 (by decide)
  change f.view.offset f.bytes 0x2000 52 = some 257 at near
  have full : f.view.offset f.bytes 0x2000 84 = some 256 := by rw [own]; exact (FrameRightsWitness.starts facts).2
  have eq := (Relr.Mapping.mapRange_shrink full (show 52 ≤ 84 by decide)).symm.trans near
  cases eq

#print axioms decisions
#print axioms no_live
#print axioms duplicate
#print axioms reversed
#print axioms shifted
end UnwindKeep127.Example
