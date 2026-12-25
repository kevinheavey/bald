import FrameAttach
import OwnSeats

/-! **The rooms of the unwind tables.** `attach_eh_frame` with the functions of `OwnSeats`, which make the sections: `.eh_frame` has the size of the collected records,
and `.eh_frame_hdr` that of the table that Bald writes. -/
open Aeneas Aeneas.Std Result
open bald_layout_unwind bald_layout_unwind.bald_layout_script_types FrameAttach
namespace FrameRooms
open LayoutSeats (Makes Fresh text)

/-- The sections of the layout. Nothing is known of the symbols. -/
inductive World : Type
variable {ν : Type}
instance : Foreign World := ⟨bald_layout_dyn.bald_layout_script_types.OutSecs,Bool⟩
instance : Calls World where
  function0 _ x := ok x
  function1 := bald_layout_dyn.bald_layout_script_types.own_sections.frames
  function2 := bald_layout_dyn.bald_layout_script_types.own_sections.frame_index
  function3 asked := ok asked

/-- What the layout has for the unwind records `eh`: no section, one for the records, or another one for the search table as well. -/
def Has (before after : bald_layout_dyn.bald_layout_script_types.OutSecs) (eh : EhFrames) (ids : Option Std.U32 × Option Std.U32) : Prop :=
  (ids = (none,none) ∧ after = before ∧ eh.size = 0#u64) ∨
  ∃ (i : Std.U32) (align : Std.U64), align.val ≠ 0 ∧
    ((ids = (some i,none) ∧ Makes before after [(.frames,text ".eh_frame",eh.size.val,align.val)] [i]) ∨
      ∃ (j : Std.U32) (n : Std.U64), ids = (some i,some j) ∧ table_size eh = ok n ∧
        Makes before after [(.frames,text ".eh_frame",eh.size.val,align.val),(.frameIndex,text ".eh_frame_hdr",n.val,4)] [i,j])

theorem rooms {before : bald_layout_dyn.bald_layout_script_types.OutSecs} (mode : before.append_descriptions = false) (names : PayloadSections.Names before)
    (room : before.secs.val.length + 1 < 2^32) (fresh : Fresh before (text ".eh_frame")) {eh : EhFrames} {hdr lld names_ : Bool} {count : Option Std.Usize}
    (bytes : eh.input_type ≠ bald_layout_dyn.bald_elf_types.SHT_NOBITS) {r} (run : attach_eh_frame (σ := World) before eh hdr lld names_ count = ok r) : Has before r.2.1 r.2.2 r.1 := by
  refine ends_eq (P := fun r : (Option Std.U32 × Option Std.U32) × _ × EhFrames => Has before r.2.1 r.2.2 r.1) ?_ run
  unfold attach_eh_frame
  refine ends_bind fun e settled => ends_pair fun eh' empty is => ?_
  have same : eh' = e := by
    refine ends_eq (P := fun r : EhFrames × Bool => r.1 = e) ?_ is
    walk <;> rfl
  subst same
  have kept : eh'.input_type = eh.input_type := by
    refine ends_eq (P := fun r : EhFrames => r.input_type = eh.input_type) ?_ settled
    unfold settle
    split
    · exact ends_ok rfl
    · walk <;> rfl
  -- The section of the search table, after that of the records.
  have beside : ∀ {after : bald_layout_dyn.bald_layout_script_types.OutSecs} {i : Std.U32} {align n : Std.U64}, DynTables.Open before after 1 → align.val ≠ 0 →
      Makes before after [(.frames,text ".eh_frame",eh'.size.val,align.val)] [i] → table_size eh' = ok n →
      Ends (fun r : (Option Std.U32 × Option Std.U32) × _ × EhFrames => Has before r.2.1 r.2.2 r.1) (do
        let (table, outsecs3) ← own_sections.frame_index (σ := World) after n
        ok ((some i,some table),outsecs3,eh')) := fun o pos one size => ends_pair fun j last index => ends_ok <|
    .inr ⟨_,_,pos,.inr ⟨j,_,rfl,size,one.append (OwnSeats.index o.mode o.names (by have := o.few; omega) _ _ index)⟩⟩
  refine ends_if (fun zero => ends_if (fun _ => ?_) fun _ => ends_ok (.inl ⟨rfl,rfl,zero⟩)) fun _ => ?_
  all_goals
    refine ends_bind fun kind typed => ends_bind fun power _ => ends_bind fun own o_ => ends_bind fun least few => ends_bind fun align larger => ends_pair fun ⟨i,named⟩ mid made => ?_
    have bytes' : kind ≠ bald_layout_dyn.bald_elf_types.SHT_NOBITS := by
      split at typed <;> cases same typed
      · unfold bald_elf_types.SHT_PROGBITS bald_layout_dyn.bald_elf_types.SHT_NOBITS; decide
      · rw [kept]; exact bytes
    have pos : align.val ≠ 0 := by
      have least_ : least.val ≠ 0 := by
        cases own with
        | none => cases same few; decide
        | some p =>
          have few : attach_eh_frame.closure.Insts.CoreOpsFunctionFnOnceTupleShared4BoxPlanU64.call_once () p = ok least := few
          unfold attach_eh_frame.closure.Insts.CoreOpsFunctionFnOnceTupleShared4BoxPlanU64.call_once at few
          split at few <;> cases same few <;> decide
      cases same larger
      simp; omega
    obtain ⟨-,opened,one⟩ := OwnSeats.frames mode names (by omega) fresh kind bytes' eh'.size align pos _ made
    refine ends_pair fun after more passed => ?_
    obtain rfl : after = mid := by
      refine ends_eq (P := fun r : bald_layout_dyn.bald_layout_script_types.OutSecs × Bool => r.1 = mid) ?_ passed
      walk <;> rfl
    have alone : Has before after eh' (some i,none) := .inr ⟨i,align,pos,.inl ⟨rfl,one⟩⟩
    repeat' first
      | exact ends_ok alone
      | exact ends_bind fun _ size => beside opened pos one size
      | (refine ends_if (fun _ => ?_) fun _ => ?_)
      | (refine ends_bind fun _ _ => ?_)

#print axioms rooms
end FrameRooms
