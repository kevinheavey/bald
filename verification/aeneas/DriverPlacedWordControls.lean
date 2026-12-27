import DriverPlacedWord
import DriverPlacedWordLive
import DriverPcPlacedControls

/-! The projected row and a complete one-job trace on the actual
returned layout. No resolver or full image success is asserted here. -/
open Aeneas Aeneas.Std Result
open DriverAppliedWord DriverProductionApplyTables
open DriverProductionApplyTables.Controls (Model maps)
open DriverAppliedWord.Controls (look cache res layout)
open LinkRoutes DriverJobJoin DriverProductionPublish DriverSharedDispatch
namespace DriverPlacedWord.Controls

attribute [-instance] FieldsExample.instForeignCallsUnit_fieldsExample FieldsExample.instForeignUnit_fieldsExample
attribute [local instance] DriverProductionApplyTables.Controls.instForeignModel
  DriverProductionApplyTables.Controls.instForeignCallsModel
local instance : bald_output_header_layout.Foreign Unit := by constructor <;> intros <;> exact Unit
local instance : bald_output_content_validate.Foreign Model := by constructor <;> exact Unit
local instance : bald_output_apply_merge.Foreign Model := by constructor <;> exact Unit
local instance : bald_layout_assign_symbols.Foreign Model := by constructor <;> exact Unit
local instance : bald_layout_assign_symbols.ForeignCalls Model := by
  constructor <;> (intros; exact fail .panic)
local instance : SharedTypes.Foreign Model := SharedTypes.units Model

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

def empty : BaldStage.Sections := ⟨[],fun _ _ => none,[],fun _ => [],[],[],none,[]⟩

def buffer (a : BaldStage.Addresses) : ByteArray := ⟨Array.replicate a.finish 0⟩

theorem live :
    ∃ s a t, ∃ (job : CopySite Model), ∃ S w u ts log out,
      let one : Content := ⟨input t u,[]⟩
      Frame DriverPcPlaced.Controls.blank (DefaultStage.alone [] 4096 0) empty false true s a t job ∧
      Source job s a t.addr.val (t.addr.val + t.size.val) [Live.parsed]
        (Live.file t.addr w) bytes row 2#u32 ∧
      (Live.provider t).run = ok (.Ok w) ∧
      Prepared S (snapshot {} maps (Live.files t.addr w) layout) (Copy.job job.job)
        (Live.file t.addr w) res bytes ∧
      Emitted a t job (DriverProductionApplyValue.viaCache look cache) () S w u ∧
      DriverAppliedJobs.applyJobs (queue one [] [] []) (buffer a) ts = some (log,out) ∧
      published (stages one [] [] []) (buffer a) = .ok out.data.toList ∧
      [3,4,5,6].map (fun k => Relr.Elf.bytes out (t.offset.val+k)) = [1,0,0,0] ∧
      288 ≤ S.job.output.start.val ∧
      ∃ limit : Copy.Buffer, limit.len.val = t.offset.val + 7 ∧
        ∀ j, bald_output_content_validate.placed_job key 0#u64 8#u64 job.output limit ≠ ok (.Ok j) := by
  obtain ⟨s,a,t,job,frame⟩ := gnu DriverPcPlaced.Controls.blank (DefaultStage.alone [] 4096 0)
    empty false true DriverAppliedWord.Controls.site.output
  obtain ⟨S,w,u,run,made,emitted⟩ := Live.emit frame.location
  obtain ⟨ts,log,out,exec,done,read⟩ := emitted.schedule (buffer a) (by simp [buffer,ByteArray.size])
  have src := frame.location.source frame.table (Live.projected t w).source.1
  have end_ := frame.location.text.file
  have small := frame.location.text.small
  have size := frame.location.text.size
  let limit : Std.Usize := ⟨BitVec.ofNat _ (t.offset.val + 7)⟩
  have len : limit.val = t.offset.val + 7 := by
    change (BitVec.ofNat UScalarTy.Usize.numBits (t.offset.val+7)).toNat = _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by scalar_tac)]
  refine ⟨s,a,t,job,S,w,u,ts,log,out,frame,src,run,made,emitted,exec,done,read,?_,⟨limit⟩,len,?_⟩
  · rw [emitted.ends.2.1,← frame.headers.1]
    exact frame.headers.2
  · intro j
    apply short
    change limit.val < job.output.offset.val + 8
    rw [len,frame.location.start]
    omega

#print axioms live
end DriverPlacedWord.Controls
