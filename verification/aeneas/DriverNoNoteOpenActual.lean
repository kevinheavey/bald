import Batteries.Tactic.OpenPrivate
import DriverHeaderTailActual
import DriverNoNoteOpenControls

/-! Exercise File.open on real PC headers for both strip choices, varying
the empty-section callback too. The property writer always fails. -/
namespace DriverNoNoteOpen.Controls
open DriverHeaderTail DriverDeliveredHeaders
open private DriverHeaderTail.Controls.totals DriverHeaderTail.Controls.absent
  DriverHeaderTail.Controls.settings from DriverHeaderTailActual
open LinkReference.Equivalence.DriverProductionHeaders
open Aeneas Aeneas.Std Result LoadStage DriverProductionExtent
open DriverHeaderRows.Controls (base)
open DriverAddressPass DriverAddressPass.Route
open scoped DriverStaticRows
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

private def retainBss : core.ops.function.Fn Bool LoadBody.Id Bool where
  FnMutInst := {FnOnceInst := {call_once := fun b _ => ok b}, call_mut := fun b _ => ok (b,b)}
  call b _ := ok b

theorem actual (b retainEmpty : Bool) (par : Par) :
    ¬ @NoteBytes.Grows Reject reject ∧
    ∃ (s : BaldStage.Sections) (addr : BaldStage.Addresses) (w : HeaderStage.Work)
        (n : Nat) (out : ByteArray),
      HeaderClaims.Ready DriverStaticRows.Bound (DriverHeaderTail.Controls.settings b) w s addr n ∧
      w.shnum.val = (if retainEmpty then 3 else 2) + (if b then 2 else 4) ∧
      Execution Reject DriverStaticRows.Bound par (DriverHeaderTail.Controls.settings b) s addr (LinkRoutes.zeros n) out ∧
      Readback addr out ∧ Opens addr out := by
  refine ⟨notGrows,?_⟩
  obtain ⟨_,_,serial,_⟩ := DriverPcHosts.serial
  let seed : BaldStage.Addresses := ⟨[],[],0,none,none,0,0,fun _ _ => 0,0⟩
  obtain ⟨ids,xs,ys,v,n,o,a,_,sz,drop,_⟩ :=
    serial.pc_coverage seed
  obtain ⟨after,scan,last,_,cut,pass⟩ := drop retainBss retainEmpty retainEmpty (fun _ _ => rfl)
  have retained : after.val = ids.val.take 2 ∨ after.val = ids.val := by
    rw [cut]; split <;> simp
  let initial := {base with image.file_data_end := a.file}
  let l := DriverHeaderRows.wire initial ys after.slice last a scan
  obtain ⟨store,copied,order⟩ := DriverHeaderRows.wired pass initial
  obtain ⟨_,_,_,_,_,_,kind,perm⟩ := DriverPcWritable.request
  obtain ⟨_,finish,le,rs,sites,alone,e⟩ := DriverHeaderRows.emitted pass kind perm store copied
    order rfl rfl rfl seed rfl
  let addr := DriverPcWritable.placedAt seed o ys a finish
  let s : BaldStage.Sections :=
    ⟨xs.val.map staged,fun f k => if f = 0 ∧ k = 3 then some ⟨1#u32,0#u64⟩ else none,
      [],fun _ => [],[],[],none,[]⟩
  let r := request l DriverHeaderTail.Controls.totals b
  have keep : addr.outputs.map (·.name) = xs.val.map (·.name) := by
    change (ys.val.map staged).map _ = _
    rw [List.map_map]
    exact names pass
  have outputs : (sections l).val = addr.outputs := by
    rw [sectionValues,show l.sections.outsecs.val = ys.val.map output from store.sections,List.map_map]
    rfl
  have copy_ : r.tail.outsecs.val = addr.outputs.map DriverHeaderShape.asHeader := by
    rw [← outputs]
    exact Slice.from_val _ _
  have hosts : DriverPcHosts.Actual.ordered.map DriverHeaderShape.fields = DriverHeaderShape.pcFields := by
    rw [DriverHeaderShape.pcSizes]; rfl
  have small : r.dataEnd.val ≤ 2^30 := pass.placed.file.trans (by decide)
  obtain ⟨z,run_,ex,dir,_⟩ := DriverHeaderShape.pc (r := r) pass.input.row hosts sites
    (retain (ys := ys) (before := ids.slice) (after := after.slice) sz retained pass.input.filter_)
    keep copy_ rfl rfl le small (fun _ => ⟨(by decide : 0 + 2 ≤ 2^24),
      (by decide : 0 ≤ 2),(by decide : 0 + [8].sum ≤ 2^30)⟩)
  let w := work l DriverHeaderTail.Controls.totals b z DriverHeaderTail.Controls.absent
  have mode : BaldStage.SameOptions (DriverHeaderTail.Controls.settings b) (job b) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have off := (DriverHeaderNote.handed (domain b) (hands b) mode).1
  have joined : Joined (DriverHeaderTail.Controls.settings b) s w z.size.val := by
    refine ⟨ex.shaped _ _ _,ex.fits.1,static l store.info,off,⟨?_,?_⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
    · intro f k y hit
      simp [s] at hit
      omega
    · intro _ h; rw [off] at h; contradiction
  have same : w.layout = LayoutFinished.writer l none := writer store.info store.interp
  have emitted : DriverHeaderRows.Emitted w.layout addr rs := by rw [same]; exact e
  have split : addr.finish ≤ w.base.val := by
    change finish ≤ z.tables.symtab_off.val
    rw [ex.base]
    exact le.trans (RunPacking.up_spec (by decide : 0 < 8) _).1
  have kept : (w.tail.order.val.map SectionRows.number).Sublist
      (after.slice.val.map LoadBody.number) := List.Sublist.refl _
  obtain ⟨ready,bounds⟩ := DriverHeaderRows.ready emitted alone pass.input kept (noNotes joined)
    split joined.shaped joined.rows.1 joined.mapped joined.known
  obtain ⟨_,_,_,v,_,_,_,_,exec,rb,op⟩ :=
    execute (sym := []) Reject par joined ready sites alone
      (old := LinkRoutes.zeros z.size.val) Array.size_replicate (by simp)
  refine ⟨s,addr,w,z.size.val,_,ready,?_,exec,rb,op⟩
  change z.count.val = _
  rw [dir.rows]
  change after.val.length + (if b then 2 else 4) = _
  have total : ids.val.length = 3 := by simpa using congrArg List.length sz
  rw [cut]
  split <;> simp [total]

#print axioms actual
end DriverNoNoteOpen.Controls
