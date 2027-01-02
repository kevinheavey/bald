import DriverHeaderTailPass
import DriverHeaderRowsBase

/-! A nonvacuity check at Ready itself. The ordinary serial vector,
assigned locations, filtered order, segment and program header vectors
are produced by the PC path. Choose the unrelated entry, global totals
and one physical placement for this test. This is not an object reader. -/
namespace DriverHeaderTail.Controls
open Aeneas Aeneas.Std Result LoadStage DriverProductionExtent
open DriverHeaderRows.Controls (base)
open DriverAddressPass DriverAddressPass.Route
open scoped DriverStaticRows
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

private def totals : GlobalsOf Unit := ⟨fun _ =>
  let sym : bald_output_header_layout.bald_elf_abi.Sym := ⟨0#u32,16#u8,0#u8,1#u16,0#u64,0#u64⟩
  ⟨[[(sym,.from [102#u8,111#u8,111#u8] (by scalar_tac)),
     (sym,.from [98#u8,97#u8,114#u8] (by scalar_tac))]],0,Nat.zero_le _⟩,fun _ => []⟩
private def absent : Payload Unit := ⟨fun _ => Slice.new _,fun _ => 0#usize⟩

private def settings (b : Bool) : BaldStage.Settings :=
  let j := job b
  ⟨j.options.start.bytes,j.options.forced.map (·.bytes),
    j.options.definitions.map (fun a => (a.name.bytes,a.value)),j.gc,j.frameHeader,j.finish,args b⟩

theorem actual (b : Bool) :
    ∃ (l : HeaderHandover.Layout (σ := Unit)) (s : BaldStage.Sections) (addr : BaldStage.Addresses) (z : Sized),
      let w := work l totals b z absent
      run (request l totals b) = ok z ∧ LayoutStage.Sited s.outputs addr ∧
      LayoutStage.Alone addr ∧ HeaderClaims.Ready DriverStaticRows.Bound (settings b) w s addr z.size.val ∧
      HeaderImage.Within w z.size.val ∧ Agreement w.tail ∧
      w.layout.phnum.val = 4 ∧ w.shnum.val = (if b then 4 else 6) ∧
      ∃ rows, @bald_output_section_headers.headers DriverStaticRows.Direct DriverStaticRows.direct
        w.tail w.plan w.tables = ok (.Ok rows) ∧ SectionRows.Table w.tail w.plan rows.val := by
  obtain ⟨_,_,serial,_⟩ := DriverPcHosts.serial
  let seed : BaldStage.Addresses := ⟨[],[],0,none,none,0,0,fun _ _ => 0,0⟩
  obtain ⟨ids,xs,ys,v,n,o,a,_,sz,_,⟨after,scan,last,_,cut,len,pass⟩,_⟩ :=
    serial.pc_coverage seed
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
  let r := request l totals b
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
    (retain (ys := ys) (before := ids.slice) (after := after.slice) sz (.inl cut) pass.input.filter_)
    keep copy_ rfl rfl le small (fun _ => ⟨(by decide : 0 + 2 ≤ 2^24),
      (by decide : 0 ≤ 2),(by decide : 0 + [8].sum ≤ 2^30)⟩)
  let w := work l totals b z absent
  have mode : BaldStage.SameOptions (settings b) (job b) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have off := (DriverHeaderNote.handed (domain b) (hands b) mode).1
  have joined : Joined (settings b) s w z.size.val := by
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
  refine ⟨l,s,addr,z,run_,sites,alone,ready,bounds,joined.calls,emitted.count,?_,joined.rows.2⟩
  change z.count.val = _
  rw [dir.rows]
  change after.val.length + (if b then 2 else 4) = _
  rw [len]
  cases b <;> rfl

#print axioms actual
end DriverHeaderTail.Controls
