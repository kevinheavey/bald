import DriverHeaderShapeLayout
import DriverHeaderShapeCalls
import DriverWritersLayout

/-! At the boundary of DriverDeliveredHeaders.delivered. The rooms,
image, writer ownership, note and program inputs are independent of
the four directory results. Use those results to fill both records. -/
open Aeneas Aeneas.Std Result
namespace DriverHeaderShape
open DriverProductionExtent LoadStage DriverWriters
open SystemLink.Stages (LayoutImage LayoutRoom Place)

variable {r : Request} {a : BaldStage.Addresses} {xs : Slice Step.Section} {ss : List Step.Section}

/-- Pass the order from DriverPcWritable.Pass.batch.row and the Sited
result of pc_coverage on the same permutation. The caller copies the
final output vector and enables section headers. Pass the projected
filter from SegmentNumbers.emptied, or the constant true filter when
keeping all hosts.
The size and split of the writer plan are outputs. -/
theorem pc {before : Slice LoadBody.Id} (row : LoadBody.Ordered xs before ss)
    (hosts : ss.map fields = pcFields)
    (sites : LayoutStage.Sited (xs.val.map staged) a)
    (retain : ∃ f : LoadBody.Id → Bool, r.tail.order.val = before.val.filter f ∧
      ∀ i ∈ before.val, f i = false →
        ∃ o, a.outputs[LoadBody.number i]? = some o ∧ o.size.val = 0)
    (keep : a.outputs.map (·.name) = xs.val.map (·.name))
    (copy : r.tail.outsecs.val = a.outputs.map asHeader)
    (arch : r.tail.arch = .X86_64) (plain : r.tail.emit_relocs.val = [])
    (loaded : a.finish ≤ r.dataEnd.val) (data : r.dataEnd.val ≤ 2^30)
    (gather : r.strip = false → r.locals + r.globals ≤ 2^24 ∧ r.localGlobals ≤ r.globals ∧
      r.localNames.sum + r.globalNames.sum ≤ 2^30) :
    ∃ z, run r = ok z ∧ Exact r z ∧ Directory r z ∧
      ∀ (notes : bald_output_notes.NoteLayout) (own : Slice NoteBytes.Own)
        (elf : HeaderStage.Layout) (rooms : Array LayoutRoom) (image : LayoutImage)
        (writer : LayoutRoom → Place → Group),
      let w := z.work r notes own elf
      let plan := Plan.mk rooms image writer z.tables.symtab_off.val z.size.val
      HeaderPlan.Shaped w plan.size ∧ plan.size ≤ Std.Usize.max ∧
      extent r = some plan.size ∧ plan.base = w.base.val ∧
      a.finish ≤ w.base.val ∧ w.base.val ≤ plan.size ∧
      0 < w.shnum.val ∧ w.shnum.val < 2^32 ∧ 0 < w.shoff.val ∧
      plan.size = w.shoff.val + 64 * w.shnum.val ∧
      (image.finish = a.finish → DriverExtent.Checked image rooms →
        DriverExtent.base image (extra r a z) = plan.base ∧
        DriverExtent.extent image (extra r a z) = some plan.size ∧
        DriverExtent.Bounds image rooms (extra r a z) plan.size ∧
        (image.files rooms = true → plan.Checked)) := by
  obtain ⟨_,finalRow,pcHosts⟩ := filtered row hosts sites retain
  obtain ⟨ready,order,bytes⟩ := layout finalRow pcHosts sites keep copy arch plain loaded data gather
  obtain ⟨z,call,info,extent_,_,mapped⟩ := measured ready
  refine ⟨z,call,info,directory ready plain order bytes call info.symbols info.strings info.names info.rows,?_⟩
  intro notes own elf rooms image writer
  have low : a.finish ≤ z.tables.symtab_off.val := by
    rw [info.base]
    exact loaded.trans (RunPacking.up_spec (by decide : 0 < 8) _).1
  have high : z.tables.symtab_off.val ≤ z.size.val := by
    rw [info.base]
    exact Nat.le_trans (by unfold Request.last; omega) info.split
  refine ⟨info.shaped notes own elf,mapped,extent_,rfl,low,high,info.count.1,info.count.2,
    info.positive,info.rows,?_⟩
  intro same checked
  obtain ⟨base,extentEq,range⟩ := bounds ready same checked info
  exact ⟨base,extentEq,range,fun files =>
    ⟨files,fun _ _ => checked.fits,checked.front,same.symm ▸ low,high⟩⟩

#print axioms pc
end DriverHeaderShape
