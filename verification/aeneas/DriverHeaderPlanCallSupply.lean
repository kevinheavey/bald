import DriverHeaderPlanCall
import DriverHeaderTailSupply

/-! The measured caller fills the same writer plan that the translated
directory and active header claims use. One existential binds the
coverage finish, and one binds the result of the sizing calls. -/
namespace DriverHeaderPlanCall
open DriverHeaderTail
open Aeneas Aeneas.Std Result LoadStage DriverProductionExtent
open HeaderHandover (Layout)
open DriverAddressPass DriverAddressPass.Route
open DriverPcWritable (Pass placedAt stackPair)
open LinkReference.Equivalence.DriverPositiveExample
open DriverRoutePages (Copies)
open bald_layout_assign_addresses (AddressInputs)
open SystemLink.Stages (LayoutRoom LayoutImage Place)
open DriverWriters (Group Plan)
open scoped DriverStaticRows
set_option maxRecDepth 8000
set_option maxHeartbeats 2400000

variable {δ μ : Type} [bald_output_header_layout.Foreign δ] [bald_output_apply_types.Foreign μ]
    {l : Layout (σ := δ)} {g : GlobalsOf δ} {strip : Bool}
    {x : BaldStage.Program μ} {s : BaldStage.Sections}
    {xs ys : Slice Step.Section} {scan : Scans}
    {a : bald_layout_default_addresses.Addresses} {protect : Bool}
    {last : Slice FinishPages.Segment} {n : Std.Usize}
    {i : AddressInputs (σ := Unit)} {v : alloc.vec.Vec Seg.Segment}
    {after : Slice LoadBody.Id} {o : bald_layout_default_addresses.Options}

theorem joined (ν : Type) [bald_output_notes.Foreign ν]
    (pass : Pass PC.program i xs ys DriverPcHosts.Actual.ordered after v n o a scan last)
    (store : Stores l xs ys none stackPair scan a.relro protect)
    (copied : Copies l last n i.headers_apart stackPair)
    (order : l.sections.order.val = after.val)
    (cut : after.val = i.order.val.take 2 ∨ after.val = i.order.val)
    (data : a.file.val ≤ l.image.file_data_end.val) (source : Source strip x s l g)
    (outputs : s.outputs = xs.val.map staged)
    (spare : l.image.spare_program_headers.val = 0)
    (fixed : l.image.pie = false) (machine : l.target.output_machine.val = 62)
    (m : Measured) (obs : strip = false → Observed l g m)
    (seed : BaldStage.Addresses) (entry : seed.entry = l.image.entry_addr.val) :
    let r := request l g strip
    let q := caller l strip m
    (strip = false → q = r) ∧ DriverHeaderFormation.safe q ∧
    bald_output_header_layout.of l = ok (HeaderSections.passed l none) ∧
    ∃ finish ≤ a.file.val, ∃ z,
      let addr := placedAt seed o ys a finish
      LayoutStage.Sited s.outputs addr ∧ LayoutStage.Alone addr ∧
      DriverHeaderFormation.form q = ok (z,z.plan.shoff,z.size) ∧
      run r = ok z ∧ Exact r z ∧ DriverHeaderShape.Directory r z ∧
      x.settings.finish.strip = (if r.strip then .all else .nothing) ∧
      x.settings.finish.buildId = none ∧
      ∀ (p : Payload δ) (rooms : Array LayoutRoom) (image : LayoutImage)
        (writer : LayoutRoom → Place → Group),
      let w := work l g strip z p
      let plan := Plan.mk rooms image writer z.tables.symtab_off.val z.size.val
      addr.finish ≤ plan.base ∧ plan.base ≤ plan.size ∧ plan.size ≤ Std.Usize.max ∧
      HeaderClaims.Ready DriverStaticRows.Bound x.settings w s addr plan.size ∧
      HeaderImage.Within w plan.size ∧ Joined x.settings s w plan.size ∧
      Agreement w.tail ∧ extent r = some plan.size ∧ plan.base = w.base.val ∧
      plan.size = w.shoff.val + 64 * w.shnum.val ∧
      (image.finish = addr.finish → DriverExtent.Checked image rooms →
        image.files rooms = true → plan.Checked) := by
  obtain ⟨of_,finish,le,z,sites,alone,run_,exact_,dir,flag,id,all⟩ :=
    DriverHeaderTail.supply ν pass store copied order cut data source outputs spare fixed machine seed entry
  have placed := sites
  rw [outputs] at placed
  have h := inputs pass store order cut data source outputs le placed
  obtain ⟨guarded,y,formed,called,low,fit⟩ := DriverHeaderPlanCall.measured h obs
  have eq : y = z := Result.ok_injective (called.symm.trans run_)
  subst y
  have high : z.tables.symtab_off.val ≤ z.size.val := by
    rw [exact_.base]
    exact Nat.le_trans (by unfold Request.last; omega) exact_.split
  refine ⟨fun no => same (obs no) strip,guarded,of_,finish,le,z,sites,alone,
    formed,run_,exact_,dir,flag,id,?_⟩
  intro p rooms image writer
  exact ⟨low,high,fit,all p rooms image writer⟩

#print axioms joined
end DriverHeaderPlanCall
