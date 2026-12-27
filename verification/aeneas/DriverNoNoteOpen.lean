import DriverNoNoteOpenScheduled
import DriverHeaderTailSupply
import BaldDriver

/-! The ordinary pair, on the exact stage tuple. Only the contents,
table and front fields of DriverCommittedField.Static are consumed.
Records is applied at the prefix of these same scheduler jobs. -/
namespace DriverNoNoteOpen
open DriverHeaderTail DriverDeliveredHeaders DriverProductionPublish
open LinkReference.Equivalence.DriverProductionHeaders
open BaldStage (bytesOf)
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

/-- The output join can use either strip setting. The layout pass
chooses the coverage finish, the extent chooses the writer plan and
the scheduler fixes the file opened below. -/
theorem supply (ν : Type) [bald_output_notes.Foreign ν]
    (pass : Pass PC.program i xs ys DriverPcHosts.Actual.ordered after v n o a scan last)
    (store : Stores l xs ys none stackPair scan a.relro protect)
    (copied : Copies l last n i.headers_apart stackPair)
    (order : l.sections.order.val = after.val)
    (cut : after.val = i.order.val.take 2 ∨ after.val = i.order.val)
    (data : a.file.val ≤ l.image.file_data_end.val) (source : Source strip x s l g)
    (outputs : s.outputs = xs.val.map staged)
    (spare : l.image.spare_program_headers.val = 0)
    (fixed : l.image.pie = false) (machine : l.target.output_machine.val = 62)
    (seed : BaldStage.Addresses) (entry : seed.entry = l.image.entry_addr.val) :
    let r := request l g strip
    bald_output_header_layout.of l = ok (HeaderSections.passed l none) ∧
    ∃ finish ≤ a.file.val, ∃ z,
      let addr := placedAt seed o ys a finish
      LayoutStage.Sited s.outputs addr ∧ LayoutStage.Alone addr ∧
      run r = ok z ∧ Exact r z ∧ DriverHeaderShape.Directory r z ∧
      x.settings.finish.strip = (if r.strip then .all else .nothing) ∧
      x.settings.finish.buildId = none ∧
      ∀ (p : Payload δ) (rooms : Array LayoutRoom) (image : LayoutImage)
        (writer : LayoutRoom → Place → Group),
      let w := work l g strip z p
      let plan := Plan.mk rooms image writer z.tables.symtab_off.val z.size.val
      HeaderClaims.Ready DriverStaticRows.Bound x.settings w s addr plan.size ∧
      HeaderImage.Within w plan.size ∧ Joined x.settings s w plan.size ∧ Agreement w.tail ∧
      extent r = some plan.size ∧ plan.base = w.base.val ∧
      ∀ {j : BaldStage.Inner} (c : LinkRoutes.Calls (j.types μ))
        (par : Par) (one : LinkRoutes.Content) (frames tables headers sym : LinkRoutes.Stores),
      let old := LinkRoutes.write (LinkRoutes.write (LinkRoutes.zeros plan.size) one.inputs) frames
      c.contents x.settings x.files x.binding s addr = some one →
      c.tables x.settings x.files x.binding s addr = some tables →
      c.headers x.settings x.files x.binding s addr = some headers →
      (∀ y ∈ sym, w.base.val ≤ y.1) →
      (∀ u, bytesOf u = old → ∀ ns ts hs,
        Projected ν DriverStaticRows.Bound par w u sym ns ts hs →
        (c.contents x.settings x.files x.binding s addr).map LinkRoutes.Content.notes = some ns ∧
        c.tables x.settings x.files x.binding s addr = some ts ∧
        c.headers x.settings x.files x.binding s addr = some hs) →
      plan.Facts (DriverWriters.groups one [] frames tables headers) →
      ∀ {ticks es b}, DriverAppliedJobs.applyJobs (queue one frames tables headers)
        (LinkRoutes.zeros plan.size) ticks = some (es,b) →
      one.notes = [] ∧ DriverJobJoin.history 1 es = [none] ∧
      DriverJobJoin.history 0 es = one.inputs.map some ++ [none] ∧
      LinkRoutes.Stage.headers c (x.inner (i := j)) s addr old = some b ∧
      (∃ u v, bytesOf u = old ∧ bytesOf v = b ∧
        @Projected ν DriverStaticRows.Direct _ DriverStaticRows.direct par w u sym [] tables headers ∧
        @HeaderStage.Made ν DriverStaticRows.Direct _ DriverStaticRows.direct par w u v ∧
        HeaderStage.Made ν DriverStaticRows.Bound par w u v) ∧
      Execution ν DriverStaticRows.Bound par x.settings s addr old b ∧ Readback addr b ∧ Opens addr b := by
  obtain ⟨of_,finish,le,z,sites,alone,run_,exact_,dir,flag,off,all⟩ :=
    DriverHeaderTail.supply ν pass store copied order cut data source outputs spare fixed machine seed entry
  refine ⟨of_,finish,le,z,sites,alone,run_,exact_,dir,flag,off,?_⟩
  intro p rooms image fn
  obtain ⟨ready,within_,joined,agree,size,base,_⟩ := all p rooms image fn
  refine ⟨ready,within_,joined,agree,size,base,?_⟩
  intro j c par one frames tables headers sym
  dsimp only
  intro contents symbols front later recorded facts ticks es b exec
  exact scheduled (c := c) (z := x.inner (i := j)) (l := (s,placedAt seed o ys a finish))
    (par := par) (sym := sym) (ν := ν) contents symbols front joined ready sites alone
    later recorded facts exec

#print axioms supply
end DriverNoNoteOpen
