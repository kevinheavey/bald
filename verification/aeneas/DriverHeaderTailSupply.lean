import DriverHeaderTailPass

/-! DriverHeaderRows.supply factors through emitted and ready. Open
that composition here so that its very same coverage finish is used
to prove the extent inequalities, rather than selecting another one. -/
namespace DriverHeaderTail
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

/-- At DriverDeliveredHeaders.delivered, specialize the stage pair to
(s, placedAt seed o ys a finish), the writer plan to the one below and
the section functions to Bound. Joined.projected transfers the store
observation to the direct translation on that very same Work. -/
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
      HeaderImage.Within w plan.size ∧ Joined x.settings s w plan.size ∧
      Agreement w.tail ∧ extent r = some plan.size ∧ plan.base = w.base.val ∧
      plan.size = w.shoff.val + 64 * w.shnum.val ∧
      (image.finish = addr.finish → DriverExtent.Checked image rooms →
        image.files rooms = true → plan.Checked) := by
  obtain ⟨_,_,_,_,_,_,kind,perm⟩ := DriverPcWritable.request
  obtain ⟨of_,finish,le,rs,sites,alone,e⟩ := DriverHeaderRows.emitted pass kind perm
    store copied order spare fixed machine seed entry
  have h := inputs pass store order cut data source outputs le sites
  obtain ⟨z,run_,exact_,dir,flag,all⟩ := pc ν h
  refine ⟨of_,finish,le,z,h.sites,alone,run_,exact_,dir,flag,
    (DriverHeaderNote.handed (domain strip) (hands strip) source.same).1,?_⟩
  intro p rooms image fn
  let w := work l g strip z p
  obtain ⟨joined,agree,_,same,_,ids,_,_,size,base,split,_,length,checked⟩ := all p rooms image fn
  have emitted : DriverHeaderRows.Emitted w.layout (placedAt seed o ys a finish) rs :=
    same.symm ▸ e
  have kept : (w.tail.order.val.map SectionRows.number).Sublist (after.val.map LoadBody.number) := by
    rw [show w.tail.order.val = after.val from ids.trans order]
    exact List.Sublist.refl _
  obtain ⟨ready,within_⟩ := DriverHeaderRows.ready emitted alone pass.input kept
    (noNotes joined) split joined.shaped joined.rows.1 joined.mapped joined.known
  exact ⟨ready,within_,joined,agree,size,base,length,checked⟩

#print axioms supply
end DriverHeaderTail
