import DriverHeaderNotesBoth
import DriverHeaderTailSupply

namespace DriverHeaderNotesBoth
open Aeneas Aeneas.Std Result LoadStage DriverProductionExtent DriverHeaderTail
open HeaderHandover (Layout)
open DriverAddressPass DriverAddressPass.Route
open DriverPcWritable (Pass placedAt stackPair)
open LinkReference LinkReference.Equivalence DriverPositiveExample
open DriverRoutePages (Copies)
open bald_layout_assign_addresses (AddressInputs)
open SystemLink.Stages (LayoutRoom LayoutImage Place)
open DriverWriters (Group Plan)
open Control_bald_output_content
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

/-- Retain the finish, extent and job supplied for this command. Only
the payload converters disappear. No equality of stripped and unstripped
plans, or execution of an earlier output job, is required. -/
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
    HandsFor .gnu PC.files (args strip) (job strip) ∧
    DriverNoteCopy.Control.path fn_project data_fn_project = some DriverNoteCopy.Control.operands ∧
    DriverNoteCopy.Control.Handoff ∧
    bald_output_header_layout.of l = ok (HeaderSections.passed l none) ∧
    ∃ finish ≤ a.file.val, ∃ z,
      let addr := placedAt seed o ys a finish
      LayoutStage.Sited s.outputs addr ∧ LayoutStage.Alone addr ∧
      run r = ok z ∧ Exact r z ∧ DriverHeaderShape.Directory r z ∧
      x.settings.finish.strip = (if strip then .all else .nothing) ∧
      x.settings.finish.buildId = none ∧ x.settings.finish.package = none ∧
      ∀ (p : Payload δ) (rooms : Array LayoutRoom) (image : LayoutImage)
        (writer : LayoutRoom → Place → Group),
      let w := work l g strip z p
      let plan := Plan.mk rooms image writer z.tables.symtab_off.val z.size.val
      HeaderClaims.Ready DriverStaticRows.Bound x.settings w s addr plan.size ∧
      HeaderImage.Within w plan.size ∧ Joined x.settings s w plan.size ∧
      Agreement w.tail ∧ extent r = some plan.size ∧ plan.base = w.base.val ∧
      plan.size = w.shoff.val + 64 * w.shnum.val ∧
      (image.finish = addr.finish → DriverExtent.Checked image rooms →
        image.files rooms = true → plan.Checked) ∧
      Consumes l w ∧ (∀ q, work l g strip z q = w) ∧
      ∀ property size (out : DriverNoteCopy.Image),
        DriverNoteCopy.fromLayout l property size source.src.arch = some (ok w.notes) ∧
        z.work r w.notes l.sections.linker_contents.deref (elf l) = w ∧
        bald_output_notes.write_notes (σ := ν) out w.notes w.own = ok out := by
  obtain ⟨front,finish,le,z,sites,alone,call,exact_,dir,flag,off,all⟩ :=
    DriverHeaderTail.supply ν pass store copied order cut data source outputs spare fixed machine seed entry
  have opts := DriverHeaderNote.handed (domain strip) (hands strip) source.same
  refine ⟨hands strip,DriverNoteCopy.Control.projection,DriverNoteCopy.Control.handoff,front,
    finish,le,z,sites,alone,call,exact_,dir,flag,off,opts.2,?_⟩
  intro p rooms image writer
  obtain ⟨ready,within_,joined,agree,measure,base,length,checked⟩ := all p rooms image writer
  have linked := consumes source.src.arch joined
  refine ⟨ready,within_,joined,agree,measure,base,length,checked,linked,?_,?_⟩
  · intro q
    unfold work
    rw [← (independent (l := l) (p := p) joined.ordinary joined.id q).2]
  · intro f len out
    exact (DriverHeaderNotesBoth.align ν source z p f len out).2.2.2

#print axioms supply
end DriverHeaderNotesBoth
