import DriverPlacedCommitPublish

/-! A GNU static link from the provider and section data through the
destination lookup. The callee projection is required only at the actual
Section.new result and actual return from row. No schedule, successful
open, read result, or expected field position is an input. -/
open LinkReference.Equivalence.DriverPositiveExample
open DriverPlacedWord
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
open BaldStage (Plan Addresses Target)
open DriverProductionApplyTables DriverProductionApplyValue
open DriverAppliedWord
namespace DriverPlacedCommit

variable {σ ρ τ μ L : Type} [Foreign σ] [ForeignCalls σ] [bald_layout_assign_symbols.Foreign ρ]
    [bald_layout_assign_symbols.ForeignCalls ρ] [bald_layout_assign_values.Foreign τ]
    [bald_layout_assign_values.Calls τ] [bald_output_apply_merge.Foreign μ] [bald_output_apply_merge.Calls μ]
    {x : Site ρ} {c : GlobalValues.Context τ} {g : Plan} {a : Addresses} {t : Target}
    {d : LinkResolve.Defn} {slots : Slots.FileSymbolContext} {id : Std.U32}
    {o : Slots.bald_input_types.ObjectFile} {ids : Slice Slots.bald_input_types.GlobalId}
    {wide : Bool} {β : Type} [bald_output_content_validate.Foreign β] {site : CopySite β}
    {rows : Slice (File σ)} {f : File σ}
    {layout : bald_output_apply_types.RelocationLayout (σ := σ)}
    {res : bald_resolve_types.Resolution (σ := σ)} {text : Host}


set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem options : PC.program.options.static = true ∧ PC.program.options.lazy = false :=
  ⟨by kernel_rfl,by kernel_rfl⟩

/-- Agreement of the reached assignment table with serial placement.
This condition does not prescribe the row, host, offset, or symbol value. -/
def ResolverRow (ctx : GlobalValues.Context τ) (s : BaldStage.Sections) (file sec : Std.U32) : Prop :=
  ∀ table, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
    (Slice bald_layout_assign_values.bald_layout_placement.Placement))
    ctx.layout.sections.placements (UScalar.cast .Usize file) = ok table →
    (table.val[sec.val]?).map (fun p => (⟨p.out_sec,p.offset⟩ :
      SharedTypes.bald_layout_placement.Placement)) = s.placements file.val sec.val

theorem assigned {s : BaldStage.Sections} (same : ResolverRow c s x.id.file x.sec)
    (linked : CallsSite c x) :
    s.placements x.id.file.val x.sec.val = some (SymbolStage.row x.p) := by
  obtain ⟨_,_,table,_,_,_,_,_,_,_,_,_,_,idx,entry,_⟩ := linked.read
  rw [← same table idx,entry]; rfl

theorem production {α δ : Type} [SharedTypes.Foreign α] [bald_output_header_layout.Foreign δ]
    {i : BaldStage.Inner} {driver : LinkRoutes.Calls (i.types α)} {prog : BaldStage.Program α}
    {m : BaldStage.Match}
    {demand : BaldStage.Demand} {sizes : List Nat} {s : BaldStage.Sections}
    (provider : Provider prog.files x) (stands : BaldStage.StandsFor prog.files m x.provider d)
    (strong : d.binding = 1)
    (arranged : BaldStage.Arranged demand sizes s m prog.binding t g)
    (numbered : BaldStage.Numbered s m prog.binding t.job.source.input)
    (files : (m.slots ++ m.note.toList).Nodup) (distinct : ((g.layout a t).map LinkPlan.Base.id).Nodup)
    (file : x.id.file.val < m.slots.length)
    (providerRow : ResolverRow c s x.id.file x.sec)
    (alone : ∀ e ∈ g.entries, e.owner ≠ d.sectionId ∧ e.id ≠ d.sectionId)
    {q : LinkObjects.Part} (mem : q ∈ g.parts t) (part : q.block.id = d.sectionId)
    (world : World a x slots layout)
    {header : HeaderHandover.Layout (σ := δ)} {seed initial still protect}
    (frame : Frame header seed initial still protect s a text site) (projected : Projected prog.files f x)
    (calls : Queries layout) (del : DeletionMap σ)
    (selected : rows.val[site.job.section.file.val]? = some f)
    (linked : CallsSite c x)
    (route : Routed prog.files prog.binding c slots (UScalar.cast .Usize site.job.section.file) o ids)
    {h} (winner : prog.binding.of prog.files site.job.section.file.val (2#u32).val = some h)
    (kind : h.def = .Section x.provider) (kept : swept slots id = false)
    (assignment : Assignment wide slots o (Copy.job site.job) f)
    (ref : Reference res f (Copy.job site.job) 2#u32 id ids)
    (look : Lookups L) (cache : L → bald_output_apply_merge.Cache (σ := μ) false) (l : L)
    (pack : bald_output_apply_types.OutputRange →
      bald_output_apply_merge.bald_output_apply_types.OutputRange (σ := μ))
    {mo ml} (views : Views slots o (Copy.job site.job) f res mo ml)
    (honest : MergeLookup.Honest (cache l) (mergeJob pack (Copy.job site.job)) mo ml)
    {ν η : Type} [bald_output_notes.Foreign ν] [bald_output_section_headers.Foreign η]
    {par : DriverDeliveredHeaders.Par} {work : HeaderStage.Work} {n : Nat}
    {sym rest : LinkRoutes.Stores}
    (grows : NoteBytes.Grows ν) (ready : HeaderClaims.Ready η prog.settings work s a n)
    (none_ : s.note = none) (empty : s.metadata = [])
    (symbols : ∀ y ∈ sym, work.base.val ≤ y.1 ∧ y.1 < n)
    (other : Remaining a text rest)
    (dispatch : ∀ S u,
      Prepared S (snapshot PC.program.options del rows layout) (Copy.job site.job) f res bytes →
      row.Section.row false false S.layout.report_errors.isSome (viaCache look cache) S l false
        bytes DriverPlacedWord.row = ok (.Ok false,l,false,u) →
      CallsAt (i := i) ν η par work sym driver prog s a n text u rest)
    {strip : Bool} (picked : Selected (i := i) strip driver prog s a) (lookup : BaldStage.Lookup)
    {fs : DriverProductionOutcome.Publish.Disk} {working : String}
    (different : "out" ≠ working) (fresh : fs "out" = none)
    (count : Std.U64) (renameOk : Bool) :
    ∃ S w u, Prepared S (snapshot PC.program.options del rows layout) (Copy.job site.job) f res bytes ∧
      Emitted a text site (viaCache look cache) l S w u ∧
      g.address (g.layout a t) d = some w.val ∧
      x.run = ok (.Ok w) ∧ S.resolution.values.val[id.val]? = some w ∧
      S.resolution.globals.val[id.val]?.map bald_resolve_types.Global.def =
        some (.Section ⟨x.id.file,x.id.sym⟩) ∧
      displacement S DriverPlacedWord.row w = 1 ∧
      Published (i := i) driver prog s a n text w u rest fs working count renameOk
        (BaldStage.driven (i := i) (σ := α) (DriverProductionOutcome.route
          (i := DriverCommittedField.between i α) driver BaldStage.Settings.finish)
            lookup |>.link PC.files (args strip)) := by
  have placed := assigned providerRow linked
  obtain ⟨S,w,u,built,emitted,address,value,slot,global,delta⟩ :=
    DriverPlacedWord.production provider stands strong arranged numbered files distinct file
      placed alone mem part world frame projected options.1 options.2 calls del selected linked
      route winner kind kept assignment ref look cache l pack views honest
  exact ⟨S,w,u,built,emitted,address,value,slot,global,delta,
    publish frame emitted other grows ready none_ empty symbols
      (dispatch S u built emitted.written.rowRun) picked lookup different fresh count renameOk⟩

#print axioms assigned
#print axioms options
#print axioms production
end DriverPlacedCommit
