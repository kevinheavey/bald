import DriverAppliedWordWorld

/-! End-to-end at the single-row boundary. The producer and writer use
the very same Section.new result. Layout correspondence, assignment
completion and the external-call adapters remain explicit. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
open BaldStage (Plan Addresses Target)
open DriverProductionApplyTables DriverProductionApplyValue
namespace DriverAppliedWord

variable {σ ρ τ μ L : Type} [Foreign σ] [ForeignCalls σ] [bald_layout_assign_symbols.Foreign ρ]
    [bald_layout_assign_symbols.ForeignCalls ρ] [bald_layout_assign_values.Foreign τ]
    [bald_layout_assign_values.Calls τ] [bald_output_apply_merge.Foreign μ] [bald_output_apply_merge.Calls μ]
    {x : Site ρ} {c : GlobalValues.Context τ} {g : Plan} {a : Addresses} {t : Target}
    {d : LinkResolve.Defn} {slots : Slots.FileSymbolContext} {n id : Std.U32}
    {o : Slots.bald_input_types.ObjectFile} {ids : Slice Slots.bald_input_types.GlobalId}
    {wide : Bool} {β : Type} [bald_output_content_validate.Foreign β] {site : CopySite β}
    {opts : SystemLink.Options} {rows : Slice (File σ)} {f : File σ}
    {layout : bald_output_apply_types.RelocationLayout (σ := σ)} {lo hi : Nat}
    {res : bald_resolve_types.Resolution (σ := σ)} {r : bald_elf_abi.Rela} {src : Slice Std.U8}

set_option maxHeartbeats 3000000 in
/-- A whole, allocated GNU copy job with one ordinary global PC32.
The number committed by the row is the displacement from the placed
field to the resolved definition plus the ELF addend. Written.readback
carries that exact field through any compatible publication trace. -/
theorem production {α : Type} [SharedTypes.Foreign α]
    {us : List (BaldStage.Parsed α)} {b : BaldStage.Binding α} {m : BaldStage.Match}
    {demand : BaldStage.Demand} {sizes : List Nat} {s : BaldStage.Sections}
    (provider : Provider us x) (stands : BaldStage.StandsFor us m x.provider d)
    (strong : d.binding = 1)
    (arranged : BaldStage.Arranged demand sizes s m b t g)
    (numbered : BaldStage.Numbered s m b t.job.source.input)
    (files : (m.slots ++ m.note.toList).Nodup) (distinct : ((g.layout a t).map LinkPlan.Base.id).Nodup)
    (file : x.id.file.val < m.slots.length)
    (placed : s.placements x.id.file.val x.sec.val = some (SymbolStage.row x.p))
    (alone : ∀ e ∈ g.entries, e.owner ≠ d.sectionId ∧ e.id ≠ d.sectionId)
    {q : LinkObjects.Part} (mem : q ∈ g.parts t) (part : q.block.id = d.sectionId)
    (world : World a x slots layout) (host : Hosted x s a lo hi)
    (window : Window lo hi r.r_addend.val) (source : Source site s a lo hi us f src r n)
    (static : opts.static = true) (gnu : opts.lazy = false)
    (calls : Queries layout) (del : DeletionMap σ)
    (selected : rows.val[site.job.section.file.val]? = some f)
    (linked : CallsSite c x)
    (route : Routed us b c slots (UScalar.cast .Usize site.job.section.file) o ids)
    {h} (winner : b.of us site.job.section.file.val n.val = some h)
    (kind : h.def = .Section x.provider) (kept : swept slots id = false)
    (assignment : Assignment wide slots o (Copy.job site.job) f)
    (ref : Reference res f (Copy.job site.job) n id ids)
    (look : Lookups L) (cache : L → bald_output_apply_merge.Cache (σ := μ) false) (l : L)
    (pack : bald_output_apply_types.OutputRange →
      bald_output_apply_merge.bald_output_apply_types.OutputRange (σ := μ))
    {mo ml} (views : Views slots o (Copy.job site.job) f res mo ml)
    (honest : MergeLookup.Honest (cache l) (mergeJob pack (Copy.job site.job)) mo ml) :
    ∃ S w u, Prepared S (snapshot opts del rows layout) (Copy.job site.job) f res src ∧
      Written (viaCache look cache) l S r n w src u ∧
      g.address (g.layout a t) d = some w.val ∧
      x.run = ok (.Ok w) ∧ S.resolution.values.val[id.val]? = some w ∧
      S.resolution.globals.val[id.val]?.map bald_resolve_types.Global.def =
        some (.Section ⟨x.id.file,x.id.sym⟩) ∧
      Bounds site.job site.out src r lo hi ∧
      S.job.output.start.val = site.output.offset.val + site.off.val ∧
      S.job.addr.val = site.output.addr.val + site.off.val ∧
      ∃ i z, x.p.out_sec.output_section = ok (some i) ∧ a.outputs[i.val]? = some z ∧
        w.val = z.addr.val + x.p.offset.val + x.sym.st_value.val ∧
        displacement S r w = DriverFieldTransfer.delta
          (z.addr.val + x.p.offset.val + x.sym.st_value.val) r.r_addend.val
          (site.output.addr.val + site.off.val + r.r_offset.val) := by
  obtain ⟨sh,read,mask,_⟩ := source.header
  obtain ⟨S,ready⟩ := prepare (j := Copy.job site.job) static gnu calls del selected read mask res src
  have useSlot := views.useSlot ref
  have run := assignment.install ready.toInitialized
  obtain ⟨gs,enabled,_⟩ := views.mergeRes
  have on : ml.resolution ≠ none := by rw [enabled]; simp
  have outputs := world.output host window
  obtain ⟨w,address,plain⟩ := DriverProductionApplyValue.production provider stands strong
    arranged numbered files distinct file placed alone mem part outputs linked
    (S := S) (by rw [ready.job_eq]; exact route) (h := h) (by rw [ready.job_eq]; exact winner)
    kind kept (by rw [ready.job_eq]; exact useSlot) run look cache l honest
    (views.mergeFirst.trans views.first) on
  obtain ⟨reg,own⟩ := provider.regular stands strong
  obtain ⟨i,y,out,found,refAddr⟩ := SymbolStage.address_of_spots arranged numbered files distinct
    file x.sec.hBounds placed own alone mem part
  rw [SymbolStage.row_output] at out
  obtain ⟨z,there,low,high,room⟩ := host i out y found
  have word := Option.some.inj (address.symm.trans (refAddr z.addr.val ⟨z,there,rfl⟩))
  rw [reg.value] at word
  change w.val = z.addr.val + x.p.offset.val + x.sym.st_value.val at word
  obtain ⟨bounds,addr,start⟩ := source.bounds
  have reach := bounds.reach (site := site) ready.job_eq window (w := w) (by omega)
  obtain ⟨u,writes⟩ := write ready.toSettled plain ready.base_eq
    (decode r n source.code source.index) bounds.inside bounds.alloc reach
  have jaddr : S.job.addr.val = site.output.addr.val + site.off.val := by rw [ready.job_eq]; exact addr
  obtain ⟨target,ord⟩ := ofSpots reg arranged numbered files distinct file placed own alone mem part outputs
  have rowsMade := route.generation useSlot (h := h) (by rw [Apply.number]; exact winner) kind kept
  obtain ⟨v,_,refV,_,live⟩ := generated reg linked ord target rowsMade
  have eq : v = w := UScalar.eq_of_val_eq (Option.some.inj (refV.symm.trans address))
  subst v
  obtain ⟨v,computed,refV,_⟩ := target
  have eq : v = w := UScalar.eq_of_val_eq (Option.some.inj (refV.symm.trans address))
  subst v
  refine ⟨S,w,u,ready,writes,address,computed,?_,?_,bounds,by rw [ready.job_eq]; exact start,
    jaddr,i,z,out,there,word,?_⟩
  · rw [ready.resolver,views.values]
    simpa [LinkReference.Slots.index] using live.address
  · rw [ready.resolver]
    obtain ⟨g,entry,defn⟩ := rowsMade.global
    exact views.globals id.val ⟨x.id.file,x.id.sym⟩ (by rw [entry,Option.map_some,defn])
  · rw [displacement,word,jaddr]

#print axioms production
end DriverAppliedWord
