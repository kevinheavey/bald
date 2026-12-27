import DriverPlacedWordLayout
import DriverPlacedWordInput

/-! End-to-end at the single-row boundary. The producer and writer use
the very same Section.new result. Layout correspondence, assignment
completion and the external-call adapters remain explicit. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
open BaldStage (Plan Addresses Target)
open DriverProductionApplyTables DriverProductionApplyValue
open DriverAppliedWord
namespace DriverPlacedWord

variable {σ ρ τ μ L : Type} [Foreign σ] [ForeignCalls σ] [bald_layout_assign_symbols.Foreign ρ]
    [bald_layout_assign_symbols.ForeignCalls ρ] [bald_layout_assign_values.Foreign τ]
    [bald_layout_assign_values.Calls τ] [bald_output_apply_merge.Foreign μ] [bald_output_apply_merge.Calls μ]
    {x : Site ρ} {c : GlobalValues.Context τ} {g : Plan} {a : Addresses} {t : Target}
    {d : LinkResolve.Defn} {slots : Slots.FileSymbolContext} {id : Std.U32}
    {o : Slots.bald_input_types.ObjectFile} {ids : Slice Slots.bald_input_types.GlobalId}
    {wide : Bool} {β : Type} [bald_output_content_validate.Foreign β] {site : CopySite β}
    {opts : SystemLink.Options} {rows : Slice (File σ)} {f : File σ}
    {layout : bald_output_apply_types.RelocationLayout (σ := σ)}
    {res : bald_resolve_types.Resolution (σ := σ)} {text : Host}

set_option maxHeartbeats 3000000 in
/-- The producer uses both serial placements. The external provider,
binding and table projections are still needed. Neither the section
bounds nor the result of value generation is supplied. -/
theorem production {α δ : Type} [SharedTypes.Foreign α] [bald_output_header_layout.Foreign δ]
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
    (world : World a x slots layout)
    {header : HeaderHandover.Layout (σ := δ)} {seed initial still protect}
    (frame : Frame header seed initial still protect s a text site) (projected : Projected us f x)
    (static : opts.static = true) (gnu : opts.lazy = false)
    (calls : Queries layout) (del : DeletionMap σ)
    (selected : rows.val[site.job.section.file.val]? = some f)
    (linked : CallsSite c x)
    (route : Routed us b c slots (UScalar.cast .Usize site.job.section.file) o ids)
    {h} (winner : b.of us site.job.section.file.val (2#u32).val = some h)
    (kind : h.def = .Section x.provider) (kept : swept slots id = false)
    (assignment : Assignment wide slots o (Copy.job site.job) f)
    (ref : Reference res f (Copy.job site.job) 2#u32 id ids)
    (look : Lookups L) (cache : L → bald_output_apply_merge.Cache (σ := μ) false) (l : L)
    (pack : bald_output_apply_types.OutputRange →
      bald_output_apply_merge.bald_output_apply_types.OutputRange (σ := μ))
    {mo ml} (views : Views slots o (Copy.job site.job) f res mo ml)
    (honest : MergeLookup.Honest (cache l) (mergeJob pack (Copy.job site.job)) mo ml) :
    ∃ S w u, Prepared S (snapshot opts del rows layout) (Copy.job site.job) f res bytes ∧
      Emitted a text site (viaCache look cache) l S w u ∧
      g.address (g.layout a t) d = some w.val ∧
      x.run = ok (.Ok w) ∧ S.resolution.values.val[id.val]? = some w ∧
      S.resolution.globals.val[id.val]?.map bald_resolve_types.Global.def =
        some (.Section ⟨x.id.file,x.id.sym⟩) ∧
      displacement S row w = 1 := by
  have loc := frame.location
  have pair := frame.table
  obtain ⟨input,second,sec,value⟩ := projected.source
  obtain ⟨host,out,off⟩ := loc.text.provider pair second sec value placed
  obtain ⟨S,w,u,ready,writes,address,generatedWord,live,defn,_,_,_,i,z,where_,there,word,_⟩ :=
    DriverAppliedWord.production (r := row) provider stands strong arranged numbered files distinct file
      placed alone mem part world host loc.text.window (loc.source pair input)
      static gnu calls del selected linked route winner kind kept assignment ref look cache l pack views honest
  rw [out] at where_
  simp only [ok.injEq,Option.some.injEq] at where_
  subst i
  have eq := Option.some.inj (there.symm.trans loc.text.found)
  subst z
  have emitted : Emitted a text site (viaCache look cache) l S w u :=
    ⟨loc,ready.job_eq,by rw [word,off,value,Nat.add_zero],writes⟩
  exact ⟨S,w,u,ready,emitted,address,generatedWord,live,defn,emitted.ends.2.2.2⟩

#print axioms production
end DriverPlacedWord
