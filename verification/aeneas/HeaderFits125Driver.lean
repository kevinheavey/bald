import HeaderFits125Sections
import DynDriverExample

/-! Supply the two dynamic names from configure_dynamic_sections. The driver
may renumber sections. The interpreter may come from inputs, so check its
allocation separately. DynDriver.named already proves it for .dynamic. -/
open Aeneas Aeneas.Std Result
namespace HeaderFits125
open bald_layout_dyn bald_layout_dyn.bald_layout_dyn_sections AllPaths
open bald_layout_script_types (OutSecs)
open HeaderHandover

variable {δ : Type} [bald_output_header_layout.Foreign δ]

/-- The unextracted moves preserve names and SHF_ALLOC across the renumbering.
Only entries kept by the partial map need to survive. -/
def Transport (out : OutSecs) (x : Layout (σ := δ)) (move : Std.U32 → Option Std.U32) : Prop :=
  ∀ i j, move i = some j → ∀ s, out.secs.val[i.val]? = some s →
    ∃ t, (rows x)[j.val]? = some t ∧ t.label = NameBytes.bytes s.name ∧
      t.flags.testBit 1 = s.flags.val.testBit 1

section
variable {σ : Type} [Foreign σ] [Calls σ]

theorem driver {metadata : bald_layout_types.DynamicMetadata} {a : OutSecs} {resolution : bald_resolve_types.Resolution}
    {got : bald_got_types.GotTable} {iplt : bald_iplt_table.IpltTable} {plan : DynamicSectionPlan}
    {opts : bald_layout_dyn_options.DynamicOutputOptions} (usual : DynDriver.Usual metadata a got iplt plan opts) :
    Every (configure_dynamic_sections metadata a resolution got iplt plan opts) fun out => ∀ info n, out.1 = .Ok (info,n) →
      ∀ (x : Layout (σ := δ)) (move : Std.U32 → Option Std.U32), Transport out.2.1 x move →
      x.dynamic.info.map (fun i => (i.layout.dynamic_sec : Std.U32)) = move info.layout.dynamic_sec →
      x.synthetic.interp_phdr = info.layout.interp_phdr.bind move →
      (∀ i, info.layout.interp_phdr = some i → (out.2.1.secs.val[i.val]?).any (·.flags.val.testBit 1)) →
      selects (rows x) .dynamic (requests x).dynamic ∧ selects (rows x) .interpreter (requests x).interpreter := by
  intro out run info n success x move carried dyn interp alloc
  obtain ⟨-,named,s,at_,called,bit⟩ := DynDriver.named usual out run info n success
  simp only [requests,interp]
  constructor
  · -- The stored index is carried even if the writer drops an empty table.
    cases pick : HeaderSections.dynamic x with
    | none => rfl
    | some j =>
      have moved : move info.layout.dynamic_sec = some j := by
        rw [← dyn]
        unfold HeaderSections.dynamic at pick
        cases e : x.dynamic.info with
        | none => simp [e] at pick
        | some d =>
          rw [e,Option.bind_some] at pick
          split at pick
          · exact pick
          · contradiction
      obtain ⟨t,get,label,flags⟩ := carried _ j moved s at_
      have eq : t.label = Role.dynamic.bytes := by rw [label,NameBytes.bytes,called]; rfl
      change (rows x)[j.val]?.any _ = true
      simp [get,titled,flags,bit,eq]
  · cases e : info.layout.interp_phdr with
    | none => rfl
    | some i =>
      obtain ⟨s,h,title⟩ := named i e
      have bit : s.flags.val.testBit 1 := by simpa [h] using alloc i e
      rw [Option.bind_some]
      cases f : move i with
      | none => rfl
      | some j =>
        obtain ⟨t,get,label,flags⟩ := carried i j f s h
        have eq : t.label = Role.interpreter.bytes := by rw [label,NameBytes.bytes,title]; rfl
        change (rows x)[j.val]?.any _ = true
        simp [get,titled,flags,bit,eq]

end

theorem fromDriver {x : Layout (σ := δ)} {u : SystemLink.Stages.LayoutInput} {v : SystemLink.Stages.LayoutResult}
    (plan : (requests x).valid (rows x) (order x) u.extras v.seats)
    (tables : selects (rows x) .dynamic (requests x).dynamic ∧ selects (rows x) .interpreter (requests x).interpreter)
    (note : selects (rows x) .properties ((source x .properties).map number))
    (frames : selects (rows x) .frameIndex ((source x .frameIndex).map number)) :
    valid x u v := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true]
  exact ⟨plan,fun r _ => by cases r; exact tables.1; exact tables.2; exact note; exact frames⟩

section
open DynDriverExample
local instance : Foreign World := DynDriverExample.instForeignWorld
local instance : Calls World := DynDriverExample.instCallsWorld

/-- Specialize the driver proof to the PIE. The remaining interface is the
renumbering, the input interpreter allocation bit and the two other tables.
The example separately exercises the VM call and proves the final checks. -/
theorem pie {x : Layout (σ := δ)} {u : SystemLink.Stages.LayoutInput} {v : SystemLink.Stages.LayoutResult}
    (planOK : (requests x).valid (rows x) (order x) u.extras v.seats)
    (note : selects (rows x) .properties ((source x .properties).map number))
    (frames : selects (rows x) .frameIndex ((source x .frameIndex).map number)) :
    Every (configure_dynamic_sections (σ := World) metadata nothing resolution got iplt plan opts) fun out =>
      ∀ info n, out.1 = .Ok (info,n) → ∀ move, Transport out.2.1 x move →
        x.dynamic.info.map (fun i => (i.layout.dynamic_sec : Std.U32)) = move info.layout.dynamic_sec →
        x.synthetic.interp_phdr = info.layout.interp_phdr.bind move →
        (∀ i, info.layout.interp_phdr = some i → (out.2.1.secs.val[i.val]?).any (·.flags.val.testBit 1)) →
        valid x u v := by
  intro out run info n h move kept d i bit
  exact fromDriver planOK (driver usual out run info n h x move kept d i bit) note frames

end

#print axioms pie
#print axioms driver
#print axioms fromDriver
end HeaderFits125
