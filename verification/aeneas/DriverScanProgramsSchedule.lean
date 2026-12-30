import DriverScanProgramsParsed

/-! A single build of the flags supplies the entire batch. scan_prepare
itself is not in this extraction. We require successful ordered calls,
never a condition on the bits or the outcome of a scan. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
open bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
namespace LinkReference.Equivalence.DriverScanPrograms
open DriverScanSeeds DriverProductionSlots DriverProductionFlags bald_layout_placement

attribute [local instance high] scannerView

variable {σ ρ α : Type} [Foreign σ] [bald_reloc.Foreign ρ]
  [bald_input_parse.Foreign α] [bald_input_parse.Calls α]

/-- The producer uses the reloc catalog's types. Relate its definitions
in ID order to the scanner, without comparing names across extractions. -/
structure Built (ρ : Type) [bald_reloc.Foreign ρ] (s : Plan σ)
    (files : Slice (bald_reloc.bald_input_types.ObjectFile (σ := ρ)))
    (res : bald_reloc.bald_resolve_types.Resolution (σ := ρ)) : Prop where
  column : res.globals.val.map (fun g => definition g.def) = s.res.globals.val.map (·.def)
  run : collect (policy files res s.template.options.publish_weak) 0 res.globals.val = ok s.flags.val

variable {p : BaldStage.Program σ} {s : Plan σ} {xs : List BaldStage.Given}
  {files : Slice (bald_reloc.bald_input_types.ObjectFile (σ := ρ))}
  {res : bald_reloc.bald_resolve_types.Resolution (σ := ρ)}

theorem reached (c : Columns p s) (flags : Built ρ s files res) (i : Nat) :
    Reached files res p.binding (jobs p s i) :=
  ⟨rfl,rfl,rfl,by rw [flags.column,c.globals],c.globals,flags.run⟩

theorem flagLength (c : Columns p s) (flags : Built ρ s files res) :
    s.flags.val.length = p.binding.globals.length := by
  rw [← c.globals]
  exact (reached c flags 0).exactly.1

theorem staticAt (c : Columns p s) (flags : Built ρ s files res)
    (defs : ∀ g ∈ p.binding.globals, regular g.def)
    (layouts : bald_input_parse.Layouts α) (parsed : Ordered α p s xs)
    (raw : ∀ x ∈ xs, DriverGnuDomain.regular x.bytes = true)
    (i : Nat) (lt : i < p.files.length) :
    DriverScanSeeds.Static (jobs p s i) := by
  obtain ⟨id,obj,_,ids,_⟩ := indexed c i lt
  apply (reached c flags i).static defs
  · obtain ⟨u,at_,eq⟩ := Option.map_eq_some_iff.mp obj
    rw [← eq]
    exact parsed.wide u (List.mem_of_getElem? at_)
  · exact DriverProductionFeatures.ordinary layouts _ rfl (lengths c).1 raw parsed.runs
  · rw [id]
    change (objects p).val[i]? = _
    rw [(lengths c).1,List.getElem?_map,obj]
  · rw [id]
    exact ids

variable [Calls σ]

/-- ScanTargets is not translated here. Its Rust indices method returns
0..len. Use the reader contract only at targets actually enumerated. -/
def Sections (p : BaldStage.Program σ) (s : Plan σ) : Prop :=
  ∀ i < p.files.length, ∀ t, s.targets.val[i]? = some t →
    ∃ stop : Std.Usize, ScanTargets.indices t = ok ⟨0#usize,stop⟩ ∧
      ∀ j : Std.Usize, j.val < stop.val → Reads (jobs p s i) j

theorem schedule (c : Columns p s) (flags : Built ρ s files res)
    (defs : ∀ g ∈ p.binding.globals, regular g.def)
    (layouts : bald_input_parse.Layouts α) (parsed : Ordered α p s xs)
    (raw : ∀ x ∈ xs, DriverGnuDomain.regular x.bytes = true)
    (sections : Sections p s) : Scheduled p (jobs p s) s.flags false := by
  constructor
  · intro i lt
    obtain ⟨stop,indices,reads⟩ := sections i lt _ (indexed c i lt).2.2.1
    exact ⟨staticAt c flags defs layouts parsed raw i lt,
      0#usize,stop,indices,Nat.zero_le _,fun j _ => reads j⟩
  · intro i lt
    obtain ⟨id,_,_,_,row,_⟩ := indexed c i lt
    exact ⟨id,(lengths c).1,c.globals,row,rfl,rfl⟩

#print axioms reached
#print axioms flagLength
#print axioms staticAt
#print axioms schedule
end LinkReference.Equivalence.DriverScanPrograms
