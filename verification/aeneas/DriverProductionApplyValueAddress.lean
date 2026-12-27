import SymbolStage

/-! Share the physical definition across the separate resolver and
section-value translations. Only the latter expands section_sym_value. -/
open Aeneas Aeneas.Std Result
open BaldStage (Plan Addresses Target)
open LinkObjects LinkPlan LinkReference
namespace DriverProductionApplyValue

section
open bald_layout_assign_symbols bald_layout_assign_symbols.bald_input_types
open bald_layout_assign_symbols.bald_layout_merge_types bald_layout_assign_symbols.bald_layout_placement

/-- Arguments used in the translated ordinary section branch. -/
structure Site (ρ : Type) [Foreign ρ] where
  obj : ObjectFile (σ := ρ)
  id : InputSymbolId
  sym : SymbolValues.Sym
  p : Placement
  outs : Slice OutputSection
  merge : Slice FragMap
  del : Deletions

variable {ρ : Type} [Foreign ρ] [ForeignCalls ρ] {x : Site ρ}
    {g : Plan} {a : Addresses} {t : Target} {d : LinkResolve.Defn}

def Site.sec (x : Site ρ) : SectionId := UScalar.cast .U32 x.sym.st_shndx

def Site.run (x : Site ρ) :=
  section_sym_value x.obj x.id (some (x.sec,x.p)) x.outs x.merge x.del

/-- A regular definition in a whole section. Only the placement and raw
ELF fields are shared with the reference. No resolved value is supplied. -/
structure Regular (x : Site ρ) (d : LinkResolve.Defn) : Prop where
  row : x.obj.symbols.val[x.id.sym.val]? = some x.sym
  defined : x.sym.st_shndx.val ≠ 0
  direct : x.sym.st_shndx.val < 0xff00
  elf64 : x.obj.elf32 = false
  still : x.del.moves_symbols = ok false
  info : x.sym.st_info.val / 16 = d.binding
  strong : d.binding = 1
  ordinary : x.sym.st_info &&& 15#u8 ≠ 10#u8
  value : d.value = x.sym.st_value.val

def Site.target (x : Site ρ) (g : Plan) (a : Addresses) (t : Target) (d : LinkResolve.Defn) : Prop :=
  ∃ v : Std.U64, x.run = ok (.Ok v) ∧ g.address (g.layout a t) d = some v.val ∧ v ≠ 0#u64

/-- Use the actual placement row and the output section selected by it.
A positive base and room for the two additions exclude a wrapped zero. -/
theorem address (reg : Regular x d)
    {o : OutputSectionId} (output : x.p.out_sec.output_section = ok (some o))
    {s : OutputSection} (there : x.outs.val[o.val]? = some s)
    (positive : 0 < s.addr.val) (room : s.addr.val + x.p.offset.val + x.sym.st_value.val < 2^64)
    (reference : g.address (g.layout a t) d = some (s.addr.val + x.p.offset.val + d.value)) :
    x.target g a t d := by
  obtain ⟨v,run,eq⟩ := SymbolValues.placed x.obj x.id x.sec x.p x.outs x.merge x.del reg.row
    (by have := reg.direct; omega) reg.elf64 reg.still output there
  rw [Nat.mod_eq_of_lt room] at eq
  refine ⟨v,run,by rw [reference,reg.value,eq],?_⟩
  intro zero
  rw [zero] at eq
  simp at eq
  omega

/-- Derive the reference address and output index together from Bald's
placement tables. In particular, Addresses.values is never read. -/
theorem ofSpots {σ : Type} [bald_output_apply_types.Foreign σ] {demand : BaldStage.Demand}
    {sizes : List Nat} {s : BaldStage.Sections} {m : BaldStage.Match} {b : BaldStage.Binding σ}
    (reg : Regular x d) (arranged : BaldStage.Arranged demand sizes s m b t g)
    (numbered : BaldStage.Numbered s m b t.job.source.input)
    (files : (m.slots ++ m.note.toList).Nodup) (distinct : ((g.layout a t).map Base.id).Nodup)
    (file : x.id.file.val < m.slots.length)
    (placed : s.placements x.id.file.val x.sec.val = some (SymbolStage.row x.p))
    (own : d.sectionId = m.section x.id.file.val x.sec.val)
    (alone : ∀ e ∈ g.entries, e.owner ≠ d.sectionId ∧ e.id ≠ d.sectionId)
    {q : Part} (mem : q ∈ g.parts t) (part : q.block.id = d.sectionId)
    (outputs : ∀ i, x.p.out_sec.output_section = ok (some i) →
      ∀ y, s.outputs[i.val]? = some y → ∃ z, x.outs.val[i.val]? = some z ∧
      SymbolStage.At a i.val z.addr.val ∧ 0 < z.addr.val ∧
      z.addr.val + x.p.offset.val + x.sym.st_value.val < 2^64) :
    x.target g a t d ∧ 2 < (x.p.out_sec : Std.U32).val := by
  obtain ⟨o,y,out,found,ref⟩ := SymbolStage.address_of_spots arranged numbered files distinct
    file x.sec.hBounds placed own alone mem part
  rw [SymbolStage.row_output] at out
  obtain ⟨z,there,same,pos,room⟩ := outputs _ out _ found
  refine ⟨address reg out there pos room (ref _ same),?_⟩
  unfold PlacementTarget.output_section PlacementTarget.MERGE at out
  dsimp only at out
  split at out
  · scalar_tac
  · simp at out

#print axioms ofSpots
end

end DriverProductionApplyValue
