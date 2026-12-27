import DriverPcDispatchInputs

/-! Compose the checked control slice with the translated assignment and
address proofs. The sole classifier contract gives each individual row's
ordinary Place input or skip. The contract contains no placement table,
output index, offset, aggregate event sequence or execution result. -/
open Aeneas Aeneas.Std Result
open LinkReference LinkReference.Equivalence LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate
open DriverPositiveExample DriverRouteEvidence.Witness
open DriverPcHosts
namespace DriverPcDispatch

theorem enabled {emit : Emit} (h : Classifies emit) (links : Nat → Nat → Bool)
    {masks : Nat} (room : 2 ≤ masks) (threads : Nat) (out tables) :
    Mir.bin_impl gnu (original.map source) masks threads emit links out tables ↔
      Dispatch emit (List.range 8) (List.range 6) out tables := by
  rw [files]
  have eq := exactRun (a := aFile) (b := bFile) rfl rfl rfl rfl h links out tables
  constructor
  · exact fun r => eq.mp r.2.2.2.2.2.2.2.2.2.2.2
  · intro d
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,room,
      by change 14 ≤ Std.Usize.max; scalar_tac,(cutoffs threads).2.2.2.1,eq.mpr d⟩

def ResultFields (emit : Emit) (seed : BaldStage.Addresses)
    (out : bald_layout_bin_serial.bald_layout_script_types.OutSecs) (tables : List Mir.Table) : Prop :=
  Dispatch emit (List.range 8) (List.range 6) out tables ∧ Preserved emit tables ∧
  Run PC.program out tables ∧ Tables out tables ∧ DataRows tables ∧ Covered seed out

/-- Applies to every result of the extracted dispatcher on these inputs,
including arbitrary answers to short-circuited link-order and thread tests. -/
theorem coverage {emit : Emit} (h : Classifies emit) {masks threads links out tables}
    (r : Mir.bin_impl gnu (original.map source) masks threads emit links out tables)
    (seed : BaldStage.Addresses) : ResultFields emit seed out tables := by
  have room : 2 ≤ masks := by
    have len := r.2.2.2.2.2.2.2.2.1
    rw [files] at len
    exact len
  have d := (enabled h links room threads out tables).mp r
  have p := d.run h
  exact ⟨d,d.preserved,p,p.exact.2,p.bytes,p.pc_coverage seed⟩

/-- The original command, two files in source order, successful execution
and a unique pair of returned fields. No serial/parallel choice is assumed. -/
theorem pc_dispatch {emit : Emit} (h : Classifies emit) (seed : BaldStage.Addresses)
    (threads : Nat) (links : Nat → Nat → Bool) :
    (Command.interpret args : Snapshot _).run PC.files = .ok stateOf ∧
    stateOf.job = j1 ∧ go (System.program j1) PC.files = .ok PC.program ∧
    Mir.bin_core gnu (original.map source) = .serial false false ∧
    ∃ out tables, Mir.bin_impl gnu (original.map source) 2 threads emit links out tables ∧
      ResultFields emit seed out tables ∧
      ∀ other more, Mir.bin_impl gnu (original.map source) 2 threads emit links other more →
        other = out ∧ more = tables := by
  obtain ⟨out,tables,d,_⟩ := execute h
  have ok := (enabled h links (le_refl 2) threads out tables).mpr d
  exact ⟨command.1,command.2.1,command.2.2.1,ok.1,out,tables,ok,coverage h ok seed,
    fun other more r => ((enabled h links (le_refl 2) threads other more).mp r).unique d⟩

section
open bald_layout_bin_order
variable {σ : Type} [Foreign σ]

/-- Use the same object representation as the section_geometry calls.
The decoder, common storage construction and production options field
copies remain outside the projection. -/
theorem onObjects {a b : bald_input_types.ObjectFile (σ := σ)}
    (left : Reads a PC.first) (right : Reads b LinkShared.second)
    {emit : Emit} (h : Classifies emit) (seed : BaldStage.Addresses)
    {masks : Nat} (room : 2 ≤ masks) (threads : Nat) (links : Nat → Nat → Bool) :
    ∃ out tables, Mir.bin_impl gnu [project a,project b] masks threads emit links out tables ∧
      ResultFields emit seed out tables := by
  rw [projectPair left right]
  obtain ⟨out,rows,d,_⟩ := execute h
  have run := (enabled h links room threads out rows).mpr d
  exact ⟨out,rows,run,coverage h run seed⟩
end

open scoped DriverPcHosts.Geometry in
theorem witness (seed : BaldStage.Addresses) (threads : Nat) :
    ∃ a b : bald_layout_bin_order.bald_input_types.ObjectFile (σ := Unit),
      Reads a PC.first ∧ Reads b LinkShared.second ∧ Classifies AtRow ∧
      ∃ out tables, Mir.bin_impl gnu [project a,project b] 2 threads AtRow
        (fun _ _ => false) out tables ∧ ResultFields AtRow seed out tables := by
  obtain ⟨a,b,l,r⟩ := readsExist
  exact ⟨a,b,l,r,classifies,onObjects l r classifies seed (le_refl 2) threads _⟩

#print axioms enabled
#print axioms coverage
#print axioms pc_dispatch
#print axioms onObjects
#print axioms witness
end DriverPcDispatch
