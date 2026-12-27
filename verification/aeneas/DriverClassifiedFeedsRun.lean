import DriverClassifiedFeedsObjects

/-! Instantiate the dispatch results on the classifier derived from the
two original tables. Stop at the existing dispatcher result fields. -/
open Aeneas Aeneas.Std Result
open LinkReference LinkReference.Equivalence LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate
open DriverPositiveExample DriverRouteEvidence.Witness
open DriverPcDispatch
namespace DriverClassifiedFeeds

abbrev emit := Mir.projected row

theorem coverage {masks threads links out tables}
    (run : Mir.bin_impl gnu (original.map source) masks threads emit links out tables)
    (seed : BaldStage.Addresses) :
    deliveries row links = six ∧ ResultFields emit seed out tables :=
  ⟨order links,DriverPcDispatch.coverage feeds.inputs run seed⟩

theorem pc_dispatch (seed : BaldStage.Addresses) (threads : Nat) (links : Nat → Nat → Bool) :
    (Command.interpret args : Snapshot _).run PC.files = .ok stateOf ∧
    stateOf.job = j1 ∧ go (System.program j1) PC.files = .ok PC.program ∧
    Mir.bin_core gnu (original.map source) = .serial false false ∧
    deliveries row links = six ∧
    ∃ out tables, Ordinary row links threads out tables ∧ ResultFields emit seed out tables ∧
      ∀ other more, Mir.bin_impl gnu (original.map source) 2 threads emit links other more →
        other = out ∧ more = tables := by
  obtain ⟨cmd,job,program,serial,out,tables,run,fields,unique⟩ :=
    DriverPcDispatch.pc_dispatch feeds.inputs seed threads links
  exact ⟨cmd,job,program,serial,order links,out,tables,⟨feeds.every links,run⟩,fields,unique⟩

open bald_layout_bin_order
theorem onObjects {σ : Type} [Foreign σ] {a b : bald_input_types.ObjectFile (σ := σ)}
    (l : Reads a PC.first) (r : Reads b LinkShared.second)
    (seed : BaldStage.Addresses) {masks : Nat} (room : 2 ≤ masks)
    (threads : Nat) (links : Nat → Nat → Bool) :
    (∀ j < (project a).count, row 0 j = decode (DriverPcItems.observe (DriverPcItems.rowAt PC.first 0 j))) ∧
    (∀ j < (project b).count, row 1 j = decode (DriverPcItems.observe (DriverPcItems.rowAt LinkShared.second 1 j))) ∧
    deliveries row links = six ∧
    ∃ out tables, Mir.bin_impl gnu [project a,project b] masks threads emit links out tables ∧
      ResultFields emit seed out tables :=
  ⟨fun _ lt => (rawAt l lt (.inl ⟨rfl,rfl⟩)).2.1,
   fun _ lt => (rawAt r lt (.inr ⟨rfl,rfl⟩)).2.1,order links,
   DriverPcDispatch.onObjects l r feeds.inputs seed room threads links⟩

open scoped DriverPcHosts.Geometry in
theorem witness (seed : BaldStage.Addresses) (threads : Nat) (links : Nat → Nat → Bool) :
    ∃ a b : bald_input_types.ObjectFile (σ := Unit),
      Reads a PC.first ∧ Reads b LinkShared.second ∧ a.decompressed = none ∧ b.decompressed = none ∧
      deliveries row links = six ∧
      ∃ out tables, Mir.bin_impl gnu [project a,project b] 2 threads emit links out tables ∧
        ResultFields emit seed out tables := by
  have small (b : ByteArray) (e : number b 60 2 ≤ 8) : (DriverPcHosts.Geometry.raw b).length ≤ Std.Usize.max := by
    rw [DriverPcHosts.Geometry.raw,List.length_map,List.length_range]
    exact e.trans (by scalar_tac)
  let a := DriverPcHosts.Geometry.view _ (small PC.first DriverPcHosts.counts.1.le)
  let b := DriverPcHosts.Geometry.view _ (small LinkShared.second (DriverPcHosts.counts.2.1.le.trans (by decide)))
  have l : Reads a PC.first := ⟨Slice.from_val _ _,rfl,rfl⟩
  have r : Reads b LinkShared.second := ⟨Slice.from_val _ _,rfl,rfl⟩
  exact ⟨a,b,l,r,rfl,rfl,(onObjects l r seed (le_refl 2) threads links).2.2⟩

#print axioms coverage
#print axioms pc_dispatch
#print axioms onObjects
#print axioms witness
end DriverClassifiedFeeds
