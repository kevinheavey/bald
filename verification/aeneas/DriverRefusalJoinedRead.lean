import DriverRefusalRowsGNU

/-! Read exactly a.o and b.o through the GNU front end, with or without
-s. The binder consumes the bytes of the same stamped objects. -/
open Aeneas Aeneas.Std bald_input_parse
namespace LinkReference.Equivalence.DriverRefusalJoined
open DriverReadJoin DriverGnuDomain DriverProductionRoot.Bald
open DriverProductionCarry (Kept)
open DriverRefusalRows (pc)
section
variable {ρ α : Type} [Foreign ρ] [Calls ρ] [SharedTypes.Foreign α]

abbrev args (strip : Bool) := argv strip ["a.o","b.o"]

def Seen (r : Reader ρ α) (us : List (BaldStage.Parsed α)) : Prop :=
  ∃ u v, us = [u,v] ∧ Nonempty (DriverRefusalRows.Source r u) ∧
    BaldStage.Reads v LinkShared.second LinkShared.info₂

theorem Seen.bytes {r : Reader ρ α} {us} (h : Seen r us) :
    us.map (fun u => BaldStage.bytesOf u.file.data) = [MissingPair.first,LinkShared.second] := by
  obtain ⟨u,v,rfl,⟨src⟩,other⟩ := h
  simp only [List.map_cons,List.map_nil,src.read.bytes,other.bytes]

variable (settings : LinkReference.Command.State → BaldStage.Settings) (i : BaldStage.Inner)

abbrev front (r : Reader ρ α) (tail : LinkRoutes.Calls (Types i α)) :=
  production (DriverReadJoin.source r (command settings)) tail

theorem read [Quiet ρ] [QuietTables ρ] [QuietClasses ρ]
    {r : Reader ρ α} (laws : Contracts r) (tail : LinkRoutes.Calls (Types i α)) (strip : Bool) :
    ∃ us, LinkRoutes.Ideal.objects (front settings i r tail) MissingPair.files (args strip) =
      some us ∧ Seen r us := by
  have domain : Domain MissingPair.files (argv true ["a.o","b.o"]) := MissingPair.member
  obtain ⟨us,batch,_,objects,_⟩ := gnu settings r laws i tail
    (DriverStripParity.toggle domain strip) (ready .renamed)
  exact ⟨_,objects,DriverRefusalRows.pair laws batch⟩

end
variable (settings : LinkReference.Command.State → BaldStage.Settings) (i : BaldStage.Inner)

/-- Nonvacuity before imposing settlement or even choosing a job. -/
theorem actual (wide : System.Platform.numBits = 64) (par : bald_par.Par)
    (origin : Nat → bald_output_apply_types.bald_input_origin.Origin →
      bald_output_apply_types.bald_input_origin.Origin)
    (tail : LinkRoutes.Calls (Types i (Kept Sample.World))) (strip : Bool) :
    ∃ u v, LinkRoutes.Ideal.objects (front settings i (sampleReader par origin) tail)
      MissingPair.files (args strip) = some [u,v] ∧
      Seen (sampleReader par origin) [u,v] ∧
      u.rows 1 = [pc] ∧ u.file.first_global.val = 1 ∧
      ∃ x, u.file.symbols.val[2]? = some x ∧ x.st_info = 16#u8 ∧ x.st_shndx = 0#u16 ∧
        BaldStage.text u.file.strtab x.st_name.val = [103] := by
  cases strip
  · have := Sample.quiet
    have := Sample.quiet_tables
    have := Sample.quiet_classes
    obtain ⟨_,objects,u,v,rfl,⟨src⟩,other⟩ :=
      read settings i (contracts wide par origin) tail false
    exact ⟨u,v,objects,⟨u,v,rfl,⟨src⟩,other⟩,DriverRefusalRows.exactRows src.read,
      DriverRefusalRows.firstGlobal src.read,DriverRefusalRows.undefinedSymbol src.read src.empty⟩
  · obtain ⟨u,v,objects,⟨src⟩,other,row,sym⟩ :=
      DriverRefusalRows.reached settings i wide par origin tail
    exact ⟨u,v,objects,⟨u,v,rfl,⟨src⟩,other⟩,row,DriverRefusalRows.firstGlobal src.read,sym⟩

#print axioms Seen.bytes
#print axioms read
#print axioms actual
end LinkReference.Equivalence.DriverRefusalJoined
