import DriverRefusalTablesNames
import DriverRefusalJoinedRead

/-! Keep both stamped parser executions. The provider needs its own
relocation storage even though it contributes no uses. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverRefusalTables
open DriverGnuDomain DriverRefusalRows DriverReadJoin DriverProductionRoot
open DriverRefusalJoined (args front)
open bald_input_parse.DriverProductionCarry (Kept)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

section
variable {ρ α : Type} [bald_input_parse.Foreign ρ] [bald_input_parse.Calls ρ]
  [SharedTypes.Foreign α] {r : Reader ρ α}

def ParsedAt (r : Reader ρ α) (k : Nat) (u : BaldStage.Parsed α) : Prop :=
  ∃ raw, u = Bald.stamp r.origin k (bald_input_parse.DriverProductionCarry.materialize r.views raw) ∧
    raw.storage.lld_input_validation = ok false ∧
    (∀ i : Std.Usize, i.val < u.file.sections.val.length → (k ≠ 0 ∨ i.val ≠ 1) →
      raw.relas_for i = ok (.Ok (.Full (Array.to_slice (Std.Array.empty bald_input_parse.bald_elf_abi.Rela))))) ∧
    ∀ h ∈ u.file.sections.val, ∃ s : Slice Std.U8,
      BaldStage.text raw.shstrtab h.sh_name.val = s.val.map UScalar.val ∧
      bald_input_parse.bald_section_class.is_eh_frame s false = ok false

def ParsedFiles (r : Reader ρ α) (us : List (BaldStage.Parsed α)) : Prop :=
  ∀ (k : Nat) u, us[k]? = some u → ParsedAt r k u

theorem physical (laws : Contracts r) {cmd i settings us}
    (batch : Batch r cmd i MissingPair.files settings ["a.o","b.o"] us) :
    ParsedFiles r (us.map Raw.object) := by
  intro k u here
  have len := congrArg List.length batch.names
  simp only [List.length_map,List.length_cons,List.length_nil] at len
  have lt := (List.getElem?_eq_some_iff.mp here).1
  rw [List.length_map,len] at lt
  obtain ⟨b,f,v,disk,good,atV,delivered⟩ := batch.each k lt
  rw [List.getElem?_map,atV,Option.map_some] at here
  cases Option.some.inj here
  have both : destinations k f = true ∧ directory b f = true ∧ (k = 0 → b = MissingPair.first) := by
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · have eq : MissingPair.first = b := Option.some.inj disk
      subst b
      cases Except.ok.inj (caller_read.symm.trans delivered.1.read)
      exact ⟨callerOnly,callerNames,fun _ => rfl⟩
    · have eq : LinkShared.second = b := Option.some.inj disk
      subst b
      cases Except.ok.inj (LinkShared.read₂.1.symm.trans delivered.1.read)
      exact ⟨providerNone,providerNames,by simp⟩
  obtain ⟨raw,stamp,valid,empty⟩ := emptyLookup laws good delivered both.1 both.2.2
  refine ⟨raw,stamp,valid,empty,?_⟩
  intro h mem
  obtain ⟨s,name_,notEh⟩ := spelling delivered.1 both.2.1 mem
  have tab : v.file.shstrtab = raw.shstrtab := congrArg (fun w => w.file.shstrtab) stamp
  exact ⟨s,by rw [← tab];exact name_,notEh⟩

variable (settings : LinkReference.Command.State → BaldStage.Settings) (i : BaldStage.Inner)

theorem read [bald_input_parse.Quiet ρ] [bald_input_parse.QuietTables ρ]
    [bald_input_parse.QuietClasses ρ] (laws : Contracts r) (tail : LinkRoutes.Calls (Bald.Types i α))
    (strip : Bool) :
    ∃ us, LinkRoutes.Ideal.objects (front settings i r tail) MissingPair.files (args strip) =
      some us ∧ DriverRefusalJoined.Seen r us ∧ ParsedFiles r us := by
  have domain : Domain MissingPair.files (argv true ["a.o","b.o"]) := MissingPair.member
  obtain ⟨us,batch,_,objects,_⟩ := gnu settings r laws i tail
    (DriverStripParity.toggle domain strip) (ready .renamed)
  exact ⟨_,objects,DriverRefusalRows.pair laws batch,physical laws batch⟩

end
open bald_input_parse
variable (settings : LinkReference.Command.State → BaldStage.Settings) (i : BaldStage.Inner)
theorem reached (wide : System.Platform.numBits = 64) (par : bald_par.Par)
    (origin : Nat → bald_output_apply_types.bald_input_origin.Origin →
      bald_output_apply_types.bald_input_origin.Origin)
    (tail : LinkRoutes.Calls (Bald.Types i (Kept Sample.World))) (strip : Bool) :
    ∃ us, LinkRoutes.Ideal.objects (front settings i (sampleReader par origin) tail)
      MissingPair.files (args strip) = some us ∧
      DriverRefusalJoined.Seen (sampleReader par origin) us ∧ ParsedFiles (sampleReader par origin) us := by
  have := Sample.quiet
  have := Sample.quiet_tables
  have := Sample.quiet_classes
  exact read settings i (contracts wide par origin) tail strip

#print axioms physical
#print axioms read
#print axioms reached
end LinkReference.Equivalence.DriverRefusalTables
